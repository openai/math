module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.Tri
public import OAI.NumberTheory.Langlands.Arch.TestAPI
import OAI.NumberTheory.Langlands.AddCharacter.MatFourier
import OAI.NumberTheory.Langlands.Arch.Tensor
public import OAI.NumberTheory.Langlands.LocalTateAPI
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Triangular integral of a pure tensor; functional equation
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Analysis.Langlands

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
    [MeasurableSpace K] [BorelSpace K]
local notation "ψ" => stdCharacter K
open Side

variable (K) in
/-- Auxiliary scalar facts in the triangular calculation: standard character,
Fourier inversion, and scaling measure. -/
class TriAux : Prop where
  std : ψ ≠ 1
  ft (f : K → ℂ) (hf : IsLocalSB f) :
    IsLocalSB ((ψ).fourier f) ∧ (∫ x, (ψ).fourier f x ∂(ψ).haar) = f 0
  scale (a : Kˣ) (f : K → ℂ) (hf : IsLocalSB f) :
    Integrable (fun x => f ((a : K) * x) * (uvol a : ℂ)) (ψ).haar ∧
    (∫ x, f ((a : K) * x) * (uvol a : ℂ) ∂(ψ).haar) = ∫ x, f x ∂(ψ).haar

/-- Meromorphic continuation. -/
def IsTri (σ : Side) (ξ : Fin n → LocalChar K) (P : Test n K) (I : Mer) : Prop :=
  ∀ᶠ s in comap Complex.re atTop, I ∈ Mer.Reg s ∧ HasTri σ ξ P s (I s)

section
variable {σ : Side} {ξ : Fin n → LocalChar K} {P Q : Test n K} {I J : Mer}

lemma IsTri.zero : IsTri σ ξ 0 0 :=
  Eventually.of_forall fun s => ⟨(Mer.Reg s).zero_mem, HasTri.zero⟩

lemma IsTri.add (hi : IsTri σ ξ P I) (hj : IsTri σ ξ Q J) :
    IsTri σ ξ (P+Q) (I+J) := by
  filter_upwards [hi, hj] with s hi hj
  rw [Mer.add_apply_reg hi.1 hj.1]
  exact ⟨(Mer.Reg s).add_mem hi.1 hj.1, hi.2.add hj.2⟩

lemma IsTri.smul (hi : IsTri σ ξ P I) (c : ℂ) :
    IsTri σ ξ (c • P) (Mer.const c * I) := by
  filter_upwards [hi] with s hi
  rw [Mer.const_mul_apply]
  exact ⟨(Mer.Reg s).mul_mem (Mer.const_mem_Reg c s) hi.1, hi.2.smul c⟩

end

variable (σ : Side) (ξ : Fin n → LocalChar K) (f : Fin n → Fin n → K → ℂ)

/-- Off-diagonal factor. -/
def off : ℂ :=
  ∏ p, f (σ.j p) (σ.i p) 0 * ∫ x, f (σ.i p) (σ.j p) x ∂(ψ).haar

/-- Formula for a pure test. -/
def pureTri : Mer :=
  Mer.const (off σ f) * ∏ i, (ξ i).zetaMer Measure.haar (f i i)

variable [TriAux K] (hf : ∀ i j, IsLocalSB (f i j)) {P : Test n K}
    (hP : ∀ x, P x = ∏ i, ∏ j, f i j (x i j))

include hf hP in
private lemma inner_pure (s : ℂ) (t : Fin n → Kˣ) :
    Integrable (triFn σ ξ P s t) (du n K) ∧
    (∫ u, triFn σ ξ P s t u ∂du n K) =
      off σ f * ∏ i, (ξ i).integrand (f i i) s (t i) := by
  let d := ∏ i, (ξ i).integrand (f i i) s (t i)
  let g (p : Pairs n) (x : K) :=
    f (σ.j p) (σ.i p) 0 *
      (f (σ.i p) (σ.j p) ((t (σ.i p) : K) * x) * (uvol (t (σ.i p)) : ℂ))
  let e := (Blocks.ones n).unipotentHomeomorph (R := K) |>.toMeasurableEquiv
  have he : MeasurePreserving e (du n K) (Measure.pi fun _ => (ψ).haar) :=
    Blocks.measurePreserving_unipotentEquiv ..
  have h : triFn σ ξ P s t = (fun x => (∏ p, g p (x p)) * d) ∘ e := by
    funext u
    rw [triFn, hP, prod_split σ]
    simp only [elem_diag, elem_ij, elem_ji, Function.comp_apply, g, d, LocalChar.integrand,
      dWeight, jac, Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring!
  rw [h]
  constructor
  · rw [he.integrable_comp_emb e.measurableEmbedding]
    apply Integrable.mul_const
    apply Integrable.fintype_prod
    intro p
    exact (TriAux.scale _ _ (hf _ _)).1.const_mul _
  · simp only [Function.comp_apply]
    rw [he.integral_comp' (fun x => (∏ p, g p (x p)) * d), integral_mul_const,
      integral_fintype_prod_eq_prod g]
    rw [off]
    refine congrArg (· * d) (Finset.prod_congr rfl fun p _ => ?_)
    unfold g
    rw [integral_const_mul, (TriAux.scale _ _ (hf _ _)).2]

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] [TriAux K] in
lemma coe_normPow_eq (s : ℂ) (x : Kˣ) :
    (LocalChar.normPow K s x : ℂ) = (uvol x : ℂ) ^ s := by
  rw [LocalChar.coe_normPow, ← uvol_eq_modulus,
    Complex.ofReal_log (uvol_pos x).le,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (uvol_pos x).ne'), mul_comm]

variable [LocalTateAt K]

omit [IsArch K] [TriAux K] in
lemma reg_zetaMer (χ : LocalChar K) (μ : Measure Kˣ) [μ.IsHaarMeasure]
    {f : K → ℂ} (hf : IsLocalSB f) {s : ℂ} (hs : 0 < s.re + χ.exponent) :
    χ.zetaMer μ f ∈ Mer.Reg s := by
  have h : ∀ᶠ w in 𝓝 s, 0 < w.re + χ.exponent :=
    (Complex.continuous_re.add continuous_const).continuousAt.eventually (lt_mem_nhds hs)
  have ha : AnalyticAt ℂ (χ.zeta μ f) s := by
    refine analyticAt_mellinIntegral uvol uvol_pos ?_
      (h.mono fun w => LocalTateAt.integrable χ μ hf)
    intro w x
    simp [LocalChar.integrand, coe_normPow_eq, mul_comm]
  exact ha.congr (h.mono fun _ hw => (LocalTateAt.zetaMer_apply χ μ hf hw).symm)

include hf hP in
lemma isTri_pure : IsTri σ ξ P (pureTri σ ξ f) := by
  have h : ∀ᶠ s in comap Complex.re atTop, ∀ i, 0 < s.re + (ξ i).exponent :=
    eventually_all.mpr fun i => (tendsto_comap.eventually
      (eventually_gt_atTop (-(ξ i).exponent))).mono fun _ hi => neg_lt_iff_pos_add.mp hi
  filter_upwards [h] with s hs
  have hi := inner_pure σ ξ f hf hP s
  have hr (i) := reg_zetaMer (ξ i) Measure.haar (hf i i) (hs i)
  rw [pureTri, Mer.const_mul_apply, Mer.prod_apply (fun i _ => hr i)]
  refine ⟨(Mer.Reg s).mul_mem (Mer.const_mem_Reg ..) ((Mer.Reg s).prod_mem fun i _ => hr i),
    fun t => (hi t).1, ?_, ?_⟩
  · simp_rw [(hi _).2]
    apply Integrable.const_mul
    exact Integrable.fintype_prod (fun i => LocalTateAt.integrable _ _ (hf i i) (hs i))
  · simp_rw [(hi _).2, LocalTateAt.zetaMer_apply _ _ (hf _ _) (hs _)]
    rw [integral_const_mul, dt, integral_fintype_prod_eq_prod]
    rfl

/-- Product of Tate gamma factors. -/
def triGamma : Mer := ∏ i, ((ξ i).gamma (stdCharacter K)).val

include hf in
omit [IsArch K] [LocalTateAt K] in
private lemma off_ft : off up (fun i j => (ψ).fourier (f i j)) = off lo f := by
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp
  rw [(TriAux.ft _ (hf _ _)).2, mul_comm]
  simp [Side.i, Side.j, AddCharacter.fourier, AddCharacter.fourierWith]

include hf in
omit [IsArch K] in
private lemma pureTri_fe :
    Mer.reflect 1 (pureTri up ξ⁻¹ (fun i j => (ψ).fourier (f i j))) =
      triGamma ξ * pureTri lo ξ f := by
  rw [pureTri, pureTri, off_ft _ hf, map_mul, Mer.reflect_const, mul_left_comm (triGamma ξ)]
  congr 1
  rw [map_prod, triGamma, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact LocalTateAt.zetaMer_FE _ TriAux.std _ (hf i i)

/-- Functional equation for the triangular integral. -/
lemma tri_fe [VecFourier] (hp : P ∈ matGauss n n K) :
    ∃ I, IsTri lo ξ P I ∧ IsTri up ξ⁻¹ (matFT ψ P) (Mer.reflect 1 (triGamma ξ * I)) := by
  rw [matGauss_span_tensor] at hp
  induction hp using Submodule.span_induction with
  | zero =>
    refine ⟨0, .zero, ?_⟩
    rw [map_zero, mul_zero, map_zero]
    exact .zero
  | add _ _ _ _ ih ih' =>
    obtain ⟨_, hi, hi'⟩ := ih
    obtain ⟨_, hj, hj'⟩ := ih'
    refine ⟨_, hi.add hj, ?_⟩
    rw [map_add, mul_add, map_add]
    exact hi'.add hj'
  | smul c _ _ ih =>
    obtain ⟨_, hi, hi'⟩ := ih
    refine ⟨_, hi.smul c, ?_⟩
    rw [map_smul, mul_left_comm, map_mul, Mer.reflect_const]
    exact hi'.smul c
  | mem P hp =>
    obtain ⟨-, p, -, hp⟩ := hp
    have h (i j) : IsLocalSB (p i j) := isLocalSB_iff_of_real.mpr ⟨_, rfl⟩
    refine ⟨_, isTri_pure _ _ _ h hp, ?_⟩
    rw [← pureTri_fe _ _ h]
    simp only [Mer.reflect_reflect, sub_self, Mer.translate_zero]
    apply isTri_pure _ _ _ (fun i j => (TriAux.ft _ (h i j)).1)
    rw [coe_matFT TriAux.std]
    exact (ψ).fourierMat_tensor hp

end OAI.NumberTheory.Langlands.ArchRS.GJ
