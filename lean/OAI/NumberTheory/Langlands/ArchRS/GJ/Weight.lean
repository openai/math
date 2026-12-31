module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.TriPure
public import OAI.NumberTheory.Langlands.ArchRS.GJ.Tests
import OAI.NumberTheory.Langlands.ModularCharacter
public import OAI.NumberTheory.Langlands.MGL.BorelDelta
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.Parabolic

/-!
# Normalized induction and the weight identity

Application of the Iwasawa decomposition (assuming the integration formula)
to the GJ integral of an evaluation in the induced model.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]
open Side

section
variable {R : Type} [CommRing R] (t : Fin n → Rˣ) (u : unip n R)

lemma det_elem (σ : Side) : det (elem σ t u) = ∏ i, t i := by
  cases σ <;> simp [elem, det_diag, det_transpose, det_of_mem_unip u.prop]

lemma contra_elem_up : contragredient (elem up t u) = elem lo t⁻¹ u⁻¹ := by
  simp only [elem, map_mul, contragredient_apply, ← map_inv, transpose_diag]
  rfl

end

section
variable (t : Fin n → Kˣ)

lemma jac_pos (σ : Side) : 0 < jac σ t := Finset.prod_pos fun _ _ => uvol_pos _

lemma borelDelta_jac : borelDelta t = jac up t / jac lo t := by
  simp only [borelDelta_apply, jac, ← Finset.prod_div_distrib, Side.i, Finset.prod_filter]
  exact (prod_pairs (fun i j => uvol (t i) / uvol (t j))).symm

lemma jac_mul : (uvol (∏ i, t i)) ^ ((n : ℝ)-1) = jac up t * jac lo t := by
  rw [Real.rpow_sub (uvol_pos _), Real.rpow_natCast, Real.rpow_one,
    div_eq_iff (uvol_pos _).ne', map_prod]
  have h := prod_split up (fun i _ => uvol (t i))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow,
    Side.i, Side.j] at h
  rw [h, mul_assoc, mul_comm]
  rfl

end

/-- Square root of the modulus. -/
def half (σ : Side) (t : Fin n → Kˣ) : ℝ :=
  match σ with
  | lo => (√(borelDelta t))⁻¹
  | up => √(borelDelta t)

lemma half_mul (σ : Side) (t : Fin n → Kˣ) :
    half σ t * (uvol (∏ i, t i)) ^ (((n : ℝ)-1)/2) = jac σ t := by
  rw [div_eq_mul_one_div, Real.rpow_mul (uvol_pos _).le, jac_mul, ← Real.sqrt_eq_rpow]
  have hl := jac_pos t lo
  have hu := jac_pos t up
  rw [Real.sqrt_mul hu.le]
  have hl' := Real.sqrt_pos_of_pos hl
  have hu' := Real.sqrt_pos_of_pos hu
  cases σ <;> rw [half, borelDelta_jac, Real.sqrt_div hu.le] <;>
    field_simp <;> rw [Real.sq_sqrt] <;> positivity

/-- Transformation property of functions in the (normalized) induced model. -/
def Transforms (σ : Side) (χ : Fin n → LocalChar K) (W : MGL n K → ℂ) : Prop :=
  ∀ t u g, W (elem σ t u * g) = half σ t * (∏ i, (χ i (t i) : ℂ)) * W g

variable {σ : Side} {χ : Fin n → LocalChar K} {W : MGL n K → ℂ}

lemma Transforms.contra (h : Transforms lo χ W) :
    Transforms up χ⁻¹ (W ∘ contragredient) := by
  intro t u g
  rw [Function.comp_apply, map_mul, contra_elem_up, h, half, half,
    map_inv, Real.sqrt_inv, inv_inv]
  simp only [Pi.inv_apply, Function.comp_apply, map_inv]
  rfl

/-- Twisting the parameter by a character. -/
def twist (χ : Fin n → LocalChar K) (a : LocalChar K) (i : Fin n) : LocalChar K :=
  χ i * a

omit [LocalFld K] in
lemma twist_inv (a : LocalChar K) : twist χ⁻¹ a⁻¹ = (twist χ a)⁻¹ := by
  ext i
  simp [twist, mul_comm]

lemma Transforms.weight (h : Transforms σ χ W) (a : LocalChar K) (s : ℂ)
    (t : Fin n → Kˣ) (u : unip n K) (g : MGL n K) :
    W (elem σ t u * g) * wt a s (elem σ t u * g) =
      W g * wt a s g * dWeight (twist χ a) s t * jac σ t := by
  let d := ∏ i, t i
  have hs : nu s (elem σ t u) = (LocalChar.normPow K s d : ℂ) := by
    rw [nu_apply, coe_normPow_eq, detNorm, MonoidHom.comp_apply, det_elem]
  have hn : (half σ t : ℂ) * nu (((n : ℂ)-1)/2) (elem σ t u) = jac σ t := by
    rw [← half_mul, Complex.ofReal_mul, Complex.ofReal_cpow (uvol_pos _).le, nu_apply,
      detNorm, MonoidHom.comp_apply, det_elem]
    push_cast
    rfl
  rw [h, map_mul, wt_apply, det_elem, nu_add, hs, ← hn]
  simp only [d, map_prod, Units.coe_prod, dWeight, twist, ContinuousMonoidHom.mul_apply,
    Units.val_mul, Finset.prod_mul_distrib]
  ring

variable [MeasurableSpace K] [BorelSpace K]

variable (n K) in
/-- Haar measure on the compact. -/
abbrev dk : Measure (maxK n K) := Measure.haar

/-- Integration formula with choice of scalar. -/
def IntegralIwa (σ : Side) (k : maxK n K → maxK n K) (C : ℂ) : Prop :=
  ∀ f : MGL n K → ℂ, Integrable f (localHaar n K) →
    (∫ g, f g ∂localHaar n K) =
      C * ∫ h, ∫ t, ∫ u, f (elem σ t u * (k h).val) ∂du n K ∂dt n K ∂dk n K

variable (n K) in
/-- Iwasawa integration needed. -/
class Iwasawa : Prop where
  contra : MeasurePreserving contragredient (localHaar n K) (localHaar n K)
  upper : ∃ C, IntegralIwa up (id : maxK n K → _) C

/-- Contragredient automorphism on the compact. -/
def contraK (k : maxK n K) : maxK n K :=
  ⟨contragredient k.val, contragredient_mem_maxK k.prop⟩

omit [MeasurableSpace K] [BorelSpace K] in
lemma continuous_contraK : Continuous (contraK (n := n) (K := K)) :=
  (continuous_contragredient.comp continuous_subtype_val).subtype_mk _

lemma IntegralIwa.lower [Iwasawa n K] {C : ℂ} (h : IntegralIwa up (id : maxK n K → _) C) :
    IntegralIwa lo (contraK (n := n) (K := K)) C := by
  intro f hf
  have mp := Iwasawa.contra (n := n) (K := K)
  have he : MeasurableEmbedding (contragredient (n := n) (R := K)) :=
    contragredientHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← mp.integral_comp he, h (fun x => f (contragredient x)) ((mp.integrable_comp_emb he).mpr hf)]
  simp only [id_eq, map_mul, contra_elem_up]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun k => ?_)
  dsimp only
  have : SecondCountableTopology (unip n K) :=
    inferInstanceAs (SecondCountableTopology (unip n K : Set (MGL n K)))
  have : (du n K).IsInvInvariant := Unimodular.inv _
  have : (dt n K).IsInvInvariant := Unimodular.inv _
  rw [← integral_inv_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← integral_inv_eq_self]
  simp [contraK]

variable [IsArch K]

/-- GJ meromorphic continuation (where convergence to the right
is not baked in). -/
def IsZ (P : Test n K) (a : LocalChar K) (W : MGL n K → ℂ) (I : Mer) : Prop :=
  ∀ᶠ s in comap Complex.re atTop, Converges a W s → I ∈ Mer.Reg s ∧ Z P a W s = I s

omit [MeasurableSpace K] [BorelSpace K] [IsArch K] in
lemma wt_compact (a : LocalChar K) (s : ℂ) {g : MGL n K} (hg : g ∈ maxK n K) :
    wt a s g = (a (det g) : ℂ) := by rw [wt_apply, nu_of_mem_maxK hg, mul_one]

variable {a : LocalChar K} {P : Test n K}

/-- Iwasawa formula on referring to a single inner triangular integral. -/
lemma inner_Z (h : Transforms σ χ W) (k : maxK n K) {s I : ℂ}
    (hi : HasTri σ (twist χ a) (right k.val P) s I) :
    (∫ t, ∫ u, fn P a W s (elem σ t u * k.val) ∂du n K ∂dt n K) =
      W k.val * a (det k.val) * I := by
  have e (t) (u) : fn P a W s (elem σ t u * k.val) =
      W k.val * a (det k.val) * triFn σ (twist χ a) (right k.val P) s t u := by
    rw [fn, mul_assoc, h.weight, wt_compact _ _ k.prop, triFn, right_apply, Units.val_mul]
    ring
  simp_rw [e, integral_const_mul, hi.eq]

lemma IntegralIwa.isZ {k : maxK n K → maxK n K} {C : ℂ}
    (iwa : IntegralIwa σ k C) (h : Transforms σ χ W)
    {H : maxK n K → ℂ} (hc : Continuous H)
    (hH : ∀ x, W (k x).val * a (det (k x).val) = H x)
    {ι : Type*} [Fintype ι] {Q : ι → Test n K} {I : ι → Mer}
    {c : ι → maxK n K → ℂ} (hcc : ∀ i, Continuous (c i))
    (hr : ∀ x, right (k x).val P = ∑ i, c i x • Q i)
    (hi : ∀ i, IsTri σ (twist χ a) (Q i) (I i)) :
    IsZ P a W (∑ i, Mer.const (C * ∫ x, H x * c i x ∂dk n K) * I i) := by
  unfold IsTri at hi
  filter_upwards [eventually_all.mpr hi] with s hs
  intro conv
  have reg (d : ℂ) (i : ι) : Mer.const d * I i ∈ Mer.Reg s :=
    (Mer.Reg s).mul_mem (Mer.const_mem_Reg ..) (hs i).1
  refine ⟨(Mer.Reg s).sum_mem (fun i _ => reg _ i), ?_⟩
  rw [Mer.sum_apply (fun i _ => reg _ i), Z, iwa _ (conv _)]
  have ht (x) : HasTri σ (twist χ a) (right (k x).val P) s (∑ i, c i x * I i s) := by
    rw [hr]
    exact .sum (fun i => (hs i).2.smul _) _
  simp_rw [inner_Z h (k _) (ht _), hH, Mer.const_mul_apply, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [Finset.mul_sum, integral_mul_const, ← mul_assoc]
  · exact fun i _ => ((hc.mul (hcc i)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end OAI.NumberTheory.Langlands.ArchRS.GJ
