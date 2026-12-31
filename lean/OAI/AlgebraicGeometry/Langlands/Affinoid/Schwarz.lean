module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Pool
import OAI.AlgebraicGeometry.Langlands.Berk.Gauss

import OAI.AlgebraicGeometry.Langlands.Affinoid.MonicRoot
import OAI.AlgebraicGeometry.Langlands.AffinoidNoetherNormalization
import OAI.AlgebraicGeometry.Langlands.Banach.ClosedModule
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Jet estimates by disk Schwarz
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
    [CompleteSpace A] [Affinoid K A]
  {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B]


/-- A unit Gauss norm factor does not change powerboundedness on a finite flat cover. -/
lemma Degree.pb_factor {f : A →ₐ[K] B} {d : ℕ} (h : Degree f d) (a : A)
    (ha : ∀ x, ‖a * x‖ = ‖x‖)
    (b : B) (hb : PowerBounded (f a * b)) : PowerBounded b := by
  let := f.toAlgebra
  have : Module.Finite A B := h.finite
  have : Module.Flat A B := h.flat
  have : IsNoetherianRing A := Affinoid.isNoetherianRing K A
  have : Module.FinitePresentation A B := Module.finitePresentation_of_finite _ _
  have : Module.Projective A B := Module.Flat.projective_of_finitePresentation
  have : IsScalarTower K A B := .of_algebraMap_eq' (by ext; exact (f.commutes _).symm)
  have : ContinuousSMul A B := ⟨((continuous f).comp continuous_fst).mul continuous_snd⟩
  have : IsModuleTopology A B := Banach.isModuleTopology K
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' A B
  obtain ⟨s,hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let P : (Fin n → A) →L[K] B :=
    ⟨p.restrictScalars K, IsModuleTopology.continuous_of_linearMap p⟩
  let S : B →L[K] (Fin n → A) :=
    ⟨s.restrictScalars K, IsModuleTopology.continuous_of_linearMap s⟩
  obtain ⟨C,hC⟩ := hb
  refine ⟨‖P‖ * (‖S‖ * C), fun i => ?_⟩
  have e : P (s (b ^ i)) = b ^ i := LinearMap.congr_fun hs _
  rw [← e]
  refine P.le_opNorm_of_le (le_trans ?_ (S.le_opNorm_of_le (hC i)))
  rw [mul_pow, ← map_pow]
  change _ ≤ ‖s (a ^ i • b ^ i)‖
  rw [map_smul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  have hp (j : ℕ) (x) : ‖a ^ j * x‖ = ‖x‖ := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, ha, ih]
  intro k
  rw [← hp i]
  exact norm_le_pi_norm (a ^ i • s (b ^ i)) k

open TateAlg
variable {ι : Type} [Finite ι]

variable (K ι) in
/-- Ideal for jet at zero; vanishing order argument. -/
def spice (n : ℕ) : Ideal (TateAlg ι K) :=
  Ideal.span (Set.range X) ^ n

lemma Degree.schwarz {f : TateAlg ι K →ₐ[K] B} {d : ℕ} (h : Degree f d)
    {b : B} (hb : ∀ z : B →ₐ[K] K, ‖z b‖ ≤ 1)
    {n : ℕ} (e : b ∈ (spice K ι n).map f)
    (x : B →ₐ[K] K) (r : K) (hr : ‖r‖ ≤ 1) (hr0 : r ≠ 0)
    (hx : ∀ i, ‖x (f (X i))‖ ≤ ‖r‖) :
    ‖x b‖ ≤ ‖r‖ ^ n := by
  let T : TateAlg Unit K := X ()
  let a (i) := x (f (X i)) / r
  obtain ⟨l,hl⟩ := disk_hom (K := K) (fun i => a i • T) fun z i => by
    rw [map_smul, smul_eq_mul, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (disk_le z _)
    dsimp [a]
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hr0)).mpr (hx i)
  obtain ⟨p,hp⟩ := disk_pt (fun _ : Unit => r) (fun _ => hr)
  have he : x.comp f = p.comp l := disk_hom_ext fun i => by
    simp [hl, T, a, hp, hr0]
  obtain ⟨D,i,j,s⟩ := exists_pushout f l
  obtain ⟨w,hx',hw⟩ := s.exists_lift x p he
  have ed : j (T ^ n) ∣ i b := by
    rw [map_pow, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    have u := Ideal.mem_map_of_mem i e
    unfold spice at u
    rw [Ideal.map_pow, Ideal.map_pow] at u
    refine Ideal.pow_right_mono ?_ n u
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨k,rfl⟩
    apply Ideal.mem_span_singleton.mpr
    change _ ∣ i (f (X k))
    rw [s.eqn_apply, hl, map_smul, Algebra.smul_def]
    exact dvd_mul_left _ _
  obtain ⟨c,hc⟩ := ed
  have pb : PowerBounded c := by
    apply (h.base_change s).pb_factor (T ^ n) (by intro d; simp [T])
    rw [← hc, powerBounded_iff K]
    exact pt_bound (fun z => hb (z.comp i))
  have lt : ‖w c‖ ≤ 1 := pb.le (Berk.pt w)
  rw [← hx', AlgHom.comp_apply, hc, map_mul, norm_mul,
    ← AlgHom.comp_apply, hw, map_pow, hp, norm_pow]
  exact mul_le_of_le_one_right (by positivity) lt

variable (K) in
def flavor (f : ι → A) (q : ℕ) : Ideal (pool K f) :=
  (spice K ι (q+1)).map (pulse K f)

lemma Stroke.spiced {q d : ℕ} (hq : 0 < q) (f g : ι → A)
    (hA : Parameters A (Nat.card ι))
    (b : ∀ (x : A →ₐ[K] K) i, ‖x (f i ^ q - g i)‖ ≤ 1)
    (c t : K) (hc : c ≠ 0) (ht : t ≠ 0) (htc : ‖t‖ ≤ ‖c‖)
    (gap : ‖t / c‖ ^ (q+1) < ‖t‖ ^ q)
    (h : Stroke K (c⁻¹ • f) d)
    (jet : ∀ i, poolIn K (c⁻¹ • f) (f i ^ q - g i) ∈ flavor K (c⁻¹ • f) q) :
    ∃ r : TateAlg ι K →ₐ[K] pool K (t⁻¹ • f), Degree r (q ^ Nat.card ι * d) ∧
      ∀ i, poolIn K (t⁻¹ • f) (g i) = t ^ q • r (X i) := by
  let u := t⁻¹ • f
  have hr : ‖t/c‖ ≤ 1 := by rw [norm_div, div_le_one (by positivity)]; exact htc
  have hr' : t/c ≠ 0 := div_ne_zero ht hc
  have e (i) : (c⁻¹ • f) i = (t/c) • u i := by
    simp only [u, Pi.smul_apply, smul_smul]
    congr 1
    field_simp
  obtain ⟨p,hp,pe⟩ := disk_powers K ι hq
  let j := (pulse K u).comp p
  let v i := (t^q)⁻¹ • poolIn K u (g i)
  have close (z : pool K u →ₐ[K] K) (i) : ‖z (j (X i)) - z (v i)‖ < 1 := by
    let x := z.comp (poolIn K u)
    have hx (k) : ‖x ((c⁻¹ • f) k)‖ ≤ ‖t/c‖ := by
      rw [e, map_smul, norm_smul]
      exact mul_le_of_le_one_right (by positivity) (pool_le K u z k)
    obtain ⟨y,hy⟩ := pool_pt x (fun k => (hx k).trans hr)
    have bound := h.degree.schwarz (b := poolIn _ _ _) (fun s => b (s.comp _) i) (jet i) y _ hr hr'
      (fun k => by rw [pulse_X, hy]; exact hx k)
    rw [hy] at bound
    have eq : j (X i) - v i = (t^q)⁻¹ • poolIn K u (f i ^ q - g i) := by
      simp [j, v, pe, u, smul_sub, smul_pow]
    rw [← map_sub, eq, map_smul, norm_smul, norm_inv, norm_pow,
      inv_mul_lt_iff₀ (by positivity), mul_one]
    exact lt_of_le_of_lt bound gap
  obtain ⟨r,he⟩ := disk_hom v (K := K) fun z i => by
    rw [← sub_sub_cancel (z (j (X i))) (z (v i)), sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact max_le (disk_le (z.comp j) i) (close z i).le
  have hj : Degree j _ := hp.trans (h.shrink hr hr' e).degree
  refine ⟨r, hj.perturb_disk (hA.dom (pool_dom K u)) r
    (fun z i => by rw [he]; exact close z i), fun i => ?_⟩
  rw [he]
  exact (smul_inv_smul₀ (pow_ne_zero q ht) _).symm

end OAI.AlgebraicGeometry.Langlands.Affinoid
