module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.Tests
public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.BasicTop
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.LinearAlgebra.Langlands.Interpolation

/-!
# Finite-dimensional expansion for GJ

Suppose evaluation on K translates separates vectors. Then the GJ
integrals against arbitrary coefficients are determined by those
evaluations, by fixed linear combinations employing K-finite vectors.

Here we work entirely with coefficients and never need vector-valued
meromorphic functions or noncompact vector integrals. We do the
interpolation inside a finite-dimensional space *before* removing
compact cutoffs.

Using hypothesis `WeakCompact` of existence of compact-set integrals
in the smooth vectors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open LinearAlgebra.Langlands

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {π : HilbRep (MGL n K)} {ev : π.Smooth →L[ℂ] ℂ}

/-- Translates of a functional. -/
def shift (ev : π.Smooth →L[ℂ] ℂ) (h : MGL n K) : π.Smooth →L[ℂ] ℂ :=
  ev.comp (π.sρ h)

lemma coeff_shift (ev : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) (g h : MGL n K) :
    coeff (shift ev g) v h = coeff ev v (g*h) :=
  (coeff_mul ..).symm

/-- Compact model separates vectors. -/
def Separates (ev : π.Smooth →L[ℂ] ℂ) : Prop :=
  ∀ v, (∀ k : maxK n K, shift ev k.val v = 0) → v = 0

private def recSpace (π : HilbRep (MGL n K)) {r : ℕ} (p : Fin r → maxK n K)
    (c : maxK n K → Fin r → ℂ) : Submodule ℂ π.Smooth where
  carrier := {v | ∀ k : maxK n K,
    ∑ j, c k j • π.sρ (p j).val v = π.sρ k.val v}
  zero_mem' := by simp
  add_mem' hx hy k := by simp [smul_add, Finset.sum_add_distrib, hx k, hy k]
  smul_mem' t v hv k := by
    simp only [map_smul]
    rw [← hv k, Finset.smul_sum]
    simp only [smul_comm t]

private lemma rec_interp (he : Separates ev) {r : ℕ} (p : Fin r → maxK n K)
    (c : maxK n K → Fin r → ℂ) :
    ∃ (m : ℕ) (k : Fin m → maxK n K) (w : Fin m → π.Smooth),
      (∀ j, π.KFinite (maxK n K) (w j)) ∧
      ∀ v ∈ recSpace π p c, ∑ j, shift ev (k j).val v • w j = v := by
  let S := recSpace π p c
  let L (k : maxK n K) := (shift ev k.val).toLinearMap
  let L0 : S →ₗ[ℂ] (Fin r → ℂ) := LinearMap.pi (fun j => (L (p j)).comp S.subtype)
  have inj : Function.Injective L0 := by
    refine (injective_iff_map_eq_zero L0).mpr (fun v hv => Subtype.ext ?_)
    apply he
    intro k
    change ev (π.sρ k.val v.val) = 0
    rw [← v.property k, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, show ev (π.sρ (p j).val v.val) = 0 from congrFun hv j, smul_zero]
  have : FiniteDimensional ℂ S := FiniteDimensional.of_injective L0 inj
  obtain ⟨m, k, w, hw, h⟩ := exists_interp_submodule S L (fun v _ => he v)
  refine ⟨_, k, w, fun j => ?_, h⟩
  let f (g : maxK n K) := π.sVal (π.sρ g.val (w j))
  have fg := Submodule.fg_span (R := ℂ) (Set.finite_range (f ∘ p))
  refine fg.of_le (Submodule.span_le.mpr ?_)
  rintro _ ⟨g, rfl⟩
  change π.sVal (π.sρ g.val (w j)) ∈ Submodule.span ℂ (Set.range (f ∘ p))
  rw [← hw j g, map_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

def kTest (θ : MGL n K ≃* MGL n K) (P : Test n K) (a : LocalChar K)
    (k : maxK n K) : Test n K :=
  let b := θ.symm k.val
  (a (det b⁻¹) : ℂ) • left b P

variable [MeasurableSpace K] [BorelSpace K]

/-- Compact integrals in smooth vectors. -/
def WeakCompact (π : HilbRep (MGL n K)) : Prop :=
  ∀ S : Set (MGL n K), IsCompact S → ∀ f : MGL n K → π.Smooth, Continuous f →
    ∃ v, ∀ L : π.Smooth →L[ℂ] ℂ, L v = ∫ g in S, L (f g) ∂(localHaar n K)

private def cutLinear (W : MGL n K → ℂ) (hc : Continuous W)
    (a : LocalChar K) (s : ℂ) (S : Set (MGL n K)) (hS : IsCompact S) :
    Test n K →ₗ[ℂ] ℂ where
  toFun P := ∫ g in S, fn P a W s g ∂(localHaar n K)
  map_add' P Q := by
    rw [← integral_add]
    · simp [fn, add_mul]
    · exact (continuous_fn hc).continuousOn.integrableOn_compact hS
    · exact (continuous_fn hc).continuousOn.integrableOn_compact hS
  map_smul' c P := by simp [fn, mul_assoc, integral_const_mul]

section
variable {θ : MGL n K ≃* MGL n K} (hθ : Continuous θ)
  (hk : ∀ k : maxK n K, θ.symm k.val ∈ maxK n K)
  (P : Test n K) (a : LocalChar K)

include hk

private lemma cutoff_shift (S : Set (MGL n K))
    (hi : ∀ g ∈ maxK n K, (g * ·) ⁻¹' S = S)
    (v : π.Smooth) (L : π.Smooth →L[ℂ] ℂ) (k : maxK n K) (s : ℂ) :
    (∫ g in S, fn P a (coeff (shift L k.val) v ∘ θ) s g ∂(localHaar n K)) =
    ∫ g in S, fn (kTest θ P a k) a (coeff L v ∘ θ) s g ∂(localHaar n K) := by
  let b := θ.symm k.val
  rw [← (measurePreserving_mul_left (localHaar n K) b).setIntegral_preimage_emb
        (Homeomorph.mulLeft b).measurableEmbedding
        (fn (kTest θ P a k) a (coeff L v ∘ θ) s) S,
    hi b (hk k)]
  have e : coeff (shift L k.val) v ∘ θ = fun g => (coeff L v ∘ θ) (b*g) := by
    funext g
    simp [coeff_shift, b]
  rw [e]
  refine integral_congr_ae (.of_forall fun g => ?_)
  rw [fn_translate, wt_apply, nu_of_mem_maxK ((maxK n K).inv_mem (hk k))]
  dsimp only [fn, kTest, b]
  rw [smul_apply, smul_eq_mul, mul_one]
  ring

include hθ
variable {r : ℕ} {p : Fin r → maxK n K} {c : maxK n K → Fin r → ℂ}
  (recTest : ∀ k, ∑ j, c k j • kTest θ P a (p j) = kTest θ P a k)
include recTest

private lemma cutoff_space (he : Separates ev) (wc : WeakCompact π)
    (S : Set (MGL n K)) (hS : IsCompact S) (hi : ∀ g ∈ maxK n K, (g * ·) ⁻¹' S = S)
    (v : π.Smooth) (s : ℂ) :
    ∃ u ∈ recSpace π p c, ∀ L : π.Smooth →L[ℂ] ℂ,
      L u = ∫ g in S, fn P a (coeff L v ∘ θ) s g ∂(localHaar n K) := by
  let f (g : MGL n K) := (P g.val * wt a s g) • π.sρ (θ g) v
  have orbit := (π.continuous_sρ v).comp hθ
  have cf : Continuous f :=
    ((P.continuous.comp Units.continuous_val).mul (continuous_wt ..)).smul orbit
  obtain ⟨u, hu⟩ := wc S hS f cf
  have e (L : π.Smooth →L[ℂ] ℂ) :
      L u = ∫ g in S, fn P a (coeff L v ∘ θ) s g ∂(localHaar n K) := by
    rw [hu]
    simp [f, fn, coeff_apply, mul_right_comm]
  refine ⟨u, fun k => ?_, e⟩
  rw [← sub_eq_zero]
  refine he _ (fun h => ?_)
  let L := shift ev h.val
  let T := cutLinear (coeff L v ∘ θ) (L.continuous.comp orbit) a s S hS
  have rL (x : maxK n K) : L (π.sρ x.val u) = T (kTest θ P a x) := by
    change shift L x.val u = _
    rw [e, cutoff_shift hk _ _ S hi]
    rfl
  change L _ = 0
  simp_rw [map_sub, map_sum, map_smul, rL, ← map_smul, ← map_sum, recTest, sub_self]
end
open scoped Pointwise

omit [IsArch K] [MeasurableSpace K] [BorelSpace K] in
private lemma exhaustion :
    ∃ S : ℕ → Set (MGL n K), (∀ i, IsCompact (S i)) ∧ Monotone S ∧
      ⋃ i, S i = Set.univ ∧ ∀ i g, g ∈ maxK n K → (g * ·) ⁻¹' S i = S i := by
  let S i := (maxK n K : Set (MGL n K)) * compactCovering _ i
  have le i g (hg : g ∈ maxK n K) (x) (hx : x ∈ S i) : g * x ∈ S i := by
    obtain ⟨u, hu, y, hy, rfl⟩ := hx
    exact ⟨_, (maxK n K).mul_mem hg hu, y, hy, mul_assoc ..⟩
  refine ⟨S, fun _ => (isCompact_maxK ..).mul (isCompact_compactCovering ..), ?_, ?_, ?_⟩
  · exact fun i j hij => Set.mul_subset_mul (by rfl) (compactCovering_subset _ hij)
  · apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, compactCovering _ i by rw [iUnion_compactCovering]; trivial)
    exact Set.mem_iUnion.mpr ⟨i, 1, (maxK n K).one_mem, x, hi, one_mul _⟩
  · intro i g hg
    ext x
    change g*x ∈ S i ↔ _
    exact ⟨fun h => by simpa using le i _ ((maxK n K).inv_mem hg) _ h, le i g hg x⟩

lemma Converges.shift {θ : MGL n K ≃* MGL n K} {v : π.Smooth} {a} {s}
    (hi : Converges a (coeff ev v ∘ θ) s) (g : MGL n K) :
    Converges a (coeff (GJ.shift ev g) v ∘ θ) s := by
  have e : coeff (GJ.shift ev g) v ∘ θ = fun h => (coeff ev v ∘ θ) (θ.symm g * h) := by
    funext
    simp [coeff_shift]
  rw [e]
  exact hi.translate _

/-- The expansion using the given sample points and vectors. -/
def Interp (ev : π.Smooth →L[ℂ] ℂ) (θ : MGL n K ≃* MGL n K)
    (P : Test n K) (a : LocalChar K) {m : ℕ} (k : Fin m → maxK n K) (w : Fin m → π.Smooth) :
    Prop :=
  ∀ {v : π.Smooth} {s}, Converges a (coeff ev v ∘ θ) s →
    ∀ {L : π.Smooth →L[ℂ] ℂ}, Converges a (coeff L v ∘ θ) s →
    Z P a (coeff L v ∘ θ) s =
      ∑ j, Z P a (coeff (shift ev (k j).val) v ∘ θ) s * L (w j)

private lemma interp_of_rec {θ : MGL n K ≃* MGL n K} (hθ : Continuous θ)
    (hk : ∀ k : maxK n K, θ.symm k.val ∈ maxK n K)
    (he : Separates ev) (wc : WeakCompact π)
    {P : Test n K} {a : LocalChar K}
    {r} {p : Fin r → maxK n K} {c : maxK n K → Fin r → ℂ}
    (recTest : ∀ k, ∑ j, c k j • kTest θ P a (p j) = kTest θ P a k)
    {m} {k : Fin m → maxK n K} {w : Fin m → π.Smooth}
    (hw : ∀ v ∈ recSpace π p c, ∑ j, shift ev (k j).val v • w j = v) :
    Interp ev θ P a k w := by
  intro v s hi L hl
  obtain ⟨S, hS, hm, hu, hkS⟩ := exhaustion (n := n) (K := K)
  choose u hum heq using fun i =>
    cutoff_space hθ hk P a recTest he wc _ (hS i) (hkS i) v s
  have lim (L : π.Smooth →L[ℂ] ℂ) (h : Converges a (coeff L v ∘ θ) s) :
      Tendsto (fun i => L (u i)) atTop (𝓝 (Z P a (coeff L v ∘ θ) s)) := by
    have h := tendsto_setIntegral_of_monotone (fun i => (hS i).measurableSet)
      hm (h P).integrableOn
    rw [hu, setIntegral_univ] at h
    simp_rw [heq]
    exact h
  apply tendsto_nhds_unique (lim L hl)
  have l (j) := (lim _ (hi.shift (k j).val)).mul_const (L (w j))
  apply (tendsto_finsetSum _ (fun j _ => l j)).congr
  intro i
  simpa [map_sum] using congrArg L (hw _ (hum i))

omit [MeasurableSpace K] [BorelSpace K] in
private lemma fg_kTest (θ : MGL n K ≃* MGL n K)
    (hk : ∀ k : maxK n K, θ.symm k.val ∈ maxK n K)
    {P : Test n K} (hp : P ∈ matGauss n n K) (a : LocalChar K) :
    (Submodule.span ℂ (Set.range (kTest θ P a))).FG :=
  fg_left (ι := maxK n K) hp (fun k => θ.symm k.val) hk
    (fun k => (a (det (θ.symm k.val)⁻¹) : ℂ))

theorem exists_interp_pair (he : Separates ev) (wc : WeakCompact π)
    {P Q : Test n K} (hp : P ∈ matGauss n n K) (hq : Q ∈ matGauss n n K) (a : LocalChar K) :
    ∃ (m : ℕ) (k : Fin m → maxK n K) (w : Fin m → π.Smooth),
      (∀ j, π.KFinite (maxK n K) (w j)) ∧
      Interp ev (.refl _) P a k w ∧ Interp ev contragredient Q a⁻¹ k w := by
  obtain ⟨_, p, c, h₁, h₂⟩ := recurrence_pair (fg_kTest (.refl _) (fun k => k.prop) hp a)
    (fg_kTest contragredient (fun k => contragredient_mem_maxK k.prop) hq a⁻¹)
  obtain ⟨m, k, w, hk, h⟩ := rec_interp he p c
  exact ⟨m, k, w, hk, interp_of_rec (θ := .refl _) continuous_id (fun k => k.prop) he wc h₁ h,
    interp_of_rec (θ := contragredient) continuous_contragredient (fun k => contragredient_mem_maxK k.prop)
      he wc h₂ h⟩

end OAI.NumberTheory.Langlands.ArchRS.GJ
