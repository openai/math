module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Pin
public import OAI.NumberTheory.Langlands.LFieldGroup
public import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.Place.ProductFormula

/-!
# Scalar logarithm and place slices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Function Filter

namespace Pin

lemma located (x : AlgClosure ℚ) : ∃ (F : LField) (y : F), F.emb y = x := by
  let F : LField := ⟨IntermediateField.adjoin ℚ {x},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)⟩
  exact ⟨F, LField.mem_subfield.mp (IntermediateField.mem_adjoin_simple_self ℚ x)⟩

variable {K : Type} [Field K] [NumberField K]

lemma finite_log (x : K) : (support (fun v : Place K ↦ Real.log (v.abv x))).Finite := by
  change ∀ᶠ v : Place K in cofinite, Real.log (v.abv x) = 0
  by_cases hx : x = 0
  · simp [hx]
  filter_upwards [Place.eventually_abv_eq_one hx] with _ h
  rw [h, Real.log_one]

def atLog (x : K) : Place K →₀ ℝ := .ofSupportFinite _ (finite_log x)

/-- The log pin (not negated); convention zero for zero scalar. -/
def log (x : AlgClosure ℚ) : Pin :=
  ⟨fun p ↦ Real.log (p.abv x), by
    obtain ⟨F, y, rfl⟩ := located x
    have : (fun p : PinPoint ↦ Real.log (p.abv (F.emb y))) = (up F (atLog y)).toFun := by
      funext p; rw [← p.abv_place F y]; rfl
    rw [this]
    exact (up F (atLog y)).valid⟩

variable (x : AlgClosure ℚ)

@[simp] lemma log_apply (p : PinPoint) : log x p = Real.log (p.abv x) := rfl

lemma log_field (j : K →+* AlgClosure ℚ) (y : K) :
    log (j y) = atField j (atLog y) := by
  ext p
  rw [log_apply, ← p.abv_restrict j]
  rfl

lemma through_log (F : LField) (y : F) : (log (F.emb y)).Through F := by
  rw [log_field]; exact through_up _ _

@[simp] lemma log_zero : log 0 = 0 := Voice.ext fun _ ↦ by simp

@[simp] lemma log_one : log 1 = 0 := Voice.ext fun _ ↦ by simp

lemma log_mul {x y : AlgClosure ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log (x * y) = log x + log y := by
  ext p; simp [Real.log_mul, hx, hy]

@[simp] lemma log_inv : log x⁻¹ = -log x := Voice.ext fun _ ↦ by simp

lemma log_galois (σ : AbsGal ℚ) : log (σ x) = σ • log x :=
  Voice.ext fun _ ↦ by simp [PinPoint.abv_smul]

lemma charge_atLog (y : K) : charge (atLog y) = 0 := by
  rw [charge_eq]
  change ∑ᶠ v : Place K, v.weight * Real.log (v.abv y) = 0
  by_cases h : y = 0
  · simp [h]
  calc
    _ = (∑ᶠ v : Place K, Real.log (modulus v.Comp (algebraMap K _ y))) *
        (Module.finrank ℚ K : ℝ)⁻¹ := by
      rw [finsum_mul]
      refine finsum_congr fun v ↦ ?_
      rw [Place.weight, coe_modulus, v.norm_algebraMap, Real.log_pow]
      ring
    _ = 0 := by
      rw [← Real.log_finprod, Place.product_formula_real h, Real.log_one, zero_mul]
      intro v
      rw [coe_modulus, v.norm_algebraMap]
      exact pow_pos (v.abv.pos h) _

@[simp] lemma width_log : width (log x) = 0 := by
  obtain ⟨F, y, rfl⟩ := located x
  rw [log_field, width_atField, charge_atLog]

end Pin

namespace PinPoint

lemma exists_smul {x y : PinPoint} {F : LField} (h : x.place F = y.place F) :
    ∃ σ ∈ F.U, σ • x = y := by
  let b (z : PinPoint) := z.abv.comp
    (F.base.barEquiv F.base.finite).symm.toRingHom.injective
  have he (z : PinPoint) (t : F) : b z (algebraMap F _ t) = (z.place F).abv t := by
    change z.abv (F.base.emb F.base.finite t) = _
    rw [F.base_emb, abv_place]
  obtain ⟨σ, hσ⟩ := (x.place F).exists_gal_abv (b x) (b y) (he x) (by rw [h]; exact he y)
  refine ⟨F.base.galMap σ, ⟨σ, rfl⟩, ext ?_⟩
  ext t
  have hkey (t : AlgClosure ℚ) : y.abv (F.base.galMap σ t) = x.abv t := by
    have h' := hσ (F.base.bar t)
    rw [← F.base.bar_galMap] at h'
    change y.abv ((F.base.barEquiv F.base.finite).symm _) =
      x.abv ((F.base.barEquiv F.base.finite).symm _) at h'
    simpa only [ClosureHom.barEquiv_symm_bar] using h'
  rw [abv_smul, ← hkey]
  simp

lemma exists_smul_rat {x y : PinPoint} (h : x.rational = y.rational) :
    ∃ σ : AbsGal ℚ, σ • x = y := by
  obtain ⟨σ, hσ⟩ := x.rational.exists_gal_abv x.abv y.abv x.abv_rat (by rw [h]; exact y.abv_rat)
  refine ⟨σ, ext ?_⟩
  ext t
  rw [abv_smul, ← hσ]
  simp

end PinPoint

namespace Pin

open TopologicalSpace
open scoped Classical

variable (o : PinPoint) (U : Clopens (AbsGal ℚ))

lemma eventually_slice : ∀ᶠ F in atTop, FactorsThrough
    (fun x ↦ ∃ σ ∈ U, σ • o = x) (fun x ↦ x.place F) := by
  obtain ⟨s, t, hs, _, h1, ht, h⟩ := generalized_tube_lemma (isCompact_singleton (x := 1))
    U.isClosed.isCompact (U.isOpen.preimage continuous_mul) (by
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      exact Set.mem_preimage.mpr (by simpa using hy))
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs
    (h1 (Set.mem_singleton _))
  filter_upwards [eventually_ge_atTop (LField.fixed H.toOpenSubgroup)] with F hF x y e
  have hle : F.U ≤ H.toOpenSubgroup := by simpa using LField.U_le.mpr hF
  have hdir {x y : PinPoint} (e : x.place F = y.place F) :
      (∃ σ ∈ U, σ • o = x) → ∃ σ ∈ U, σ • o = y := by
    rintro ⟨σ, hσ, hx⟩
    obtain ⟨ρ, hr, rfl⟩ := PinPoint.exists_smul e
    exact ⟨ρ * σ, h (a := (ρ, σ)) ⟨hH (hle hr), ht hσ⟩, by rw [mul_smul, hx]⟩
  exact propext ⟨hdir e, hdir e.symm⟩

/-- Unit pins on a clopen slice of an orbit. -/
def slice : Pin :=
  ⟨(fun x ↦ if ∃ σ ∈ U, σ • o = x then 1 else 0), show Good _ from {
    factors := by
      filter_upwards [eventually_slice o U] with F h x y e
      simp only [show (∃ σ ∈ U, σ • o = x) ↔ (∃ σ ∈ U, σ • o = y) from (h e).to_iff]
    finite := by
      filter_upwards [eventually_cofinite_ne o.rational] with _ hv x hx
      refine ite_eq_right ?_
      rintro ⟨σ, _, rfl⟩
      exact hv (hx.symm.trans (o.rational_smul σ))
  }⟩

lemma slice_apply (x : PinPoint) : slice o U x =
    if ∃ σ ∈ U, σ • o = x then 1 else 0 := rfl

lemma slice_nonneg : 0 ≤ slice o U := fun _ ↦ by simp [slice_apply]; split <;> simp

lemma slice_le_base : slice o U ≤ base o.rational := by
  intro x
  rw [slice_apply]
  split
  · rename_i hx
    obtain ⟨_, _, rfl⟩ := hx
    simp
  · exact base_nonneg _ _

end Pin

end OAI.NumberTheory.Langlands.BlochKato.TP
