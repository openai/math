module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs
public import OAI.NumberTheory.Langlands.PlacesRestrict

import OAI.NumberTheory.Langlands.FinPlace.ContactBasic
import OAI.ArithmeticGeometry.Langlands.IntegerMap
import OAI.NumberTheory.Langlands.BallField
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Branch places

Dictionary between embeddings, places and integral uniformizers. Also a
denominator clearing lemma used to avoid the local completed tensor
decomposition in `BoxBranchAPI`.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open _root_.NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

/-- The embedding represents this (finite) place. -/
def PlaceNorm (v : FinPlace K) (σ : K →+* Cp p) : Prop :=
  ∀ x, ‖σ x‖ = v.toPlace.abv x

variable {v : FinPlace K} {σ : K →+* Cp p}

namespace PlaceNorm

omit [NumberField K] in
private theorem norm_cast_p (σ : K →+* Cp p) :
    ‖σ ((p : 𝓞 K) : K)‖ = (p : ℝ)⁻¹ := by
  change ‖σ (algebraMap (𝓞 K) K p)‖ = _
  rw [map_natCast, map_natCast, ← map_natCast (algebraMap ℚ_[p] (Cp p)),
    norm_algebraMap', Padic.norm_p]

private theorem prime_of_mem_iff
    (h : ∀ x : 𝓞 K, ‖σ x‖ < 1 ↔ x ∈ v.asIdeal) : v.p.val = p := by
  rw [← Nat.prime_dvd_prime_iff_eq v.p.property (Fact.out : p.Prime),
    ← v.natCast_mem, ← h, norm_cast_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem mem_iff (h : PlaceNorm v σ) (x : 𝓞 K) : x ∈ v.asIdeal ↔ ‖σ x‖ < 1 := by
  rw [h, v.abv_int_lt_one_iff]

theorem prime (h : PlaceNorm v σ) : v.p.val = p :=
  prime_of_mem_iff (fun x ↦ (h.mem_iff x).symm)

theorem of_mem_iff (h : ∀ x : 𝓞 K, ‖σ x‖ < 1 ↔ x ∈ v.asIdeal) : PlaceNorm v σ := by
  let a := (NormedField.toAbsoluteValue (Cp p)).comp σ.injective
  have he : v.toPlace.abv = a := by
    apply v.abv_unique a h
    rw [prime_of_mem_iff h, ← map_natCast (algebraMap (𝓞 K) K)]
    exact norm_cast_p σ
  intro x
  rw [he]
  rfl

theorem exists_place (σ : K →+* Cp p) : ∃ v, PlaceNorm v σ := by
  let f := (unitBall.residue (Cp p)).comp (integerMap σ)
  let I := RingHom.ker f
  have h (x : 𝓞 K) : ‖σ x‖ < 1 ↔ x ∈ I :=
    (unitBall.residue_eq_zero (x := integerMap σ x)).symm
  have : I ≠ ⊥ := by
    have hp : (p : 𝓞 K) ∈ I := by
      rw [← h, norm_cast_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    exact fun he ↦ (Nat.cast_ne_zero (R := 𝓞 K)).mpr (Fact.out : p.Prime).ne_zero
      (by rwa [he, Ideal.mem_bot] at hp)
  exact ⟨⟨I,RingHom.ker_isPrime f,this⟩, of_mem_iff h⟩

theorem unique (h : PlaceNorm v σ) {w} (h' : PlaceNorm w σ) : v = w :=
  Place.finite.inj (Place.ext fun x ↦ (h x).symm.trans (h' x))

theorem restrict {F : Type} [Field F] [NumberField F] (h : PlaceNorm v σ) (f : F →+* K) :
    PlaceNorm (v.restrict f) (σ.comp f) :=
  fun x ↦ (h _).trans (v.abv_restrict f x).symm

theorem scale (h : PlaceNorm v σ) :
    (v.scale : ℝ)⁻¹ = pRad p (1 / v.absRamIdx) := by
  rw [pRad, FinPlace.scale, h.prime, NNReal.coe_rpow, NNReal.coe_natCast, one_div,
    Real.rpow_neg (by positivity)]

open WithZero WithZeroMulInt in
theorem abv_int_eq_scale {v : FinPlace K} (π : 𝓞 K) :
    v.toPlace.abv π = (v.scale : ℝ)⁻¹ ↔ v.intValuation π = exp (-1) := by
  change v.toPlace.abv (algebraMap _ K π) = _ ↔ _
  rw [v.abv_eq, v.valuation_of_algebraMap,
    ← (toNNReal_strictMono v.one_lt_scale).injective.eq_iff,
    toNNReal_neg_apply _ exp_ne_zero]
  change _ ↔ _ = v.scale ^ (-1 : ℤ)
  rw [zpow_neg_one, ← NNReal.coe_inv, NNReal.coe_inj]

theorem uniform (h : PlaceNorm v σ) {π : 𝓞 K}
    (hv : v.intValuation π = WithZero.exp (-1)) : Uniform σ π v.absRamIdx where
  pos := v.absRamIdx_pos
  norm := by rwa [h, ← h.scale, abv_int_eq_scale]
  maximal x hx := by
    rw [h, h, (abv_int_eq_scale _).mpr hv]
    exact v.abv_le_inv_scale ((h.mem_iff x).mpr hx)

theorem uniform_exists (h : PlaceNorm v σ) : ∃ π, Uniform σ π v.absRamIdx := by
  obtain ⟨π,hv⟩ := v.intValuation_exists_uniformizer
  exact ⟨π,h.uniform hv⟩

end PlaceNorm

namespace AinfOrder.Uniform

omit [NumberField K]

variable {π π' : 𝓞 K} {e e' : ℕ}

theorem lt_one (h : Uniform σ π e) : ‖σ π‖ < 1 := by
  rw [h.norm]
  have he : 0 < 1 / (e : ℝ) := one_div_pos.mpr (by exact_mod_cast h.pos)
  simpa using pRad_strictAnti p he

theorem unique (h : Uniform σ π e) (h' : Uniform σ π' e') : e = e' := by
  have he := le_antisymm (h'.maximal _ h.lt_one) (h.maximal _ h'.lt_one)
  rwa [h.norm, h'.norm, pRad_inj, one_div, one_div, inv_inj, Nat.cast_inj] at he

end AinfOrder.Uniform

namespace PlaceNorm

theorem uniform_iff (h : PlaceNorm v σ) {π : 𝓞 K} {e} :
    Uniform σ π e ↔ v.intValuation π = WithZero.exp (-1) ∧ e = v.absRamIdx := by
  constructor
  · intro hu
    obtain ⟨π',hu'⟩ := h.uniform_exists
    have := hu.unique hu'
    subst e
    exact ⟨(abv_int_eq_scale _).mp (by rw [← h, hu.norm, h.scale]), rfl⟩
  · rintro ⟨hv,rfl⟩
    exact h.uniform hv

/-- Congruent places, as tested on integer residues. -/
theorem of_equiv (h : PlaceNorm v σ) {τ : K →+* Cp p}
    (hτ : ∀ x : 𝓞 K, ‖τ x‖ < 1 ↔ ‖σ x‖ < 1) : PlaceNorm v τ :=
  of_mem_iff (fun x ↦ (hτ x).trans (h.mem_iff x).symm)

end PlaceNorm

theorem box_clear_den (σ : K →+* Cp p) {x y : 𝓞 K} (h : ‖σ x‖ ≤ ‖σ y‖) :
    ∃ a b : 𝓞 K, ‖σ a‖ = 1 ∧ a * x = b * y := by
  by_cases hy : y = 0
  · subst y
    have hx : x = 0 := by
      apply Subtype.ext
      change ‖σ _‖ ≤ ‖σ 0‖ at h
      rwa [map_zero, norm_zero, norm_le_zero_iff, map_eq_zero] at h
    exact ⟨1,1,by simp,by rw [hx]⟩
  have hy' : (y : K) ≠ 0 := fun hh ↦ hy (Subtype.ext hh)
  obtain ⟨v,hv⟩ := PlaceNorm.exists_place σ
  obtain ⟨b,⟨a,ha⟩,he⟩ := v.exists_primeCompl_mul_eq_of_integer ((x : K) / y)
    (by rwa [← v.abv_le_one_iff, ← hv, map_div₀, norm_div,
      div_le_one (norm_pos_iff.mpr ((map_ne_zero σ).mpr hy'))])
  refine ⟨a,b, le_antisymm (norm_integer_le_one σ a)
    (le_of_not_gt ((hv.mem_iff a).not.mp ha)), ?_⟩
  apply Subtype.ext
  change (a : K) * x = (b : K) * y
  change (x : K) / y * a = b at he
  rwa [mul_comm, ← div_eq_iff hy', mul_div_right_comm]

end OAI.ArithmeticGeometry.Langlands
