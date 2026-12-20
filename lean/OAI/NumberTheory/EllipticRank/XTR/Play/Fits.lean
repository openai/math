module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Dials

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

abbrev pound := SlackS 692000000

variable {A B : NSA.Obj.{0}}

@[local trop_trigger hlog] private theorem nn (x : ℝˢ) :
    0 ≤ hlog (max 1 x) ∧ hlog (max 1 x) ≤ max 1 x := by
  standardize
  exact ⟨Real.log_nonneg (le_max_left ..), Real.log_le_self (by positivity)⟩

def Fits (A : NSA.Obj.{0}) := pound.Mod (hlog (max 1 (hcard A : ℝˢ)))

theorem Fits.prod (a : Fits A) (b : Fits B) : Fits (A ×ᵢ B) := by
  have : hlog (max 1 (hcard (A ×ᵢ B) : ℝˢ)) ≤
      hlog (max 1 (hcard A : ℝˢ)) + hlog (max 1 (hcard B : ℝˢ)) := by
    standardize
    rw [Nat.card_prod, Nat.cast_mul, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left ..) (le_max_left ..))
      (mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (by positivity))
  unfold Fits at *
  trop

theorem Fits.arr [fin : HFinite A] (b : Fits B) (m : pound.Mod (hcard A)) : Fits (A ⟶ᵢ B) := by
  have : hlog (max 1 (hcard (A ⟶ᵢ B) : ℝˢ)) ≤
      hcard A * hlog (max 1 (hcard B : ℝˢ)) := by
    standardize with fin
    rw [Nat.card_fun, Nat.cast_pow, ←Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact max_le (one_le_pow₀ (le_max_left ..))
      (pow_le_pow_left₀ (by positivity) (le_max_right ..) _)
  unfold Fits at *
  trop

theorem Fits.of (m : pound.Mod (hcard A)) : Fits A := by unfold Fits; trop

theorem Fits.cloud (a : Fits A) : (hcard A : ℝˢ) ≤ Cloud 685000000 := by
  have : hlog (max 1 (hcard A : ℝˢ)) ≤ Slack 685000000 := by
    unfold Fits at a; trop
  unfold Cloud
  apply le_trans (le_max_right 1 _)
  standardize with this
  exact (Real.log_le_iff_le_exp (by positivity)).mp this

theorem Fits.test [HFinite A] (a : Fits A) : Testable A := by
  rw [testable_iff_card]
  trop [a.cloud]

theorem fits_finset [f : HFinite A] (m : pound.Mod (hcard A)) : Fits (HFinset A) := by
  unfold Fits
  have : hlog (max 1 (hcard (HFinset A) : ℝˢ)) = hcard A * hlog 2 := by
    standardize with f
    let := Fintype.ofFinite A
    simp only [Nat.card_eq_fintype_card, Fintype.card_finset]
    push_cast
    rw [max_eq_right (one_le_pow₀ (by norm_num)),Real.log_pow]
  trop [hlog_two]

@[scoped trop_trigger hnatCast] theorem card_fin_cast (n : ℕˢ) :
    (hcard (HFin n) : ℝˢ) = n := by rw [hcard_hFin]
@[scoped trop_trigger hnatCast] theorem card_prod_cast (A B : NSA.Obj.{0}) :
    (hcard (A ×ᵢ B) : ℝˢ) = hcard A * (hcard B : ℝˢ) := by standardize; simp
@[scoped trop_trigger hnatCast] theorem card_bit_cast : (hcard Bit : ℝˢ) = 2 := by
  standardize; simp [Nat.card_eq_fintype_card]

theorem fits_bit : Fits Bit := .of (by trop)
theorem fits_reads : Fits Reads := fits_finset (by trop)
scoped instance : HFinite Reads := by standardize; infer_instance
scoped instance : Testable Reads := fits_reads.test

end OAI.NumberTheory.RankCircuits.XTR.Player
