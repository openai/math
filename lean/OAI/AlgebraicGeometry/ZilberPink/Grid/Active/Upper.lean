module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Active.Shift
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CoordinateCost
import OAI.NumberTheory.Transcendence.PeriodBounds.Arena.CalculusProofs

/-!
Lower bound for band length via fractional-part tests at reduced volume.
Adapted from PeriodBounds.CuspComparison.DigitEntropy, Score, Slot.

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
open OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open Arena CuspComparison Theta
open scoped Alphabet NNReal

attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Arena.Facts.holds

variable {I : Type}
local notation "b₀" => Digit.val

private lemma small_plus_digit (N v : ℕ) [NeZero N] {x : ℝ} (hx : 0 ≤ x) (h : x < (N:ℝ)⁻¹) :
    ((Int.fract (x + (N:ℝ)⁻¹ * v) : ℝ) : ℂ) = x + digit (v : ZMod N) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  conv_lhs =>
    rw [← Nat.mod_add_div v N,Nat.cast_add,Nat.cast_mul,mul_add,
      inv_mul_cancel_left₀ hn.ne',← add_assoc,Int.fract_add_natCast]
  rw [Int.fract_eq_self.mpr, digit,ZMod.val_natCast,div_eq_inv_mul]
  · push_cast; rfl
  · refine ⟨by positivity,(add_lt_add_left h _).trans_le ?_⟩
    rw [add_comm,← mul_add_one, inv_mul_le_iff₀ hn,mul_one]
    exact_mod_cast Nat.mod_lt v (NeZero.pos N)

variable {m : ℕ} {B : DigitBand I} {C : Region} (h : C.all I ≤ B) (hc : C.lo = -(m:ℤ))
local notation "M" => b₀^m
local notation "cut" => DigitBand.cut B (DigitBand.lo (Region.all C I))
local notation "splitAt" => DigitBand.Parts.split cut

include h hc in
private lemma part_split (i : I) (x : Labels B) :
    part i x = ((splitAt x).1 i).xy + digit (((splitAt x).2 i).val : ZMod (M)) := by
  obtain ⟨a,b⟩ := h i
  change (B i).lo ≤ C.lo at a
  change C.hi ≤ (B i).hi at b
  have t : tick C.lo = ((M:ℕ):ℝ)⁻¹ := by rw [hc,tick_neg,tick_nat,Nat.cast_pow]
  have l : (B.low (C.all I).lo i).hi = C.lo := by
    simp [DigitBand.low,DigitBand.lo,Region.all]; have := C.le; omega
  have r : (B.high (C.all I).lo i).lo = C.lo := by
    simp [DigitBand.high,DigitBand.lo,Region.all]; have := C.le; omega
  have e : ((splitAt x).1 i).xy + ((splitAt x).2 i).xy = (x i).xy :=
    Word.split_xy (cut i) (x i)
  rw [part,Labels.xy,← e, Word.xy.eq_1 ((splitAt x).2 i),r,t]
  exact small_plus_digit _ _ (Word.xy_nonneg _) (by rw [← t,← l]; exact Word.xy_lt _)

variable [Fintype I] (e : Engine)

include h hc in
private lemma flown {a : e.arena (Labels B)} (ha : Lower 0 a) (i : I)
    {s D : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (q : (glass e).Quiet 1 a (fun x => s * part i x) 2 D) :
    (glass e).Quiet 1 (raise 1 (run splitAt a))
      (fun y => s * digit ((y.2 i).val : ZMod (M))) 2 (D+16) := by
  intro Q _ w sw hw
  let z := fun y => s * part i ((splitAt).symm y)
  refine ((law e).sub_tone _ _ z _ _).trans (add_le_add ?_ ?_)
  · apply ((law e).fee_flow ..).trans
    rw [(law e).toneRun]
    simpa [Function.comp_def,z] using q Q w sw hw
  let v := z - fun y => s * digit ((y.2 i).val : ZMod (M))
  have n (y r) : ‖tone v w y r‖ ≤ 4 := by
    rw [tone,norm_mul]
    have m : ‖v y‖ ≤ 2 := by
      simp only [v,z,Pi.sub_apply,← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hs.le]
      refine (mul_le_of_le_one_left (norm_nonneg _) hs').trans ((norm_sub_le ..).trans ?_)
      apply (add_le_add _ (norm_digit _)).trans (by norm_num : (1:ℝ)+1 ≤ 2)
      simp [part,abs_of_nonneg (Int.fract_nonneg (_ : ℝ))]
      exact (Int.fract_lt_one _).le

    exact (mul_le_mul m (hw r) (norm_nonneg _) zero_le_two).trans (by norm_num)
  have pred : Refines Prod.fst v := by
    intro y y' he
    simp only [v,z,Pi.sub_apply,part_split h hc,Equiv.apply_symm_apply,he]
    ring
  have t := ((law e).shift (ha.run splitAt) (by norm_num) sw n pred 1).1
  norm_num only [NNReal.coe_one,zero_add] at t
  exact t.trans (by norm_num)

local notation "N" => b₀^(Region.len C)

include hc in
/-- Quantitative hot-block test for the activity estimate.
Here B is a big ambient band and C is a test block in it. -/
theorem hot (hh : C.hi ≤ 0) {a : e.arena (Labels B)} (ha : Lower 0 a)
    {s D : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (q : ∀ i, (glass e).Quiet 1 a (fun x => s * part i x) 2 D)
    (hk : ((M:ℕ):ℝ) * ((N:ℕ):ℝ) ≤ e.k) :
    width (Labels (C.all I)) - e.arena.length (DigitBand.crop h a) ≤
      Fintype.card I * (√(Real.log ((N:ℕ):ℝ)) *
        (2 * (D+16+10 + 64 * (((M:ℕ):ℝ) * ((N:ℕ):ℝ) / e.k) * (3 - Real.log s)))) := by
  let u := run splitAt a
  let v := raise 1 u
  have hv : Lower 0 v := lower_flow (ha.run splitAt) _ _
  let f := (DigitBand.finish h).split
  let digitV := fun x : Labels (B.low (C.all I).lo) × _ => (f x.2).1
  have lo : -e.arena.length (DigitBand.crop h a) ≤ entropy v digitV := by
    have hp : gradeK (.refl _) v = gradeK splitAt a := by
      rw [show v = raise 1 u from rfl,kernel_fixed]
      unfold gradeK
      rw [show run (Equiv.refl _) u = u from run_id _]
    rw [DigitBand.crop,gradeQ_length, neg_neg, ← hp]
    apply entropy_gradeK

  have n : N ∣ M := pow_dvd_pow _ (show C.len ≤ m by unfold Region.len; omega)
  let l : Labels (C.all I) ≃+ (I → ZMod (N)) := .refl _
  have fee : width (Labels (C.all I)) - e.arena.length (DigitBand.crop h a) ≤
      defect digitV v (e.arena.anchor _ 1) := by
    rw [sub_eq_add_neg,add_comm,← le_sub_iff_add_le,sub_eq_neg_add]
    simpa only [one_mul] using lo.trans (entropy_via_digit f v 1)
  refine (fee.trans (aggregate l ..)).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  refine echo e n hk hv hs hs' _ _ ?_ (flown h hc e ha i hs hs' (q i))
  intro y
  rw [map_natCast]
  change _ = (Word.split ((DigitBand.finish h) i) (y.2 i)).1
  rw [Word.split,DigitRing.chart_apply]
  exact (DigitRing.low_apply ..).symm

end OAI.AlgebraicGeometry.ZilberPink.Grid.Activity
