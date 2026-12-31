module
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Reading
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
Splitting bands. Touching and averaging.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Real Filter Tensor
open Tri

variable {I L H : Type} [Fintype I] [Fintype L] [Fintype H]

def share (_ : L ⊕ H ≃ I) : ℝ := Fintype.card L / (Fintype.card I : ℝ)

namespace share

variable (e : L ⊕ H ≃ I)

omit [Fintype H] in
theorem pos [Nonempty I] [Nonempty L] : 0 < share e := by unfold share; positivity

theorem le_one [Nonempty I] : share e ≤ 1 := by
  unfold share
  rw [div_le_one (by positivity), ← Fintype.card_congr e, Fintype.card_sum]
  exact_mod_cast Nat.le_add_right ..

theorem entropy [Nonempty I] [Nonempty L] :
    binEntropy (share e) ≤ share e * (1 + log (Fintype.card I)) := by
  have h : log (share e)⁻¹ ≤ log (Fintype.card I) := by
    refine log_le_log (inv_pos.mpr (pos e)) ?_
    unfold share
    rw [inv_div]
    exact div_le_self (by positivity) (by exact_mod_cast Fintype.card_pos (α := L))
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  rw [log_inv] at h
  linarith [mul_le_mul_of_nonneg_left h (pos e).le,
    self_sub_one_le_mul_log (sub_nonneg.mpr (le_one e))]

variable (R : Type) [Fintype R] [Nonempty R]

theorem ratio : share e =
    Fintype.card (L × R) /
      ((Fintype.card (L × R) : ℝ) + Fintype.card (H × R)) := by
  unfold share
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod]
  push_cast
  rw [← add_mul, mul_div_mul_right _ _ (by positivity)]

private theorem weight [Nonempty L] {a x y : ℝ}
    (h : ((Fintype.card (L × R) : ℝ) + Fintype.card (H × R)) * a =
      Fintype.card (L × R) * x + Fintype.card (H × R) * y) :
    a = share e * x + (1 - share e) * y := by
  rw [ratio e R]
  field_simp
  linarith

end share

variable {F S D R C : Type} [Field F] [Fintype D]
variable [Fintype R] [Nonempty R] [Fintype C]
variable {u : RawX F S} {fmt : Format S D} {k : ℝ}

theorem Desk.split [Nonempty D] [Nonempty I] [Nonempty L] [Nonempty H]
    (d : Desk u fmt k) {X : I → Tri F R D C} (hx : ∀ i, (X i).Full)
    (e : L ⊕ H ≃ I) :
    u.val fmt (band X) ≤
      share e * (u.val fmt (band (X ∘ e ∘ Sum.inl)) + k * (1 + log (Fintype.card I))) +
      (1 - share e) * u.val fmt (band (X ∘ e ∘ Sum.inr)) := by
  have hl : (band (X ∘ e ∘ Sum.inl)).Full := band_full fun _ ↦ hx _
  have hr : (band (X ∘ e ∘ Sum.inr)).Full := band_full fun _ ↦ hx _

  obtain ⟨_, w, wf⟩ := d.width
  have hw := (w.pair fmt hl.sound hr.sound wf).2
  rw [← share.ratio e R, ← split_band X e, d.reindex (band_full hx).sound] at hw
  linarith [mul_le_mul_of_nonneg_left (share.entropy e) d.nonneg]

namespace Reading

variable [CharZero F] {B : Ac.{0}} [Tensor B] [Rows B] [QLinear B]
variable {T : LMS B} {Z : Row B} (r : Reading u fmt T Z)

def sqd (X Y : Tri F R D C) : ℝ := dist (r.read X) (r.read Y) ^ 2

section

variable {R' C' : Type} [Fintype R'] [Nonempty R'] [Fintype C'] {X Y : Tri F R D C}

theorem move (hx : X.Full) (e : R ≃ R') :
    r.read (X.move e) = T.gate (.ofEquiv e) (r.read X) := by
  rw [← gate_ofEquiv, r.gate _ hx]

theorem reindex (hx : X.Full) (e : R ≃ R') (c : C ≃ C') :
    r.read (X.reindex e (.refl _) c) = T.gate (.ofEquiv e) (r.read X) := by
  rw [← r.move hx]
  have f := Free.col (X.move e) c
  exact le_antisymm (r.mono (f.full (hx.move e)) (.of_col (X.move e) c)) (r.mono (hx.move e) f)

theorem ht_reindex (hx : X.Full) (e : R ≃ R') (c : C ≃ C') :
    r.ht (X.reindex e (.refl _) c) = r.ht X := by
  rw [ht, ht, r.reindex hx, LMS.gate, T.rk_act]

theorem sqd_reindex (hx : X.Full) (hy : Y.Full) (e : R ≃ R') (c : C ≃ C') :
    r.sqd (X.reindex e (.refl _) c) (Y.reindex e (.refl _) c) = r.sqd X Y := by
  rw [sqd, sqd, r.reindex hx, r.reindex hy, LMS.gate, T.dist_act]

end

section

variable [Nonempty I] [Nonempty L] [Nonempty H] {X Y : I → Tri F R D C}

theorem ht_split (hx : ∀ i, (X i).Full) (e : L ⊕ H ≃ I) :
    r.ht (band X) =
      share e * r.ht (band (X ∘ e ∘ Sum.inl)) +
      (1 - share e) * r.ht (band (X ∘ e ∘ Sum.inr)) := by
  have hl : (band (X ∘ e ∘ Sum.inl)).Full := band_full fun _ ↦ hx _
  have hr : (band (X ∘ e ∘ Sum.inr)).Full := band_full fun _ ↦ hx _
  have h := share.weight e R (r.pair hl hl hr hr).1
  rw [← r.ht_reindex (band_full hx) (splitBand R e) (splitBand C e), split_band]
  unfold ht
  rw [h]
  ring

theorem sqd_split (hx : ∀ i, (X i).Full) (hy : ∀ i, (Y i).Full) (e : L ⊕ H ≃ I) :
    r.sqd (band X) (band Y) =
      share e * r.sqd (band (X ∘ e ∘ Sum.inl)) (band (Y ∘ e ∘ Sum.inl)) +
      (1-share e) * r.sqd (band (X ∘ e ∘ Sum.inr)) (band (Y ∘ e ∘ Sum.inr)) := by
  rw [← r.sqd_reindex (band_full hx) (band_full hy) (splitBand R e) (splitBand C e),
    split_band, split_band]
  refine share.weight e R ?_
  unfold sqd
  exact (r.pair (band_full fun _ ↦ hx _) (band_full fun _ ↦ hy _)
    (band_full fun _ ↦ hx _) (band_full fun _ ↦ hy _)).2

theorem ht_left [Nonempty D] (d : Desk u fmt k) (hx : ∀ i, (X i).Full)
    (he : r.ht (band X) = u.val fmt (band X)) (e : L ⊕ H ≃ I) :
    r.ht (band (X ∘ e ∘ Sum.inl)) ≤
      u.val fmt (band (X ∘ e ∘ Sum.inl)) + k * (1 + log (Fintype.card I)) := by
  have h := d.split hx e
  rw [← he, r.ht_split hx e] at h
  apply le_of_mul_le_mul_left _ (share.pos e)
  apply le_of_add_le_add_right (h.trans (add_le_add_right ?_ _))
  exact mul_le_mul_of_nonneg_left (r.dom (band_full fun _ ↦ hx _)) (sub_nonneg.mpr (share.le_one e))
end

private def peel {J : Type} [DecidableEq J] (i : J) :
    Unit ⊕ {j // j ≠ i} ≃ J :=
  (Equiv.sumComm ..).trans ((Equiv.optionEquivSumPUnit _).symm.trans (.optionSubtypeNe i))

/-- Touch on the band bounds every constituent height individually. -/
theorem ht_one [Nonempty D] [Nontrivial I] (d : Desk u fmt k) {X : I → Tri F R D C}
    (hx : ∀ i, (X i).Full)
    (he : r.ht (band X) = u.val fmt (band X)) (i : I) :
    r.ht (X i) ≤ u.val fmt (X i) + k * (1 + log (Fintype.card I)) := by
  classical
  have : Nonempty {j // j ≠ i} := (exists_ne i).elim fun j hj ↦ ⟨j, hj⟩
  have h := r.ht_left d hx he (peel i)
  have hf : (band (X ∘ peel i ∘ Sum.inl)).Full := band_full fun _ ↦ hx _
  rw [← r.ht_reindex hf (Equiv.punitProd R) (Equiv.punitProd C),
    ← d.reindex hf.sound (Equiv.punitProd R) (Equiv.punitProd C), band_unit] at h
  exact h

private theorem sqd_unit {X Y : Unit → Tri F R D C}
    (hx : ∀ i, (X i).Full) (hy : ∀ i, (Y i).Full) :
    r.sqd (band X) (band Y) = r.sqd (X ()) (Y ()) := by
  rw [← r.sqd_reindex (band_full hx) (band_full hy) (Equiv.punitProd R) (Equiv.punitProd C),
    band_unit, band_unit]

theorem sqd_band_le [Nonempty I] {X Y : I → Tri F R D C}
    (hx : ∀ i, (X i).Full) (hy : ∀ i, (Y i).Full) {a : ℝ}
    (h : ∀ i, r.sqd (X i) (Y i) ≤ a) :
    r.sqd (band X) (band Y) ≤ a := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases subsingleton_or_nontrivial I with hu | hu
    · let : Unique I := ⟨⟨Classical.ofNonempty⟩, fun _ ↦ Subsingleton.elim ..⟩
      let e : Unit ≃ I := Equiv.ofUnique _ _
      rw [← r.sqd_reindex (band_full hx) (band_full hy) (e.symm.prodCongr (.refl _))
        (e.symm.prodCongr (.refl _)), reindex_band, reindex_band,
        r.sqd_unit]
      case hx => exact fun _ ↦ hx _
      case hy => exact fun _ ↦ hy _
      exact h _
    · obtain ⟨i⟩ := hu.to_nonempty
      let e := peel i
      have : Nonempty {j // j ≠ i} := (exists_ne i).elim fun j hj ↦ ⟨j, hj⟩
      have hn' : Fintype.card {j // j ≠ i} < n := by
        rw [← hn, ← Fintype.card_congr e, Fintype.card_sum]
        simp
      rw [r.sqd_split hx hy e, r.sqd_unit]
      case hx => exact fun _ ↦ hx _
      case hy => exact fun _ ↦ hy _
      calc
        _ ≤ share e * a + (1 - share e) * a :=
          add_le_add (mul_le_mul_of_nonneg_left (h _) (share.pos e).le)
            (mul_le_mul_of_nonneg_left
              (ih _ hn' (fun _ ↦ hx _) (fun _ ↦ hy _) (fun _ ↦ h _) rfl)
              (sub_nonneg.mpr (share.le_one e)))
        _ = a := by ring

end Reading
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
