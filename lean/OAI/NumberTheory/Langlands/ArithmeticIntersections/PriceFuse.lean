module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Aurora
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.CanSpecGroups

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PartGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.PlaceLen

/-!
# Fusing sector tests

Full relay: after upgrade, use Resonance on a subfield's slots,
group at that subfield. This gives activity there too, and prices.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Groups

variable {R : Arith} [R.Grouping]
  {ι : Type} {u : R.Place} {v : ι → R.Place}
  {s : Specialization u} {t : ∀ i, Specialization (v i)}
  (h : s.Groups t) (a b : ℝ) (Y : R.Bundle) (x y : Y.Cut)
include h

lemma sum_rk_meet [Fintype ι] :
    Ranked.rk (s.sp a b Y x ⊓ s.sp a b Y y) =
      ∑ i, Ranked.rk ((t i).sp a b Y x ⊓ (t i).sp a b Y y) := by
  have e := h.1.rk_eq_sum (s.sp a b Y x)
  simp_rw [fun i => h.2 i a b Y x] at e
  have g := h.gap_sp a b Y x y
  simp_rw [gap, Finset.sum_sub_distrib, ← e] at g
  exact sub_right_inj.mp g

lemma sp_le (hl : ∀ i, (t i).sp a b Y x ≤ (t i).sp a b Y y) :
    s.sp a b Y x ≤ s.sp a b Y y := by
  have := h.1.finite
  let := Fintype.ofFinite ι
  rw [← gap_eq_zero, h.gap_sp]
  exact Finset.sum_eq_zero (fun _ _ => gap_eq_zero.mpr (hl _))

lemma sp_disjoint (hd : ∀ i, (t i).sp a b Y x ⊓ (t i).sp a b Y y = ⊥) :
    s.sp a b Y x ⊓ s.sp a b Y y = ⊥ := by
  have := h.1.finite
  let := Fintype.ofFinite ι
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [h.sum_rk_meet]
  simp_rw [hd]
  simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Groups

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

private lemma fuse {ι : Type} [Fintype ι] {w : ℝ} {p : ι → ℝ}
    (hw : 0 < w) (hp : ∀ i, 0 < p i) (he : ∑ i, p i = w)
    {Z : Type} {m : ℝ → Z → Z → ℝ} {n : ι → ℝ → Z → Z → ℝ}
    (hs : ∀ H f g, w * m H f g = ∑ i, p i * n i H f g) :
    Blend m n where
  upper _ _ _ _ hl :=
    (mul_le_mul_iff_right₀ hw).mp <| by
      rw [hs, ← he, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hp i).le)
  lower _ _ _ _ hl :=
    (mul_le_mul_iff_right₀ hw).mp <| by
      rw [hs, ← he, Finset.sum_mul]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hl i) (hp i).le)

open Arith First

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {n : ℕ} {F : GField} {m : o.Axes} {W : o.Width}
  {B : Base} [B.Regular] [B.R.Full] {Y : B.R.Bundle}
  {E : Reed F Y.Cut} {P : ScorePair (M.Slab F m W) Y.Cut}

variable [HaveCanSpec] [HaveGroupingKit]

lemma pal_group {K : GField} (h : F ≤ K) (v : FinPlace F) :
    ((B.pal F).spec v).Groups
      (fun w : {w : FinPlace K // w.restrict (GField.incl h) = v} =>
        (B.pal K).spec w.val) :=
  (B.groups_fin h v).canSpec

lemma blend_group {K : GField} (h : F ≤ K) (v : FinPlace F) (E : Reed F Y.Cut) :
    Blend (crossLen (B.pal F) Y E.slot v)
      (fun w : {w : FinPlace K // w.restrict (GField.incl h) = v} =>
        sector2 E (B.pal K) w.val) := by
  have hg := pal_group (B := B) h v
  have := hg.1.finite
  let := Fintype.ofFinite {w : FinPlace K // w.restrict (GField.incl h) = v}
  refine fuse ((B.pal F).place v).weight_pos (fun w => ((B.pal K).place w.val).weight_pos)
    hg.1.sum_weight (fun H f g => ?_)
  simp_rw [crossLen, sector2, Arith.Place.weight_mul_len]
  exact hg.sum_rk_meet 0 H Y (E.slot f) (E.slot g)

variable [Win.RoomAPI] [FirstTests] [PricingTheory] [HaveTiltTrick]

lemma Relay.active (h : Relay E P (B.pal (T.K n))) (hf : M.Full) (hi : F ≤ T.K n) :
    IsActive (B.pal F) Y (P.ratio * m.r F) W.w E.slot := by
  have : B.R.Ambient := ambient
  apply h.slots.isActive (standardGood _) h.weakCheap
  · intro v
    apply (blend_group hi v E).apex
    rintro ⟨w, rfl⟩
    exact (h.sector (standardGood _) hf hi w).1
  · intro v
    apply (blend_group hi v E).blocks
    rintro ⟨w, rfl⟩
    exact (h.sector (standardGood _) hf hi w).2

lemma Relay.height_eq (h : Relay E P (B.pal (T.K n))) (hf : M.Full) (hi : F ≤ T.K n)
    (x : Profile F.G) (hx : x.Step) (hm : x.mass < W.w) :
    M.h (M.slot F m W x) =
      ↑(m.r F * (W.w * x.moment + intercept F x) : ℝ) := by
  have : B.R.Ambient := ambient
  exact Machine.relay_height h ((h.active hf hi).preprice.priced (standardGood _)) hx hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
