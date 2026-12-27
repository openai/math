module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Realm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Grade
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.IsExpense.Subadd
import Mathlib.Tactic.Linarith


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
open CAT
open P2.Count (Scale)
open _root_.CategoryTheory CategoryTheory MonoidalCategory

namespace IsAR
variable {X : Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [Tight X] [IsCone X]
variable {V : Type*} {Y : V → Type*}
    [∀ v, Lattice (Y v)] [∀ v, Shifted (Y v)] [∀ v, MetricSpace (Y v)]
    [∀ v, Zero (Y v)] [∀ v, CAT0 (Y v)] [∀ v, CompleteSpace (Y v)]
variable {wt : V → ℝ} {R : ∀ v, Solar X (Y v)} {h : X → WithTop ℝ}

variable [CompleteSpace X] [∀ v, Loose (Y v)] [∀ v, Based (Y v)]

theorem meeting_cost (H : IsAR wt R h) (v : V) {x y : X}
    {t : ℝ} (ht : 0 < t) (he : R v (scale t x) = R v (scale t y)) :
    (↑(wt v * (t * dist x y ^ 2 / 4) : ℝ) : WithTop ℝ) ≤ h x + h y := by
  let z : ∀ i, Y i := fun i => R i (scale t x)
  let L (a : X) := wt v * (R v).J a (z v)
  suffices t * dist x y ^ 2 / 4 ≤
      (R v).J x (z v) + (R v).J y (z v) - (R v).J (plus x y) (z v) by
    have k := mul_le_mul_of_nonneg_left this (H.wt_pos v).le
    rw [mul_sub, mul_add] at k
    refine (WithTop.coe_le_coe.mpr k).trans ?_
    change (↑(L x + L y - L (plus x y) : ℝ) : WithTop ℝ) ≤ h x + h y
    have hm := (H.isExpense_aug {v} z).subadd x y
    simp only [aug, Jsum, Finset.sum_singleton] at hm
    have hm' : (↑(-L (plus x y) : ℝ) : WithTop ℝ) ≤ h x + ↑(-L x : ℝ) + (h y + ↑(-L y : ℝ)) :=
      (le_add_of_nonneg_left (H.nonneg _)).trans hm
    rw [add_add_add_comm, ← WithTop.coe_add] at hm'
    have hm'' := add_le_add_left hm' (↑(L x + L y : ℝ) : WithTop ℝ)
    rw [← WithTop.coe_add] at hm''

    rw [← neg_add, add_assoc (h x+h y), ← WithTop.coe_add, neg_add_cancel,
      WithTop.coe_zero, add_zero] at hm''
    rwa [sub_eq_neg_add]
  have same : dist 0 x = dist 0 y := by
    apply mul_left_cancel₀ ht.ne'
    rw [← dist_zero_scale ht.le, ← dist_zero_scale ht.le,
      ← (R v).norm, he, Solar.norm]
  have hx : t * dist 0 x ^ 2 ≤ (R v).J x (z v) := by
    simpa [z, pair_scale_right ht.le] using (R v).pair_le_map x (scale t x)
  have hy : t * dist 0 y ^ 2 ≤ (R v).J y (z v) := by
    simpa [z, he, pair_scale_right ht.le] using (R v).pair_le_map y (scale t y)
  have hz := (abs_le.mp ((R v).abs_J (plus x y) (z v))).2
  have dz : dist 0 (z v) = t * dist 0 y := by rw [show z v = _ from he, Solar.norm, dist_zero_scale ht.le]
  rw [dz] at hz
  have hgap : dist x y ^ 2 / 4 ≤ 2 * dist 0 y ^ 2 - dist 0 (plus x y) * dist 0 y := by
    have k := dist_zero_plus_sq x y
    rw [pair, same] at k
    linarith only [k, sq_nonneg (2 * dist 0 y - dist 0 (plus x y))]
  rw [same] at hx
  linarith only [hx, hy, hz, mul_le_mul_of_nonneg_left hgap ht.le]

theorem inj_of_scale (H : IsAR wt R h) (v : V) {x y : X}
    (hx : h x ≠ ⊤) (hy : h y ≠ ⊤)
    (e : ∀ t : ℝ, 0 < t → R v (scale t x) = R v (scale t y)) : x = y := by
  obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp (WithTop.add_ne_top.mpr ⟨hx,hy⟩)
  by_contra hne
  let a := wt v * (dist x y)^2 / 4
  have ha : 0 < a := div_pos (mul_pos (H.wt_pos v) (sq_pos_of_pos (dist_pos.mpr hne))) (by norm_num)
  obtain ⟨t, ht⟩ := exists_gt (max 0 (b / a))
  obtain ⟨ht,htb⟩ := max_lt_iff.mp ht
  have hm := H.meeting_cost v ht (e t ht)
  rw [← hb, WithTop.coe_le_coe] at hm
  have hlt : b < t * (wt v * (dist x y)^2 / 4) := (div_lt_iff₀ ha).mp htb
  linarith only [hm, hlt]

end IsAR

variable {P : Places} {G : Rig} {σ : Scale}

/-- Equality of finite-height points can be detected on their specialization
rays at one place. -/
theorem HSystem.inj_of_R_scale (T : HSystem P G) (v : P) {A : G} {x y : T.gen.pt A}
    (hx : T.h x ≠ ⊤) (hy : T.h y ≠ ⊤)
    (e : ∀ t : ℝ, 0 < t → T.R v (scale t x) = T.R v (scale t y)) : x = y :=
  (T.isAR A).inj_of_scale v hx hy e

theorem Assigned.emits_of_R_scale (T : Assigned P G σ) (v : P)
    {A C : Label σ} {x : T.st none A} {y : T.st none C} {f : Label.Map A C}
    (hx : T.h x ≠ ⊤) (hy : T.h y ≠ ⊤)
    (e : ∀ t : ℝ, 0 < t → T.emits (T.R v (scale t x)) f (T.R v (scale t y))) :
    T.emits x f y := by
  have k : T.h (T.ten x y) ≠ ⊤ := by
    rw [Assignment.h_label_ten]
    exact WithTop.add_ne_top.mpr ⟨hx,hy⟩
  refine T.inj_of_R_scale v (by rw [Assignment.h_label_act]; exact k) k ?_
  intro t ht
  rw [← Assignment.act_scale, ← Assignment.ten_scale,
    Assignment.R_label_act, Assignment.R_label_ten]
  exact e _ ht

namespace Realm

variable {B : Anchored P G σ} {Q : Bouquet B}
variable {L : Type*} [Category* L] [Preadditive L]
  {F : L ⥤ Lab σ} (r : Realm Q F)

/-- Recognize a generic predicate from its reductions. -/
theorem exists_flag_of_stamp {X : L} {x} (hx : x ∈ Q.set none (F.obj X).label)
    (hf : B.h x ≠ ⊤)
    (norm : dist 0 x ^ 2 = B.coord none x)
    (v : P)
    (h : ∀ (t) (ht : 0 < t), ∃ y : (r.atlas.loc v t).Cut X,
      r.stamp v ht.le y = B.R v (scale t x)) :
    ∃ y : r.atlas.gen.Cut X, r.flag y = x := by
  refine r.exists_flag hx ?_ ?_ ?_ norm
  · apply B.emits_of_R_scale v hf hf
    intro t ht
    obtain ⟨y, hy⟩ := h t ht
    rw [← hy]
    exact (r.send_stamp v ht.le y y).mpr le_rfl
  · apply B.emits_of_R_scale v hf (by simp)
    intro t ht
    obtain ⟨y, hy⟩ := h t ht
    rw [← hy, scale_zero_right, B.R_zero]
    exact r.stamp_low ..
  · apply B.emits_of_R_scale v (by rw [B.h_c trivial]; simp) hf
    intro t ht
    obtain ⟨y, hy⟩ := h t ht
    rw [← hy, B.scale_c ht.le, mul_one, B.R_c]
    exact r.stamp_high ..

end Realm
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2
