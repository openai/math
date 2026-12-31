module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Prize
public import OAI.NumberTheory.Langlands.ArrayJ
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.GlowGap
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutAxis

/-! # Laws of the pairing -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Arith Place Mat

namespace Cut

theorem exists_place_pos {S : Space} (X : Cut S) :
    ∃ (d : Mat) (_ : Nonempty (Idx d)) (e : Frame d) (p : S.pred d), X = Cut.place e p := by
  classical
  let K := insert 0 X.keys
  have h : X.In (Frame.keys K).range := by
    rw [Frame.range_keys, in_iff]
    exact Finset.coe_subset.mpr (Finset.subset_insert ..)
  exact ⟨Mat.keys K, ⟨(⟨0, Finset.mem_insert_self ..⟩ : ↥K)⟩, _, _, (place_shadow h).symm⟩

end Cut

namespace Mega

variable [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
    {R : Arith} {W : Wires R} (M : Mega W) [M.Quality]
    {v : M.S.Place} (s : Specialization v) [s.Good]
    (z w : v.system (M.hub.row M.quality.pos))
    {d : Mat} [Nonempty (Idx d)]

omit [LMS.CompletionTheory] [LMS.JTheory] in
theorem dim_hub : (M.hub.row M.quality.pos).dim = 1 := M.quality.rank

omit [LMS.JTheory] in
private theorem arrayJ_pt (x : v.Lat (M.hub.row M.quality.pos).bdl) (e : Frame d)
    (p : M.space.pred d) :
    s.arrayJ (M.hub.row M.quality.pos) x.pt (M.rep p) = M.J s x (Cut.place e p) := by
  obtain ⟨a,b,h⟩ := x.exists_between
  rw [Specialization.arrayJ, v.expand_pt,
    s.returnJ_pt ((M.hub.row M.quality.pos).array d) (h.expand d)]
  exact (M.J_place s e p h).symm

theorem prize_place (e : Frame d) (p : M.space.pred d) :
    M.prize s z (Cut.place e p) =
      s.arrayJ (M.hub.row M.quality.pos) z (M.rep p) :=
  congrFun ((dense_pt v _).extend_unique (fun x => M.arrayJ_pt s x e p)
    (s.continuous_arrayJ ..)) z

theorem prize_pt (x : v.Lat M.hub) (X : Cut M.space) :
    M.prize s (Lat.pt x) X = M.J s x X := by
  obtain ⟨d,h,e,p,rfl⟩ := X.exists_place_pos
  rw [prize_place, arrayJ_pt M s x e]

theorem prize_single (k : Key) (p : M.space.pred Mat.one) :
    M.prize s z (Cut.place (.single k) p) =
      s.returnJ (M.hub.row M.quality.pos) z (M.repCut p) :=
  (M.prize_place ..).trans (s.arrayJ_one ..)

theorem continuous_prize (X : Cut M.space) :
    Continuous (fun z => M.prize s z X) := by
  obtain ⟨d,h,e,p,rfl⟩ := X.exists_place_pos
  simp_rw [prize_place]
  exact s.continuous_arrayJ ..

theorem continuous_margin (X : Cut M.space) :
    Continuous (fun z => M.margin s z X) :=
  (M.continuous_prize s X).sub (BTMetric.continuous_rk.mul continuous_const)

theorem margin_pt (x : v.Lat M.hub) (X : Cut M.space) :
    M.margin s (Lat.pt x) X = M.J s x X - Ranked.rk x * X.rk := by
  rw [margin, prize_pt, Lat.rank_pt, dim_hub, div_one]

theorem prize_axis (K : Finset Key) :
    M.prize s z (Cut.axis K) = Ranked.rk z * (Cut.axis K : Cut M.space).rk := by
  induction z using (v.denseRange_pt _).induction_on with
  | hp =>
    exact isClosed_eq (M.continuous_prize ..) (BTMetric.continuous_rk.mul continuous_const)
  | ih x => rw [prize_pt, J_axis, Lat.rank_pt, dim_hub, div_one]

@[simp] theorem margin_axis (K : Finset Key) : M.margin s z (Cut.axis K) = 0 := by
  rw [margin, prize_axis, sub_self]

@[simp] theorem prize_bot : M.prize s z ⊥ = 0 := by
  induction z using (v.denseRange_pt _).induction_on with
  | hp => exact isClosed_eq (M.continuous_prize ..) continuous_const
  | ih x => rw [prize_pt, J_bot]

@[simp] theorem prize_zero (X : Cut M.space) : M.prize s 0 X = 0 := by
  rw [← Lat.pt_zero, prize_pt]
  simpa only [Lat.scalarLat_eq, shift_zero, zero_mul] using M.J_scalar (a := 0) s X

@[simp] theorem margin_zero (X : Cut M.space) : M.margin s 0 X = 0 := by
  simp [margin]

@[simp] theorem margin_bot : M.margin s z ⊥ = 0 := by
  simp [margin]

theorem prize_prod (X Y : Cut M.space) :
    M.prize s z (X.prod Y) = M.prize s z X + M.prize s z Y := by
  induction z using (v.denseRange_pt _).induction_on with
  | hp =>
    exact isClosed_eq (M.continuous_prize ..)
      ((M.continuous_prize ..).add (M.continuous_prize ..))
  | ih x => rw [prize_pt, prize_pt, prize_pt, J_prod]

theorem margin_prod (X Y : Cut M.space) :
    M.margin s z (X.prod Y) = M.margin s z X + M.margin s z Y := by
  rw [margin, margin, margin, prize_prod, Cut.rk_prod]; ring

theorem prize_shift (t : ℝ) (X : Cut M.space) :
    M.prize s (BT.shift z t) X = M.prize s z X + t * X.rk := by
  obtain ⟨d,h,e,p,rfl⟩ := X.exists_place_pos
  rw [prize_place, prize_place, Specialization.arrayJ, v.expand_shift, s.returnJ_shift,
    Cut.rk_place]
  rw [← M.rank_rep_array p]
  rfl

@[simp] theorem margin_shift (t : ℝ) (X : Cut M.space) :
    M.margin s (BT.shift z t) X = M.margin s z X := by
  rw [margin, margin, prize_shift, rk_shift, v.system.mass]
  ring

theorem margin_eq (X : Cut M.space) :
    M.margin s z X = M.prize s (BT.shift z (-Ranked.rk z)) X := by
  rw [margin, prize_shift, neg_mul]
  rfl

theorem abs_prize_sub {X : Cut M.space} {K : Finset Key} (h : X ≤ Cut.axis K) :
    |M.prize s z X - M.prize s w X| ≤ √(K.card * X.rk) * dist z w := by
  rcases K.eq_empty_or_nonempty with rfl | hk
  · rw [Cut.axis_empty, le_bot_iff] at h
    simp [h]
  have : Nonempty (Idx (Mat.keys K)) := (show Nonempty ↥K from hk.coe_sort)
  have hp : X.In (Frame.keys K).range := by simpa using Cut.le_axis.mp h
  let p := X.shadow (Frame.keys K)
  rw [← Cut.place_shadow hp, prize_place, prize_place, Cut.rk_place]
  suffices ∀ z w, s.arrayJ (M.hub.row M.quality.pos) z (M.rep p) -
      s.arrayJ (M.hub.row M.quality.pos) w (M.rep p) ≤
        √(K.card * M.space.len p) * dist z w from
    abs_sub_le_iff.mpr ⟨this z w, by rw [dist_comm]; exact this w z⟩
  intro z w
  refine (s.returnJ_sub_le _ _ _ _).trans ?_
  have hk : Fintype.card (Idx (Mat.keys K)) = K.card := Fintype.card_coe K
  rw [Row.dim_array, dim_hub, hk, mul_one, ← M.rank_rep_array p, v.dist_expand]
  exact le_rfl

theorem abs_margin_sub {X : Cut M.space} {K : Finset Key} (h : X ≤ Cut.axis K) :
    |M.margin s z X - M.margin s w X| ≤ √(K.card * X.rk) * dist z w := by
  rw [margin_eq, margin_eq M s w]
  refine (M.abs_prize_sub s _ _ h).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  apply le_of_sq_le_sq _ dist_nonneg
  rw [BTMetric.dist_shift_left_sq, BTMetric.dist_shift_right_sq, rk_shift, v.system.mass]
  linarith only [sq_nonneg (Ranked.rk z - Ranked.rk w)]

theorem prize_act_place (u : IsoA M.hub.inB M.hub.inB) (e f : Frame d)
    {p q : M.space.pred d}
    (h : (Port.ofIso u).arrayPP (M.rep p) = M.rep q) :
    M.prize s (v.system.act ⟨u,rfl⟩ z) (Cut.place f q) = M.prize s z (Cut.place e p) := by
  rw [prize_place, ← h, prize_place, ← Port.sys_ofIso]
  exact (s.arrayJ_port (M.hub.row M.quality.pos) (M.hub.row M.quality.pos)
    (Port.ofIso u) z (M.rep p)).trans
    (by rw [dim_hub, div_one, one_mul])

theorem prize_smul {g : Sym} {u} (h : M.Lifts g u) (X : Cut M.space) :
    M.prize s (v.system.act ⟨u,rfl⟩ z) (g • X) = M.prize s z X := by
  obtain ⟨d,hd,e,p,rfl⟩ := X.exists_place_pos
  rw [Cut.smul_place]
  exact M.prize_act_place s z u _ _ (h.app p)

theorem margin_smul {g : Sym} {u} (h : M.Lifts g u) (X : Cut M.space) :
    M.margin s (v.system.act ⟨u,rfl⟩ z) (g • X) = M.margin s z X := by
  rw [margin, prize_smul M s z h, Cut.rk_smul, LMS.rk_act]; rfl

end Mega
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
