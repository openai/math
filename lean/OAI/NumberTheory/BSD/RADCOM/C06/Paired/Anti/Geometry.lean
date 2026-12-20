module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Leg
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.API
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Horizontal

import OAI.NumberTheory.BSD.RADCOM.Pencil.Domain

/-! Width estimates for the crossing proof. -/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open HMat SF
open scoped Quaternion

variable {p : Finset Pos}

namespace Seat

variable {a b : ℚ} {q : ℍ} {x : Pos} (s : Seat p)

lemma axesY : yAxes s.pin.pair ∪ yAxes s.pin.rest = yAxes p := by
  rw [← yAxes_union, s.pin.union]

lemma axesZ : zAxes s.pin.pair ∪ zAxes s.pin.rest = zAxes p := by
  rw [← zAxes_union, s.pin.union]

lemma join (a b) : s.Y a + s.Z b = band s.pin.pair a b + (s.y + s.z) :=
  add_add_add_comm ..

lemma second : s.middle + (copies : ℚ) • s.pin.vy qi = s.last := by
  rw [middle, add_assoc, ← smul_add, add_comm (s.pin.vy (-qi)),
    s.pin.vy_opposite (by simp), smul_smul, mul_comm _ 2]
  simp only [first, last, Y, wide, add_smul]
  abel

lemma first_le : s.first ≤ s.middle :=
  le_add_of_nonneg_right (smul_nonneg (by positivity) (step_nonneg _ _ _))

lemma middle_le : s.middle ≤ s.last :=
  s.second ▸ le_add_of_nonneg_right (smul_nonneg (by positivity) (step_nonneg _ _ _))

lemma row_sq (q) : (s.row q).sq = s.pin.vz q := rfl

lemma row_apply (q i j) :
    s.row q i j = if j = s.pin.y.a then 1 else if j = s.pin.x.a then q else 0 := by
  rw [row, QMat.add_apply, QMat.scalar_mul_apply, QMat.unitRow_apply, QMat.unitRow_apply]
  split
  · subst j
    rw [ite_eq_right (Pos.a_injective.ne s.pin.ne.symm), mul_zero, add_zero]
  · split <;> simp

lemma row_cols (q) : (s.row q).Cols (zAxes s.pin.pair) := by
  intro i j h
  rw [row_apply] at h
  split_ifs at h with hy hx
  · exact hy.symm ▸ a_mem_zAxes.mpr s.pin.pair_sw.right
  · exact hx.symm ▸ a_mem_zAxes.mpr s.pin.pair_sw.left
  · contradiction

lemma vz_width (h : q ∈ s.pin.x.src.coeff) : (s.pin.vz q).Width (zAxes p) :=
  (Ray.width ⟨on_step (a_mem_zAxes.mpr s.pin.x_mem) (a_mem_zAxes.mpr s.pin.y_mem) q,
    (s.pin.ray_vz h).step⟩)

lemma short_lower (hq : star q * q = 1) : s.Z 40 ≤ s.short q := by
  apply le_sub_iff_add_le.mpr
  rw [Z, Z, add_right_comm]
  apply add_le_add_left
  apply le_trans (add_le_add le_rfl
    (smul_le_smul_of_nonneg_left (s.pin.vz_le hq) (by norm_num)))
  rw [smul_smul, ← add_smul]
  exact smul_le_smul_of_nonneg_right (by norm_num) (diagId_nonneg _)

lemma short_le (q) : s.short q ≤ s.Z 100 :=
  sub_le_self _ (smul_nonneg (by norm_num) (step_nonneg _ _ _))

namespace OK

variable {s} (h : s.OK)
include h

lemma vol_pos : 0 < s.vol := h.split.fit.volume_pos

lemma fit (ha : 2 ≤ a) (hb : 2 ≤ b) : Fit p (s.Y a + s.Z b) :=
  s.join a b ▸ s.pin.fit_add (band_fit_two _ ha hb) h.split.fit

lemma dpY (ha : 0 < a) : (s.Y a).DP (yAxes p) :=
  s.axesY ▸ ((DP.diagId _).rat_smul ha).add_union h.split.y

lemma diagY (hx : x ∈ s.pin.pair) (a) : (s.Y a).diagonal x.b = a := by
  rw [Y, diagonal_add, diagonal_rat_smul, diagonal_diagId,
    ite_eq_left (b_mem_yAxes.mpr hx), mul_one, h.split.y.on.diagonal_eq_zero
      (mt b_mem_yAxes.mp (Finset.disjoint_left.mp s.pin.disjoint hx)), add_zero]

lemma volY_eq (a) :
    volY p (s.Y a) = volY s.pin.rest s.y * (a : ℝ)^2 := by
  conv_lhs => rw [volY]; arg 1; rw [← s.pin.union]
  rw [Finset.prod_union s.pin.disjoint, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun x hx => ?_
    rw [Y, diagonal_add, diagonal_rat_smul, diagonal_diagId, ite_eq_right
      (mt b_mem_yAxes.mp (Finset.disjoint_left.mp s.pin.disjoint.symm hx)), mul_zero, zero_add]
  · rw [← s.pin.card_pair, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun x hx => h.diagY hx _

lemma dpZ (ha : 0 < a) : (s.Z a).DP (zAxes p) :=
  s.axesZ ▸ ((DP.diagId _).rat_smul ha).add_union h.split.z

lemma diagZ (hx : x ∈ s.pin.pair) (a) : (s.Z a).diagonal x.a = a := by
  rw [Z, diagonal_add, diagonal_rat_smul, diagonal_diagId,
    ite_eq_left (a_mem_zAxes.mpr hx), mul_one, h.split.z.on.diagonal_eq_zero
      (mt a_mem_zAxes.mp (Finset.disjoint_left.mp s.pin.disjoint hx)), add_zero]

lemma volZ_eq (a) :
    volZ p (s.Z a) = volZ s.pin.rest s.z * (a : ℝ)^2 := by
  conv_lhs => rw [volZ]; arg 1; rw [← s.pin.union]
  rw [Finset.prod_union s.pin.disjoint, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun x hx => ?_
    rw [Z, diagonal_add, diagonal_rat_smul, diagonal_diagId, ite_eq_right
      (mt a_mem_zAxes.mp (Finset.disjoint_left.mp s.pin.disjoint.symm hx)), mul_zero, zero_add]
  · rw [← s.pin.card_pair, ← Finset.prod_const]
    exact Finset.prod_congr rfl fun x hx => h.diagZ hx _

lemma coeff_i : qi ∈ s.pin.x.src.coeff := by
  rw [h.color s.pin.x_mem]
  exact qi_mem_qRatI

lemma first_dp : s.first.DP (yAxes p) := h.dpY (by norm_num)

lemma last_dp : s.last.DP (yAxes p) := h.dpY (by unfold wide; positivity)

lemma middle_width : s.middle.Width (yAxes p) :=
  h.first_dp.width.add ((Ray.width ⟨on_step (b_mem_yAxes.mpr s.pin.x_mem)
    (b_mem_yAxes.mpr s.pin.y_mem) (-qi), (s.pin.ray_vy (neg_mem h.coeff_i)).step⟩).rat_smul _)

lemma baseZ_dp : (s.Z 40).DP (zAxes p) := h.dpZ (by norm_num)
lemma target_dp : (s.Z 100).DP (zAxes p) := h.dpZ (by norm_num)

lemma short_width (hc : q ∈ s.pin.x.src.coeff) : (s.short q).Width (zAxes p) :=
  h.target_dp.width.sub ((s.vz_width hc).rat_smul _)

lemma color_mem {i} (hi : i ∈ zAxes p) : OAI.NumberTheory.BSD.RADCOM.color i = .M := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  rw [Pos.color_a, h.color hx]

lemma ray (hq : q ∈ qIntI) : (s.row q).HorizontalRay .M (zAxes s.pin.pair) where
  integral := {
    color := fun _ _ n => (h.color_mem (zAxes_mono s.pin.pair_subset (s.row_cols _ n))).symm
    mem := by
      intro i j
      simp only [row_apply, Color.intCoeff, ite_true]
      split_ifs <;> simp [hq]
  }
  cols := s.row_cols q
  ne e := by
    have p' := s.row_apply q () s.pin.y.a
    rw [ite_eq_left rfl, e, QMat.zero_apply] at p'
    exact zero_ne_one p'

end OK
end Seat

namespace Leg

variable {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P] {v : VMark T .M W P} {m : Matchup T W Site}
  {L : Leg v p m} {K : ℝ} {u c : HMat ℕ}

variable (L) in
@[expose] def floor := L.k.c • L.seat.Z 40

structure Zside (L : Leg v p m) (c : HMat ℕ) : Prop where
  width : c.Width (zAxes p)
  le : L.floor ≤ c

variable (L) in
@[expose] def step := (3 * L.k.c) • (L.seat.row L.q).sq

lemma short_eq (L : Leg v p m) : L.short = L.target - L.step := by
  rw [short, target, step, Seat.row_sq, Seat.short, smul_sub, smul_smul, mul_comm _ 3]

lemma rise (L : Leg v p m) : L.short + L.step = L.target := by
  rw [L.short_eq, sub_add_cancel]

namespace Ready

variable (H : L.Ready K) {x : Pos}
include H

lemma yRank_pos : 0 < L.yRank :=
  mul_pos (mul_pos H.k.mass_pos (pow_pos H.k.s_pos' _)) (volY_pos H.seat.split.y)

lemma zRank_pos : 0 < L.zRank :=
  mul_pos (mul_pos (pow_pos H.k.c_pos' _) (volZ_pos H.seat.split.z)) (by norm_num)

lemma rank_mul : L.yRank * L.zRank = L.k.unit p * L.seat.vol * 100^2 := by
  rw [yRank, zRank, Chamber.unit, Seat.vol, H.seat.split.volume_eq]
  ring

lemma base_dp : L.base.DP (yAxes p) :=
  (H.seat.first_dp.rat_smul (by norm_num)).rat_smul H.k.s_pos

lemma pd (hu : u ∈ L.lane) : u.PD (yAxes p) := by
  rw [← sub_add_cancel u L.base]
  exact PD.add hu H.base_dp.toPD

lemma domain : Pen.Domain (yAxes p) L.lane where
  width hu := (H.pd hu).width
  upper hu w e := PD.of_le hu (w.sub H.base_dp.width) (by gcongr)
  lower {u} hu := by
    obtain ⟨q,p,e⟩ := PD.lower hu
    rw [sub_right_comm] at e
    exact ⟨q,p,e⟩

lemma first_mem : L.k.s • L.seat.first ∈ L.lane := by
  have e : L.k.s • L.seat.first - L.base = L.base := by
    rw [base, sub_eq_iff_eq_add, ← smul_add, ← add_smul]
    norm_num
  change (_ - L.base).PD _
  rw [e]
  exact H.base_dp.toPD

lemma mid_mem : m.mid ∈ L.lane := by
  rw [H.mid]
  exact H.domain.upper H.first_mem (H.seat.middle_width.rat_smul _)
    (smul_le_smul_of_nonneg_left L.seat.first_le H.k.s_pos.le)

lemma gain : m.mid ≤ m.finish := by
  rw [H.mid, H.finish]
  exact smul_le_smul_of_nonneg_left L.seat.middle_le H.k.s_pos.le

lemma finish_dp : m.finish.DP (yAxes p) :=
  H.finish ▸ H.seat.last_dp.rat_smul H.k.s_pos

lemma finish_mem : m.finish ∈ L.lane := H.domain.upper H.mid_mem H.finish_dp.width H.gain

lemma finish_diag (hx : x ∈ L.seat.pin.pair) :
    m.finish.diagonal x.b = L.k.s * (wide : ℝ) := by
  rw [H.finish, diagonal_rat_smul, Seat.last, H.seat.diagY hx]

lemma cofinal : Pen.Cofinal (yAxes p) (L.lane ∩ {u | u.DP (yAxes p)}) :=
  H.domain.inter_cofinal ⟨_, H.mid_mem⟩
    (Pen.cofinal_of_eventually_diag ((Filter.eventually_gt_atTop 0).mono
      (fun _ h => (DP.diagId _).rat_smul h)))

lemma unit : star L.q * L.q = 1 := by
  rcases H.gauss.sign with h|h <;> simp [h]

lemma coeff : L.q ∈ L.seat.pin.x.src.coeff := by
  rcases H.gauss.sign with h|h <;> simp [h,H.seat.coeff_i]

lemma rate_pos : 0 < 3 * L.k.c := mul_pos (by norm_num) H.k.c_pos

lemma floor_dp : L.floor.DP (zAxes p) := H.seat.baseZ_dp.rat_smul H.k.c_pos

lemma zshort : L.Zside L.short :=
  ⟨(H.seat.short_width H.coeff).rat_smul _,
   smul_le_smul_of_nonneg_left (L.seat.short_lower H.unit) H.k.c_pos.le⟩

lemma target_dp : L.target.DP (zAxes p) := H.seat.target_dp.rat_smul H.k.c_pos

lemma ztarget : L.Zside L.target :=
  ⟨H.target_dp.width, H.zshort.le.trans
    (smul_le_smul_of_nonneg_left (L.seat.short_le _) H.k.c_pos.le)⟩

lemma zpd (hc : L.Zside c) : c.PD (zAxes p) :=
  H.floor_dp.toPD.of_le hc.width hc.le

lemma target_diag (hx : x ∈ L.seat.pin.pair) :
    L.target.diagonal x.a = L.k.c * 100 := by
  rw [target, diagonal_rat_smul, H.seat.diagZ hx]; norm_num

lemma ray : (L.seat.row L.q).HorizontalRay .M (zAxes L.seat.pin.pair) :=
  H.seat.ray (by rcases H.gauss.sign with h|h <;> simp [h])

lemma ray' : (L.seat.row L.q).HorizontalRay .M (zAxes p) :=
  H.ray.mono (zAxes_mono L.seat.pin.pair_subset)

lemma step : L.step.Step :=
  (L.seat.pin.ray_vz H.coeff).step.rat_smul H.rate_pos.le

lemma buffer : Switch.Buffer (zAxes p) (zAxes L.seat.pin.pair)
    L.target (L.seat.row L.q) (3 * L.k.c) := by
  let pad := (20 * L.k.c) • diagId (zAxes L.seat.pin.pair)
  have w : L.step.Width _ := H.ray'.width.rat_smul _
  have le : L.step ≤ pad := by
    apply le_trans (smul_le_smul_of_nonneg_left (L.seat.pin.vz_le H.unit) H.rate_pos.le)
    rw [smul_smul]
    exact smul_le_smul_of_nonneg_right (by linarith only [H.k.c_pos]) (diagId_nonneg _)
  have eq : L.floor + pad + pad + pad = L.target := by
    unfold floor target Seat.Z pad
    module
  have lower {e : HMat ℕ} (wid : e.Width (zAxes p)) (h : e ≤ pad) :
      (L.target - e - L.step - L.step).PD (zAxes p) :=
    H.floor_dp.toPD.of_le (((H.target_dp.width.sub wid).sub w).sub w)
      (by simp only [le_sub_iff_add_le, ← eq]; gcongr)
  refine ⟨H.target_dp, ?_, lower w le, ?_⟩
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    rw [H.target_diag hx]
    push_cast
    linarith only [H.k.c_pos']
  · intro i hi
    have sub := Finset.singleton_subset_iff.mpr hi
    refine lower (((Width.diagId _).mono
      (sub.trans (zAxes_mono L.seat.pin.pair_subset))).rat_smul _) ?_
    exact (smul_le_smul_of_nonneg_left (diagId_mono sub) H.rate_pos.le).trans
      (smul_le_smul_of_nonneg_right (by linarith only [H.k.c_pos]) (diagId_nonneg _))

lemma legal : L.event.Legal L.k.B (pairing (Λ := Site) p) (L.base + L.floor) := by
  intro atom ha
  obtain ⟨i,hi,rfl⟩ := (L.k.event_mem_vars _).mp ha
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  intro j hj t ht
  obtain rfl := Finset.mem_singleton.mp hj
  rw [pairing_j, mate_b, diagonal_add, diagonal_add,
    H.base_dp.on.diagonal_eq_zero a_notMem_yAxes, H.floor_dp.on.diagonal_eq_zero b_notMem_zAxes,
    zero_add, add_zero, base, floor, diagonal_rat_smul, diagonal_rat_smul, diagonal_rat_smul,
    Seat.first, H.seat.diagY hx, H.seat.diagZ hx]
  exact H.k.legal (by constructor <;> norm_num) ht

lemma slot_mem [T.CoreBridge] (hu : u ∈ L.lane) (hc : L.Zside c) : u + c ∈ L.slot.dom := by
  change u + c ∈ L.event.tail (v.y ∪ zAxes p) _ _
  rw [H.ses.y_eq]
  exact ⟨((H.pd hu).add_union (H.zpd hc)).width, _,
    ⟨H.base_dp.add_union H.floor_dp,H.legal⟩, add_le_add (sub_nonneg.mp (PD.nonneg hu)) hc.le⟩

end Ready
end Leg
end OAI.NumberTheory.BSD.RADCOM.Paired
