module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Static
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Transporting a finite difference home

The back transport here is a consequence solely of the rank-one
comparison property `Transport`. With the fraction property we
also have corank control; combined these give all the uniform
one-sided variation estimates needed in the argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard.Shift

open Energy Filter
open scoped Topology

variable {B : Blocks} {v : Dims B} {O : Orchard v}
variable {S : O.Shift} {X Y Z : Form v}

lemma down (hy : Y ∈ S.dom) (hx : 0 ≤ X) (hle : X ≤ Y) : X ∈ S.dom :=
  ⟨hx, (Form.dot_le_dot hle zero_le_one).trans hy.2⟩

lemma dom_compact (S : O.Shift) : IsCompact S.dom := by
  apply (isCompact_closedBall (0 : Form v) S.radius).of_isClosed_subset
  · exact isClosed_Ici.inter (isClosed_le
      (Form.continuous_dot continuous_id continuous_const) continuous_const)
  · intro Z h
    simpa [Metric.mem_closedBall] using (Form.norm_le_dot_one h.1).trans h.2

/-- Pace bound. -/
def pace (S : O.Shift) : ℝ :=
  1 + max 0 (sSup ((fun Z => ∑ a, ‖S.g Z a‖) '' S.dom))

lemma pace_pos (S : O.Shift) : 0 < S.pace :=
  add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)

/-- Upper bound on the relative gain along a positive step. -/
def fee (S : O.Shift) (X : Form v) : ℝ := S.pace * X.dot 1

lemma fee_mono (S : O.Shift) : Monotone S.fee := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Form.dot_le_dot h zero_le_one) S.pace_pos.le

lemma fee_nonneg (S : O.Shift) (hx : 0 ≤ X) : 0 ≤ S.fee X :=
  mul_nonneg S.pace_pos.le (Form.dot_nonneg hx zero_le_one)

lemma fee_pos (S : O.Shift) (hx : 0 ≤ X) (hne : X ≠ 0) : 0 < S.fee X :=
  mul_pos S.pace_pos ((norm_pos_iff.mpr hne).trans_le (Form.norm_le_dot_one hx))

lemma fee_add (S : O.Shift) (X Y : Form v) : S.fee (X + Y) = S.fee X + S.fee Y := by
  simp [fee, mul_add]

lemma fee_smul (S : O.Shift) (s : ℝ) (X : Form v) : S.fee (s • X) = s * S.fee X := by
  simp [fee, mul_left_comm]

/-- The multiplicative factor on transport. -/
def toll (S : O.Shift) (X : Form v) : ℝ := Real.exp (- S.fee X)

lemma toll_pos (S : O.Shift) (X) : 0 < S.toll X := Real.exp_pos _

lemma toll_le (S : O.Shift) (hx : 0 ≤ X) : S.toll X ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (S.fee_nonneg hx))

lemma sub_le_toll (S : O.Shift) (X) : 1 - S.fee X ≤ S.toll X :=
  (by rw [sub_eq_add_neg, add_comm]; exact Real.add_one_le_exp _)

namespace Fits

variable (h : S.Fits)
include h

lemma slope_bound (hx : X ∈ S.dom) (a : O.Lane) : ‖S.g X a‖ ≤ S.pace := by
  have ct : ContinuousOn (fun Z => ∑ a, ‖S.g Z a‖) S.dom :=
    continuousOn_finsetSum _ fun a _ => (h.cont_g a).norm
  calc
    _ ≤ ∑ b, ‖S.g X b‖ :=
      Finset.single_le_sum (f := fun b => ‖S.g X b‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ a)
    _ ≤ _ := (le_csSup (S.dom_compact.image_of_continuousOn ct).bddAbove
      ⟨X, hx, rfl⟩).trans ((le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one))

lemma abs_dot_le (hx : X ∈ S.dom) (hy : 0 ≤ Y) (a : O.Lane) :
    |Y.dot (S.g X a)| ≤ S.fee Y :=
  (Form.abs_dot_le_of_nonneg hy _).trans (mul_le_mul_of_nonneg_right
    (h.slope_bound hx a) (Form.dot_nonneg hy zero_le_one))

lemma back (hz : 0 ≤ Z) {i U} (hu : O.Fresh i U) :
    ∃ j V, i ≤ j ∧ O.Fresh j V ∧ V ≤ U ∧
      ∀ {X}, X ∈ S.dom → X + Z ∈ S.dom →
        S.r X j V = S.toll Z * S.r (X + Z) i U := by
  induction Z, hz using Form.psd_induction generalizing i U with
  | probe p =>
    rcases eq_or_ne p.sq 0 with he | he
    · rw [he]
      exact ⟨i, U, le_rfl, hu, le_rfl, fun _ _ => by simp [toll, fee]⟩
    let L := S.toll p.sq
    have hL : 0 < L := S.toll_pos p.sq
    have hlt : L < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (S.fee_pos p.sq_nonneg he))
    let u := Real.sqrt L • p.vec
    obtain ⟨j, V, hij, hv, ht⟩ := h.transport p.idx u L hL hlt hu
    refine ⟨j, U ⊓ V, hij, h.fresh_inf (h.fresh_mono hij hu) hv, inf_le_left, ?_⟩
    intro X hx hy
    let c : Shot v p.idx := ⟨X, u, L⟩
    have hs : c.src = X + p.sq := by
      have e : Form.sq v p.idx u = L • p.sq := by
        simp [u, Probe.sq, Form.sq, -Form.xy_self, smul_smul, Real.mul_self_sqrt hL.le]
      simp [Shot.src, c, e, inv_smul_smul₀ hL.ne']
    have valid : S.Valid c := by
      refine ⟨hL, hlt, hx, hs.symm ▸ hy, ?_⟩
      intro a
      rw [hs, h.update p hx hy]
      change Real.exp _ * _ ≤ S.w X a
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_comm _ (S.w X a)]
      apply mul_le_mul_of_nonneg_left _ ((h.ranks hx).w_pos a).le
      rw [add_comm]
      exact (add_le_add_left (le_of_abs_le (h.abs_dot_le hx p.sq_nonneg a)) 1).trans
        (Real.add_one_le_exp _)
    rw [← hs]
    exact (ht c valid rfl rfl).2.trans (ht c valid rfl rfl).1
  | add Y Z hY hZ iy iz =>
    obtain ⟨j, V, hij, hv, hvu, ev⟩ := iz hu
    obtain ⟨k, W, hjk, hw, hwv, ew⟩ := iy hv
    refine ⟨k, W, hij.trans hjk, hw, hwv.trans hvu, ?_⟩
    intro X hx hxyz
    rw [← add_assoc] at hxyz ⊢
    have hxy := down hxyz (add_nonneg hx.1 hY) (le_add_of_nonneg_right hZ)
    rw [ew hx hxy, ev hxy hxyz, ← mul_assoc]
    simp only [toll, S.fee_add, neg_add, Real.exp_add]

lemma gain (hx : X ∈ S.dom) (hy : Y ∈ S.dom) (hxy : X ≤ Y)
    {i U} (hu : O.Fresh i U) :
    S.r Y i U - S.r X i U ≤ S.fee (Y-X) * S.r Y i U := by
  obtain ⟨j, V, hij, _, hle, e⟩ := h.back (sub_nonneg.mpr hxy) hu
  suffices (1-S.fee (Y-X)) * S.r Y i U ≤ S.r X i U by linarith only [this]
  specialize e hx (by simpa)
  rw [add_sub_cancel] at e
  exact (mul_le_mul_of_nonneg_right (S.sub_le_toll _) ((h.ranks hy).r_nonneg ..)).trans
    (e.symm.trans_le (((h.ranks hx).r_mono j hle).trans_eq ((h.ranks hx).r_stable hij hu)))

lemma weight (hx : X ∈ S.dom) (hz : 0 ≤ Z) (hy : X + Z ∈ S.dom) (a : O.Lane) :
    (1-S.fee Z) * S.w X a ≤ S.w (X+Z) a := by
  induction Z, hz using Form.psd_induction generalizing X with
  | probe p =>
    rw [h.update _ hx hy, mul_comm (S.w X a)]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [(abs_le.mp (h.abs_dot_le hx p.sq_nonneg a)).1]) ((h.ranks hx).w_pos a).le
  | add Y Z hY hZ iy iz =>
    rw [← add_assoc] at hy ⊢
    have hxy := down hy (add_nonneg hx.1 hY) (le_add_of_nonneg_right hZ)
    have h1 := S.fee_nonneg hY
    have h2 := S.fee_nonneg hZ
    rw [S.fee_add]
    rcases le_or_gt 0 (1-S.fee Z) with hz | hz
    · calc
        _ ≤ ((1-S.fee Z) * (1-S.fee Y)) * S.w X a :=
          mul_le_mul_of_nonneg_right (by nlinarith only [h1, h2]) ((h.ranks hx).w_pos a).le
        _ ≤ _ := by
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left (iy hx hxy) hz).trans (iz hxy hy)
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h1, hz])
        ((h.ranks hx).w_pos a).le).trans ((h.ranks hy).w_pos a).le

lemma corank (hy : Y ∈ S.dom) {i U} (hu : O.Fresh i U) :
    (1-S.fee Y) * (O.r i ⊤ - O.r i U) ≤ S.r Y i ⊤ - S.r Y i U := by
  let e := Fintype.equivFin O.Lane
  let : LinearOrder O.Lane := LinearOrder.lift' e e.injective
  have f := h.fraction h.zero_mem hy hy.1 hu
  rw [h.w_zero, h.r_zero] at f
  apply le_trans _ (sub_le_sub le_rfl f)
  rw [h.basic.r_top_sum h.toSetup, ← h.basic.grade_sum h.toSetup,
    (h.ranks hy).r_top_sum h.toSetup, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro a _
  have w := h.weight h.zero_mem hy.1 (by simpa) a
  rw [h.w_zero, zero_add] at w
  apply (mul_le_mul_of_nonneg_right ((le_div_iff₀ (h.basic.w_pos a)).mpr w)
    (sub_nonneg.mpr (h.basic.grade_le h.toSetup ..))).trans_eq
  rw [mul_sub, div_mul_cancel₀ _ (h.basic.w_pos a).ne', mul_comm]

lemma gain_zero (hy : Y ∈ S.dom) {i U} (hu : O.Fresh i U) :
    S.r Y i U - O.r i U ≤ S.fee Y * S.r Y i U := by
  simpa [h.r_zero] using h.gain h.zero_mem hy hy.1 hu

lemma rank_le_two (hy : Y ∈ S.dom) (hf : S.fee Y ≤ 1/2) (i U) : S.r Y i U ≤ 2 := by
  apply ((h.ranks hy).r_mono i le_top).trans
  have := h.gain_zero hy (h.fresh_top i)
  rw [h.basic.r_top] at this
  nlinarith only [this, hf]

end Fits

/-- The range of directions available for the step s. -/
structure Small (S : O.Shift) (s : ℝ) (D : Form v) : Prop where
  pos : 0 < s
  le : s ≤ 1
  nonneg : 0 ≤ D
  dom : s • (D+D) ∈ S.dom
  fee : S.fee (s • (D+D)) ≤ 1/2

lemma Fits.small (h : S.Fits) {D : Form v} (hD : 0 ≤ D) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), S.Small s D := by
  have he : Tendsto (fun s => s * S.fee (D+D)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr nhdsWithin_le_nhds :
      Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0)).mul_const (S.fee (D+D))
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one, h.small_mem (add_nonneg hD hD),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with s hs hd hf
  exact ⟨hs.1, hs.2, hD, hd, by rwa [S.fee_smul]⟩

/-- Maximum gain per s along any segment in the range. -/
def cap (S : O.Shift) (D : Form v) : ℝ := S.fee (D+D) * 2

variable {s : ℝ} {D : Form v}

lemma cap_nonneg (S : O.Shift) (hD : 0 ≤ D) : 0 ≤ S.cap D :=
  mul_nonneg (S.fee_nonneg (add_nonneg hD hD)) (by norm_num)

namespace Small

variable (q : S.Small s D)
include q

lemma mem (hx : 0 ≤ X) (hle : X ≤ D+D) : s • X ∈ S.dom :=
  down q.dom (smul_nonneg q.pos.le hx) (smul_le_smul_of_nonneg_left hle q.pos.le)

lemma le_add : D ≤ D+D := le_add_of_nonneg_right q.nonneg

lemma endpoint : s • D ∈ S.dom := q.mem q.nonneg q.le_add

lemma fee_le (hle : X ≤ s • (D+D)) : S.fee X ≤ 1/2 :=
  (S.fee_mono hle).trans q.fee

omit q in
lemma fee_cap (hle : X ≤ s • (D+D)) : S.fee X * 2 ≤ s * S.cap D := by
  rw [cap, ← mul_assoc, ← S.fee_smul]
  exact mul_le_mul_of_nonneg_right (S.fee_mono hle) (by norm_num)

end Small

namespace Fits

variable (h : S.Fits) (q : S.Small s D) {i : O.Stage} {U : O.Term}
include h q

lemma rank_end (i U) : S.r (s • D) i U ≤ 2 :=
  h.rank_le_two q.endpoint (q.fee_le (smul_le_smul_of_nonneg_left q.le_add q.pos.le)) i U

lemma segment_gain (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : Y ≤ s • (D+D)) (hu : O.Fresh i U) :
    S.r Y i U - S.r X i U ≤ s * S.cap D := by
  have hm := down q.dom (hx.trans hxy) hy
  apply (h.gain (down hm hx hxy) hm hxy hu).trans
  exact (mul_le_mul_of_nonneg_left (h.rank_le_two hm (q.fee_le hy) i U)
    (S.fee_nonneg (sub_nonneg.mpr hxy))).trans
      (Small.fee_cap ((sub_le_self _ hx).trans hy))

lemma base_gain (hx : 0 ≤ X) (hle : X ≤ D+D) (hu : O.Fresh i U) :
    S.r (s • X) i U - O.r i U ≤ s * S.cap D := by
  rw [← h.r_zero]
  exact h.segment_gain q le_rfl (smul_nonneg q.pos.le hx)
    (smul_le_smul_of_nonneg_left hle q.pos.le) hu

omit h q in
private lemma min_pt {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ)
    (hc : ContinuousOn f (Set.Icc 0 s)) (hle : f 0 ≤ f s) :
    ∃ a ∈ Set.Ico 0 s, ∀ b ∈ Set.Icc 0 s, f a ≤ f b := by
  obtain ⟨a, ha, m⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs.le) hc
  rcases ha.2.lt_or_eq with lt | rfl
  · exact ⟨a, ⟨ha.1, lt⟩, fun _ hb => m hb⟩
  · exact ⟨0, ⟨le_rfl, hs⟩, fun _ hb => hle.trans (m hb)⟩

/-- Excursion on the last leg. Pick a point with high right slope by an
elementary mean value argument; transport back and read this slope by
the expansion at zero. The loss of rank is small provided the endpoint
itself didn't lose much. -/
lemma excursion (hx : 0 ≤ X) (hxy : X ≤ Y) (hy : Y ≤ D+D)
    (hu : O.Fresh i U) {slope : ℝ}
    (hle : s * slope ≤ S.r (s • Y) i U - S.r (s • X) i U) :
    ∃ j V, i ≤ j ∧ O.Fresh j V ∧ V ≤ U ∧
      slope ≤ (Y-X).dot (O.d j V) + s * S.cap D ^ 2 ∧
      S.r (s • Y) i U - O.r j V ≤ s * (2*S.cap D) := by
  have hdiff := sub_nonneg.mpr hxy
  let z : ℝ → Form v := fun a => s • X + a • (Y-X)
  have zmono : Monotone z := fun _ _ hab =>
    add_le_add le_rfl (smul_le_smul_of_nonneg_right hab hdiff)
  have z0 : z 0 = s • X := by simp [z]
  have zs : z s = s • Y := by simp [z, ← smul_add]
  have x0 := smul_nonneg q.pos.le hx
  have xy := smul_le_smul_of_nonneg_left hxy q.pos.le
  have y1 := smul_le_smul_of_nonneg_left hy q.pos.le
  have hz {a} (ha : a ∈ Set.Icc 0 s) : z a ∈ S.dom :=
    down q.dom (x0.trans (z0.symm.trans_le (zmono ha.1))) ((zmono ha.2).trans (zs.trans_le y1))
  have hc := (h.cont_r hu).comp (f := z) (by unfold z; fun_prop)
    (show Set.MapsTo z (Set.Icc 0 s) S.dom from fun _ => hz)
  obtain ⟨a, ha, m⟩ := min_pt q.pos (fun a => S.r (z a) i U - a * slope)
    (hc.sub (by fun_prop)) (by rw [zs, z0]; linarith only [hle])
  have zm := hz (Set.Ico_subset_Icc_self ha)
  have zy := (zmono ha.2.le).trans_eq zs
  have z1 := zy.trans y1
  obtain ⟨j, V, hij, hv, hvu, e⟩ := h.back zm.1 hu
  have e0 : O.r j V = S.toll (z a) * S.r (z a) i U := by
    simpa only [h.r_zero, zero_add] using e h.zero_mem (by simpa)
  have toll_gap : (1 - S.toll (z a)) * 2 ≤ s * S.cap D :=
    (mul_le_mul_of_nonneg_right (sub_le_comm.mp (S.sub_le_toll (z a))) (by norm_num)).trans
      (Small.fee_cap z1)
  have toll_nonneg := sub_nonneg.mpr (S.toll_le zm.1)
  refine ⟨j, V, hij, hv, hvu, ?_, ?_⟩
  · have hderiv : S.toll (z a) * slope ≤ (Y-X).dot (O.d j V) := by
      apply ge_of_tendsto (h.quotient hv hdiff)
      filter_upwards [h.small_mem hdiff, Ioc_mem_nhdsGT (sub_pos.mpr ha.2)]
        with t hm ht
      have hi : a + t ∈ Set.Icc 0 s :=
        ⟨add_nonneg ha.1 ht.1.le, by linarith only [ht.2]⟩
      have ez : t • (Y-X) + z a = z (a+t) := by unfold z; rw [add_smul]; abel
      rw [le_div_iff₀ ht.1, e0, e hm (ez.symm ▸ hz hi), ez, ← mul_sub, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (S.toll_pos _).le
      linarith only [m _ hi]
    have slope_le := le_of_mul_le_mul_right
      (by rw [mul_comm slope, mul_comm (S.cap D)]
          exact hle.trans (h.segment_gain q x0 xy y1 hu) :
        slope * s ≤ S.cap D * s) q.pos
    suffices (1-S.toll (z a)) * slope ≤ s * S.cap D ^ 2 by linarith only [this, hderiv]
    rw [sq, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left slope_le toll_nonneg).trans
      (mul_le_mul_of_nonneg_right (by linarith only [toll_gap, toll_nonneg])
        (S.cap_nonneg q.nonneg))
  · rw [e0]
    linarith only [h.segment_gain q zm.1 zy y1 hu, toll_gap,
      mul_le_mul_of_nonneg_left (h.rank_le_two zm (q.fee_le z1) i U) toll_nonneg]

end Fits

end OAI.NumberTheory.BSD.RADCOM.Orchard.Shift
