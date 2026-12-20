module

public import OAI.NumberTheory.BSD.Prob.Degree.Opt
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.ShaFiniteness.FS.Upper

/-!
# Endpoint behavior of slope calls

For closed degrees: as strike tends to +∞ (-∞), calls (puts) vanish,
and optimizers, degrees of optimizers converge to the corresponding
endpoint data. Also: pointwise USC criteria via the two adjacent tails,
recovery of extended degree from negative-strike calls on [⊥,x]
(even with irregular x), and upper semicontinuity of such calls.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Degree
open HeckeWeil.AR Set Filter Topology

variable {L : Type*} [RankLat L] (D : Degree L)
  {a b x y : L} {s t : ℝ}

/-! ## USC at regular points -/

lemma exists_cone (h : UpperSemicontinuousAt D.extd x) (ht : D.extd x < ↑t) :
    ∃ s > (0:ℝ), ∀ y, D.reg y → D.d y ≤ t + s * dist y x := by
  obtain ⟨C,hC⟩ := D.bdd
  obtain ⟨δ,hδ,k⟩ := Metric.eventually_nhds_iff.mp (h _ ht)
  obtain ⟨s,hgt⟩ := exists_gt (max 0 ((C - t) / δ))
  obtain ⟨hs,hs'⟩ := max_lt_iff.mp hgt
  refine ⟨s,hs,fun y hy => ?_⟩
  rcases lt_or_ge (dist y x) δ with hyx|hyx
  · have hi : D.extd y < ↑t := k hyx
    rw [D.extd_eq hy, WithBot.coe_lt_coe] at hi
    exact hi.le.trans (le_add_of_nonneg_right (mul_nonneg hs.le dist_nonneg))
  · cash only [hC y hy, hs, hs', hδ, hyx]

lemma tendsto_callBetween_of_usc (ha : D.reg a) (hab : a ≤ b)
    (hua : UpperSemicontinuousAt D.extd a) :
    Tendsto (D.callBetween a b) atTop (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun _ h => .of_forall fun s => h.trans_le (D.callBetween_nonneg ha hab s), ?_⟩
  intro ε hε
  obtain ⟨r,hr,hlt⟩ := exists_between hε
  obtain ⟨s,-,k⟩ := D.exists_cone (t := D.d a + r) hua
    (by rw [D.extd_eq ha, WithBot.coe_lt_coe]; exact lt_add_of_pos_right _ hr)
  filter_upwards [eventually_ge_atTop s] with t ht
  refine lt_of_le_of_lt ((D.antitone_callBetween ha hab ht).trans
    (D.callBetween_le ha hab fun x hx hxa _ => ?_)) hlt
  rw [← dist_rank_of_le hxa, dist_comm]
  cash only [k x hx]

lemma tendsto_putBetween_of_usc (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (hub : UpperSemicontinuousAt D.extd b) :
    Tendsto (D.putBetween a b) atBot (𝓝 0) := by
  refine tendsto_order.mpr
    ⟨fun _ h => .of_forall fun s => h.trans_le (D.putBetween_nonneg hab hb s), ?_⟩
  intro ε hε
  obtain ⟨r,hr,hlt⟩ := exists_between hε
  obtain ⟨s,-,k⟩ := D.exists_cone (t := D.d b + r) hub
    (by rw [D.extd_eq hb, WithBot.coe_lt_coe]; exact lt_add_of_pos_right _ hr)
  filter_upwards [eventually_le_atBot (-s)] with t ht
  refine lt_of_le_of_lt ((D.monotone_putBetween ha hab ht).trans
    (D.putBetween_le ha hab fun x hx _ hxb => ?_)) hlt
  rw [← dist_rank_of_le hxb]
  cash only [k x hx]

lemma le_cone (hx : D.reg x) (hy : D.reg y) (s : ℝ) :
    D.d y ≤ D.d x + D.putOn x (-s) + D.callBetween x ⊤ s + s * dist y x := by
  rw [dist_eq_d1, d1, gap, gap, inf_comm y]
  cash only [D.supermod hx hy, len_val x y,
    D.le_putOn (D.reg_inf hx hy) inf_le_left (-s),
    D.le_callBetween (D.reg_sup hx hy) le_sup_left le_top s]

lemma uscAt_iff_tendsto (ha : D.reg a) :
    UpperSemicontinuousAt D.extd a ↔
      Tendsto (D.callBetween a ⊤) atTop (𝓝 0) ∧ Tendsto (D.putOn a) atBot (𝓝 0) := by
  refine ⟨fun h => ⟨D.tendsto_callBetween_of_usc ha le_top h,
    D.tendsto_putBetween_of_usc D.reg_bot bot_le ha h⟩, ?_⟩
  rintro ⟨hc,hp⟩ (_|t) ht
  · exact (not_lt_bot ht).elim
  change D.extd a < ↑t at ht
  change ∀ᶠ y in 𝓝 a, D.extd y < ↑t
  rw [D.extd_eq ha, WithBot.coe_lt_coe] at ht
  have h : Tendsto (fun s => D.d a + D.putOn a (-s) + D.callBetween a ⊤ s) atTop (𝓝 (D.d a)) := by
    simpa [Function.comp_def] using
      ((tendsto_const_nhds (x := D.d a)).add (hp.comp tendsto_neg_atTop_atBot)).add hc
  obtain ⟨s,hs⟩ := (h.eventually (gt_mem_nhds ht)).exists
  let f y := D.d a + D.putOn a (-s) + D.callBetween a ⊤ s + s * dist y a
  have hf : Continuous f := by unfold f; fun_prop
  have hfa : f a < t := by simpa [f] using hs
  filter_upwards [(hf.tendsto a).eventually (gt_mem_nhds hfa)] with y hy
  apply lt_of_not_ge
  rw [D.coe_le_extd]
  rintro ⟨hyr,hyt⟩
  exact not_le_of_gt (show f y < t from hy) (hyt.trans (D.le_cone ha hyr s))

lemma coe_le_extd_iff_of_usc (hu : UpperSemicontinuousAt D.extd x) :
    ↑t ≤ D.extd x ↔ ∀ v > (0 : ℝ), t + v * len x ≤ D.callOn x (-v) := by
  constructor
  · rw [coe_le_extd]
    rintro ⟨hx,ht⟩ v -
    cash only [D.le_callOn hx le_rfl (-v), ht]
  intro h
  by_contra! ht
  obtain ⟨_|r,hr,hlt⟩ := exists_between ht
  · exact not_lt_bot hr
  change D.extd x < ↑r at hr
  have hlt : r < t := WithBot.coe_lt_coe.mp hlt
  obtain ⟨s,hs,k⟩ := D.exists_cone hu hr
  apply hlt.not_ge
  rw [← add_le_add_iff_right (s * len x)]
  refine (h s hs).trans (D.callOn_le fun y hy hyx => ?_)
  cash only [k y hy, dist_rank_of_le hyx]

/-! ## Endpoints for closed degrees -/

namespace Closed
variable {D} (h : D.Closed)
include h

lemma coe_le_extd_iff :
    ↑t ≤ D.extd x ↔ ∀ v > (0 : ℝ), t + v * len x ≤ D.callOn x (-v) :=
  D.coe_le_extd_iff_of_usc (h.usc x)

lemma tendsto_callBetween (ha : D.reg a) (hab : a ≤ b) :
    Tendsto (D.callBetween a b) atTop (𝓝 0) :=
  D.tendsto_callBetween_of_usc ha hab (h.usc _)

lemma tendsto_putBetween (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    Tendsto (D.putBetween a b) atBot (𝓝 0) :=
  D.tendsto_putBetween_of_usc ha hab hb (h.usc _)

lemma tendsto_callOn (b : L) :
    Tendsto (D.callOn b) atTop (𝓝 0) :=
  D.tendsto_callBetween_of_usc D.reg_bot bot_le (h.usc _)

lemma tendsto_putOn (hb : D.reg b) :
    Tendsto (D.putOn b) atBot (𝓝 0) :=
  D.tendsto_putBetween_of_usc D.reg_bot bot_le hb (h.usc _)

lemma tendsto_call :
    Tendsto D.call atTop (𝓝 0) :=
  D.tendsto_callBetween_of_usc D.reg_bot bot_le (h.usc _)

lemma tendsto_put :
    Tendsto D.put atBot (𝓝 0) :=
  D.tendsto_putBetween_of_usc D.reg_bot bot_le D.reg_top (h.usc _)

section
variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
  {X : ℝ → L} (hX : ∀ s, D.OptBetween a b s (X s))
include ha hab hX

lemma tendsto_mul_dist_optBetween_atTop :
    Tendsto (fun s => s * dist (X s) a) atTop (𝓝 0) := by
  have hc : Tendsto (fun s => 2 * D.callBetween a b (s/2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((h.tendsto_callBetween ha hab).comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))).const_mul 2
  refine squeeze_zero' ?_ (.of_forall fun s => ?_) hc
  · filter_upwards [eventually_ge_atTop 0] with s hs using mul_nonneg hs dist_nonneg
  rw [dist_comm, dist_rank_of_le (hX s).lo]
  cash only [(hX s).supporting (s/2), D.callBetween_nonneg ha hab s]

lemma tendsto_optBetween_atTop : Tendsto X atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (h.tendsto_mul_dist_optBetween_atTop ha hab hX)
  filter_upwards [eventually_ge_atTop 1] with s hs using le_mul_of_one_le_left dist_nonneg hs

lemma tendsto_d_optBetween_atTop : Tendsto (fun s => D.d (X s)) atTop (𝓝 (D.d a)) := by
  have e s : D.d (X s) = D.callBetween a b s + s * dist (X s) a + D.d a := by
    rw [dist_comm, dist_rank_of_le (hX s).lo]
    cash only [(hX s).eqBetween]
  rw [funext e]
  simpa using ((h.tendsto_callBetween ha hab).add
    (h.tendsto_mul_dist_optBetween_atTop ha hab hX)).add_const (D.d a)

include hb

lemma tendsto_mul_dist_optBetween_atBot :
    Tendsto (fun s => -s * dist (X s) b) atBot (𝓝 0) := by
  have hc : Tendsto (fun s => 2 * D.putBetween a b (s/2)) atBot (𝓝 0) := by
    simpa [Function.comp_def] using
      ((h.tendsto_putBetween ha hab hb).comp (tendsto_id.atBot_div_const
        (by norm_num : (0:ℝ)<2))).const_mul 2
  refine squeeze_zero' ?_ (.of_forall fun s => ?_) hc
  · filter_upwards [eventually_le_atBot 0] with s hs using mul_nonneg (neg_nonneg.mpr hs) dist_nonneg
  rw [dist_rank_of_le (hX s).hi]
  cash only [(hX s).supporting (s/2), D.putBetween_nonneg hab hb s] unfold [putBetween]

lemma tendsto_optBetween_atBot : Tendsto X atBot (𝓝 b) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (h.tendsto_mul_dist_optBetween_atBot ha hab hb hX)
  filter_upwards [eventually_le_atBot (-1)] with s hs
  exact le_mul_of_one_le_left dist_nonneg (le_neg.mpr hs)

lemma tendsto_d_optBetween_atBot : Tendsto (fun s => D.d (X s)) atBot (𝓝 (D.d b)) := by
  have e s : D.d (X s) = D.putBetween a b s + -s * dist (X s) b + D.d b := by
    rw [dist_rank_of_le (hX s).hi]
    cash only [(hX s).eq_putBetween]
  rw [funext e]
  simpa using ((h.tendsto_putBetween ha hab hb).add
    (h.tendsto_mul_dist_optBetween_atBot ha hab hb hX)).add_const (D.d b)

end

lemma tendsto_weakBetween_atTop (ha : D.reg a) (hab : a ≤ b) :
    Tendsto (D.weakBetween a b) atTop (𝓝 a) :=
  h.tendsto_optBetween_atTop ha hab (h.opt_weakBetween ha hab)

lemma tendsto_weakBetween_atBot (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    Tendsto (D.weakBetween a b) atBot (𝓝 b) :=
  h.tendsto_optBetween_atBot ha hab hb (h.opt_weakBetween ha hab)

lemma tendsto_strictBetween_atTop (ha : D.reg a) (hab : a ≤ b) :
    Tendsto (D.strictBetween a b) atTop (𝓝 a) :=
  h.tendsto_optBetween_atTop ha hab (h.opt_strictBetween ha hab)

lemma tendsto_strictBetween_atBot (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b) :
    Tendsto (D.strictBetween a b) atBot (𝓝 b) :=
  h.tendsto_optBetween_atBot ha hab hb (h.opt_strictBetween ha hab)

lemma tendsto_weakOn_atTop (b : L) :
    Tendsto (D.weakOn b) atTop (𝓝 ⊥) :=
  h.tendsto_optBetween_atTop D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_weakOn_atBot (hb : D.reg b) :
    Tendsto (D.weakOn b) atBot (𝓝 b) :=
  h.tendsto_optBetween_atBot D.reg_bot bot_le hb (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_strictOn_atTop (b : L) :
    Tendsto (D.strictOn b) atTop (𝓝 ⊥) :=
  h.tendsto_optBetween_atTop D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_strictOn_atBot (hb : D.reg b) :
    Tendsto (D.strictOn b) atBot (𝓝 b) :=
  h.tendsto_optBetween_atBot D.reg_bot bot_le hb (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_weak_atTop :
    Tendsto D.weak atTop (𝓝 ⊥) :=
  h.tendsto_optBetween_atTop D.reg_bot bot_le (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_weak_atBot :
    Tendsto D.weak atBot (𝓝 ⊤) :=
  h.tendsto_optBetween_atBot D.reg_bot bot_le D.reg_top (h.opt_weakBetween D.reg_bot bot_le)

lemma tendsto_strict_atTop :
    Tendsto D.strict atTop (𝓝 ⊥) :=
  h.tendsto_optBetween_atTop D.reg_bot bot_le (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_strict_atBot :
    Tendsto D.strict atBot (𝓝 ⊤) :=
  h.tendsto_optBetween_atBot D.reg_bot bot_le D.reg_top (h.opt_strictBetween D.reg_bot bot_le)

lemma tendsto_d_weak_atTop : Tendsto (fun s => D.d (D.weak s)) atTop (𝓝 0) := by
  simpa using h.tendsto_d_optBetween_atTop D.reg_bot le_top (h.opt_weak)

lemma tendsto_d_weak_atBot : Tendsto (fun s => D.d (D.weak s)) atBot (𝓝 (D.d ⊤)) :=
  h.tendsto_d_optBetween_atBot D.reg_bot le_top D.reg_top h.opt_weak

lemma tendsto_d_strict_atTop : Tendsto (fun s => D.d (D.strict s)) atTop (𝓝 0) := by
  simpa using h.tendsto_d_optBetween_atTop D.reg_bot le_top (h.opt_strict)

lemma tendsto_d_strict_atBot : Tendsto (fun s => D.d (D.strict s)) atBot (𝓝 (D.d ⊤)) :=
  h.tendsto_d_optBetween_atBot D.reg_bot le_top D.reg_top h.opt_strict

/-! ## USC in the upper endpoint -/

section
variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι]
  {Z : ι → L}

/-- Downward continuity of non-strict optimizers in the upper endpoint. -/
lemma weakOn_iInf (hz : Antitone Z) (s : ℝ) :
    D.weakOn (⨅ i, Z i) s = ⨅ i, D.weakOn (Z i) s := by
  let b := ⨅ i, Z i
  let X i := D.weakOn (Z i) s
  let x := ⨅ i, X i
  have hx : Tendsto X atTop (𝓝 x) :=
    tendsto_atTop_iInf fun _ _ hij => h.weakOn_mono (hz hij) s
  have hm : D.reg x ∧ D.callOn b s + s * len x ≤ D.d x := by
    refine h.limit hx (tendsto_const_nhds.add (tendsto_const_nhds.mul hx.len)) (.of_forall fun i => ?_)
    have hi := h.opt_weakOn (Z i) s
    exact ⟨hi.reg, add_le_of_le_sub_right ((D.callOn_mono (iInf_le Z i) s).trans_eq hi.eqOn.symm)⟩
  have hxb : x ≤ b := iInf_mono fun i => (h.opt_weakOn (Z i) s).hi
  exact le_antisymm (le_iInf fun i => h.weakOn_mono (iInf_le Z i) s)
    (OptOn.of_ge hm.1 hxb (le_sub_iff_add_le.mpr hm.2)).le_weakOn

end

lemma upper_gap_weakOn (s : ℝ) (x : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, gap y x < δ → gap (D.weakOn y s) (D.weakOn x s) < ε :=
  ShaFiniteness.upper_gap (f := fun y => D.weakOn y s) (fun _ _ hy => h.weakOn_mono hy s)
    (fun _ hz => h.weakOn_iInf hz s) x hε

lemma tendsto_gap_weakOn (s : ℝ) {ι : Type*} {l : Filter ι} {Y : ι → L}
    (hY : Tendsto Y l (𝓝 x)) :
    Tendsto (fun i => gap (D.weakOn (Y i) s) (D.weakOn x s)) l (𝓝 0) :=
  ShaFiniteness.tendsto_gap_upper (f := fun y => D.weakOn y s) (fun _ _ hy => h.weakOn_mono hy s)
    (fun _ hz => h.weakOn_iInf hz s) hY

lemma tendsto_weakOn_of_ge (s : ℝ) {ι : Type*} {l : Filter ι} {Y : ι → L}
    (hY : Tendsto Y l (𝓝 x)) (hle : ∀ᶠ i in l, x ≤ Y i) :
    Tendsto (fun i => D.weakOn (Y i) s) l (𝓝 (D.weakOn x s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine (h.tendsto_gap_weakOn s hY).congr' ?_
  filter_upwards [hle] with i hi
  rw [dist_eq_d1, d1, gap_eq_zero.mpr (h.weakOn_mono hi s), add_zero]

theorem usc_callOn (s : ℝ) : UpperSemicontinuous (fun x => D.callOn x s) := by
  have e x : (D.shift (-s)).extd (D.weakOn x s) = D.callOn x s := by
    have hx := h.opt_weakOn x s
    rw [(D.shift (-s)).extd_eq hx.reg, d_shift _ hx.reg, neg_mul, ← sub_eq_add_neg, hx.eqOn]
  intro x t ht
  have hx : (D.shift (-s)).extd (D.weakOn x s) < ↑t := by
    rw [e, WithBot.coe_lt_coe]
    exact ht
  have hy : Tendsto (fun y => x ⊔ y) (𝓝 x) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sup_nhds (tendsto_id : Tendsto id (𝓝 x) _)
  filter_upwards [(h.tendsto_weakOn_of_ge s hy (.of_forall fun _ => le_sup_left)).eventually
    ((h.shift _).usc _ _ hx)] with y hy
  change (D.shift (-s)).extd (D.weakOn (x ⊔ y) s) < ↑t at hy
  rw [e, WithBot.coe_lt_coe] at hy
  exact (D.callOn_mono le_sup_right s).trans_lt hy

end Closed
end OAI.NumberTheory.BSD.Degree
