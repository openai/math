module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.Cadence
public import OAI.NumberTheory.Langlands.MarkLimits
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.BTIntervalCompleteness
import OAI.NumberTheory.Langlands.BLine.BoxBasic

/-! Spectator deletion and relative uniform convergence. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer

open CategoryTheory.Langlands

open scoped Ac
open Cyc Jensen BLine Rack

variable {p : ℕ} [Fact p.Prime] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [LMS.CompletionTheory.{0}]
  {A B : FB C} {M : Mixer p C}
  {x x' : K p → BL A} {y : K p → BL B} {i : Side}

open Set Topology Filter

private lemma local_bound (h : Modest x) (b : FB.Active A) (a : ℤ_[p]ˣ) {w} (hw : w ∈ punct p) :
    ∃ l u, ∀ᶠ z in w.cn, b.row.point (x (pow a z)) ∈ Icc l u := by
  obtain ⟨d,hd⟩ := exists_gt (depth w)
  obtain ⟨t,p,h⟩ := h.weaker
  let o := BL.base A
  refine ⟨b.row.point (o.move (-(t*d))), b.row.point (o.move (t*d)), ?_⟩
  filter_upwards [(tendsto_v hw.1).eventually (gt_mem_nhds hd),
    (tendsto_pt_cn w).eventually ((isOpen_punct _).eventually_mem hw)] with z hz gz
  have h := h _ ((pt_mem_punct.mp gz).pow a)
  rw [v_pow] at h
  have k := mul_le_mul_of_nonneg_left hz.le p.le
  rw [mem_Icc, Row.point_le_point, Row.point_le_point]
  exact ⟨(BL.move_mono le_rfl (neg_le_neg k)).trans h.1,
    h.2.trans (BL.move_mono le_rfl k)⟩

lemma scaled_rdist (b : FB.Active A) (u v : BL A) {ε : ℝ}
    (h : rdist u v ≤ ε * b.row.dim) :
    rdist (b.row.point u) (b.row.point v) ≤ ε := by
  rw [rdist, Row.gap_point, Row.gap_point, ← mul_add, inv_mul_le_iff₀ b.row.dim_pos, mul_comm]
  exact h

lemma Tuneful.reg (h : Tuneful x) (hb : Modest x) (b : FB.Active A) (a : ℤ_[p]ˣ) :
    RegOn (punct p) (fun z => b.row.point (x (pow a z))) where
  cont z hz := by
    obtain ⟨_,_,k⟩ := local_bound hb b a hz
    rw [cn_pt] at k
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply (BTMetric.tendsto_dist_iff_of_mem_Icc k (Eventually.of_forall
      fun _ => k.self_of_nhds)).mpr
    refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall (fun _ => h.trans_le
      (rdist_nonneg ..)), fun ε hε => ?_⟩
    have g := (pt_mem_punct.mp hz).pow a
    obtain ⟨t,-,k⟩ := h _ (div_pos (mul_pos (half_pos hε) b.row.dim_pos) g.vpos)
    filter_upwards [Metric.closedBall_mem_nhds z
      ((scale p).rad_pos (t * v (pow a z)))] with w hw
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply scaled_rdist
    exact (k _ g _ (by rw [Near,dist_pow_eq]; exact hw)).trans_eq
      (div_mul_cancel₀ _ g.vpos.ne')
  bounded _ hw := by
    obtain ⟨l,u,h⟩ := local_bound hb b a hw
    use dist l u + dist l 0
    filter_upwards [h] with _ hz
    exact (dist_triangle _ l _).trans (add_le_add (BTMetric.dist_le_of_mem_Icc hz
      ⟨le_rfl,hz.1.trans hz.2⟩) le_rfl)

lemma Mood.of_approx [NatTransferWorks.{0,0}]
    (vM : M.Valid) (hb : Modest x)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, M.Mood y ∧ ∀ z, Good z → rdist (x z) (y z) ≤ ε * v z) :
    M.Mood x := by
  have tune : Tuneful x := by
    intro ε hε
    have p : 0 < ε/3 := by positivity
    obtain ⟨y,hy,k⟩ := h _ p
    obtain ⟨t,q,r⟩ := hy.tuneful _ p
    refine ⟨t,q,fun z hz w hw => ?_⟩
    have d := lt_mul_of_one_lt_left hz.vpos q
    have b := k _ (hw.good hz d)
    rw [hw.v_eq hz d] at b
    linarith [rdist_triangle (x w) (y w) (x z),rdist_triangle (y w) (y z) (x z),
      rdist_comm (x z) (y z),k _ hz,r _ hz _ hw]
  refine ⟨fun w a b => .of_approx_rdist ((tune.reg hb b a).mono (vM.domain w).2) ?_,hb,tune⟩
  intro box hbox ε hε
  have sub := hbox.trans (vM.domain w).2
  obtain ⟨d,hd⟩ := box.isCompact.bddAbove_image (f := depth) (fun _ hz =>
    (continuousAt_depth (sub hz).1).continuousWithinAt)
  have p : 0 < max d 1 := lt_max_of_lt_right zero_lt_one
  have q := div_pos (mul_pos hε b.row.dim_pos) p
  obtain ⟨y,hy,k⟩ := h _ q
  refine ⟨_, (hy.mark w a b).mono hbox, fun z hz => ?_⟩
  have d : v (pow a z) ≤ max d 1 := by
    rw [v_pow,← depth_pt]
    exact le_max_of_le_left (hd ⟨_,hz,rfl⟩)
  exact scaled_rdist _ _ _ ((k _ ((pt_mem_punct.mp (sub hz)).pow a)).trans
    ((mul_le_mul_of_nonneg_left d q.le).trans_eq (div_mul_cancel₀ _ p.ne')))

lemma Mood.delete [DeleteAPI.{0,0}] [Subsingleton (Eval C)]
    (h : M.Mood (fun z => (x z).tensor (BL.base B))) (pos : 0 < len C (win 1 B))
    (vM : M.Valid) (hb : Modest x) : M.Mood x where
  modest := hb
  mark w a b := by
    let c := (FB.active_of_pos pos).row
    have k := h.mark w a (b.row * c).active
    rw [Function.comp_def] at k
    apply MarkOn.delete (B := c) (y := fun _ => 0) _ (vM.domain w).1
    · exact fun _ _ => (FB.system C).centered_zero _
    · simpa only [← c.point_base, ← Row.point_tensor] using! k
  tuneful ε hε := by
    obtain ⟨t,p,h⟩ := h.tuneful _ (mul_pos pos hε)
    refine ⟨t,p,fun z hz w hw => ?_⟩
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [← mul_assoc, ← Tuneful.rdist_tensor_left _ _ (BL.base B)]
    exact h z hz w hw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer
