module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill.Strings

/-!
# Radial range, reach and ker
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
open scoped Ac _root_.Topology
open ArithmeticIntersections FundamentalCurve Filter

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] {c : Trio} (m : c.Mill) {X Y Z : c.B.R.N}
variable [Serre.Available.{0}] [Brew] [HavePrior]

variable {a s q : ℝ}

omit [GenericKit] [Wires.ExtensionKit] [Serre.Available] [Brew] [HavePrior] in
private lemma tau_le {C : Ac.{0}} [Abel C] [TauDepth C] {s t : ℝ} (h : s ≤ t) (A : C) :
    (tau t A).range ≤ (tau s A).range := by
  rw [TauDepth.tau_range,TauDepth.tau_range]
  exact Depths.D_anti h A

lemma rad_delay (ha : 0 < a) {w : m.W} (hq : 0 < q) (hw : w.Deep q) (s) :
    m.E.W.Delay ((m.rad s a).mat w) (q*(s-a)) := by
  rcases le_or_gt s a with hs | hs
  · exact Wires.delay_nonpos (mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr hs))
  have ht := mul_pos hq (sub_pos.mpr hs)
  rw [Wires.delay_iff le_rfl, ← TauDepth.tau_range]
  change ((m.ev _).map ((m.rad s a).tick w)).range ≤ (tau _ _).range
  rw [← m.drop_range,← m.drop_tau]
  apply m.U.bsub_mono_ae
  filter_upwards [m.deep hw] with i hi
  exact ((m.r i).rad_lower (m.V i) ha hs.le (m.atPt w i) ht).trans
    (tau_le (mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hs.le)) _)

omit [HavePrior] in
/-- Close a depth estimate at the endpoint. -/
lemma reach_endpoint {A : m.spool} {t} (p : Sb (m.ev t A)) (s)
    (h : ∀ u, s < u → Depths.D u _ ≤ p) :
    Depths.D s _ ≤ p := by
  have hc : Continuous fun u => rk (Depths.D u (m.ev t A)) := by
    have e (u) : rk (Depths.D u (m.ev t A)) =
        len _ (m.ev t A) - max (min u t) 0 * m.E.W.rank A := by
      rw [← m.E.W.h_eval]
      exact eq_sub_of_add_eq ((len _).sb_D_add_h _ u)
    simp_rw [e]
    fun_prop
  rw [← inf_eq_left]
  apply eq_of_le_of_rk_ge inf_le_left
  apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi s))
  filter_upwards [self_mem_nhdsWithin] with u (hu : s < u)
  exact (len _).sb_mono (le_inf (Depths.D_anti hu.le _) (h _ hu))

lemma rad_reach (ha : 0 < a) (hs : 0 ≤ s) (z : c.Pt) :
    m.E.W.Reaches ((m.rad s a).mat (.fixed z)) (c.val z * (s+a)) := by
  obtain ⟨t,ht⟩ := exists_gt (max (c.val z * (s+a)) 0)
  refine m.E.W.reaches_of ht (m.reach_endpoint _ _ fun u hu => ?_)
  rw [← TauDepth.tau_range]
  change (tau _ _).range ≤ ((m.ev t).map ((m.rad s a).tick (.fixed z))).range
  rw [← m.drop_range,← m.drop_tau]
  apply m.U.bsub_mono_ae
  have e : Tendsto (fun i => (m.r i).b.band.upper) m.U.f (𝓝 1) := by
    simpa only [Real.exp_zero] using! Real.continuous_exp.continuousAt.tendsto.comp m.focus.tendsto
  have k := e.const_mul (c.val z * (s+a))
  rw [mul_one] at k
  filter_upwards [k.eventually (ge_mem_nhds hu)] with i hi
  exact (tau_le hi _).trans ((m.r i).rad_upper (m.V i) ha hs z (lt_of_le_of_lt (le_max_right ..) ht))

lemma rad_dead (ha : 0 < a) (hs : a < s) :
    (m.rad s a).mat .origin = 0 := by
  refine m.ext _ _ fun t ht => ?_
  have h := m.rad_delay ha (w := .origin) (div_pos ht (sub_pos.mpr hs)) trivial s
  rw [div_mul_cancel₀ _ (sub_pos.mpr hs).ne'] at h
  exact h.trans (m.E.W.coeff_zero ..).symm

lemma rad_stop (ha : 0 < a) (hs : a ≤ s) :
    (m.rad s a).mat .origin = 0 := by
  refine m.ext _ _ fun t ht => ?_
  rw [k,k,Wires.coeff_zero]
  apply (len_faithful _).rk_eq_zero.mp
  apply le_antisymm _ (Length.rk_nonneg ..)
  have lim : Tendsto (fun b : ℝ => max t 0 * (a-b)) (𝓝[<] a) (𝓝 0) := by
    have e := (tendsto_const_nhds (x := a) |>.sub
      (show Tendsto id (𝓝[<] a) (𝓝 a) from nhdsWithin_le_nhds)).const_mul (max t 0)
    simpa using e
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
    with b (hb : b < a) (hb0 : 0 < b)
  have e := m.cut_rad .origin hb.le (ha.le.trans hs)
  rw [m.rad_dead hb0 (hb.trans_le hs),Mor.seq_zero] at e
  rw [← m.snip_defect hb0.le hb.le .origin t]
  apply Length.sb_mono
  rw [Mor.range_le_ker_iff,k,← Wires.coeff_seq, ← e,Wires.coeff_zero]

lemma rad_cost (hs : 0 ≤ s) (ha : s ≤ a) (w) (t) :
    rk (m.k ((m.rad s a).mat w) t).ker ≤ max t 0 * s := by
  rcases le_or_gt t 0 with ht|ht
  · refine ((len _).sb_mono le_top).trans_eq ((Length.sb_top ..).trans ?_)
    rw [m.worth (hs.trans ha),max_eq_right ht,zero_mul,zero_mul]
  rw [max_eq_left ht.le]
  apply le_of_tendsto (m.cost_lim ((m.rad s a).tick w) t)
  exact .of_forall fun i =>
    (m.r i).rad_cost (m.V i) (m.r i).whole (m.rank i) hs ha _ ht

lemma rad_ker (hs : 0 < s) (ha : s < a) (t) :
    (m.k ((m.rad s a).mat .origin) t).ker =
      (m.k ((m.snip a (a-s)).mat .origin) t).ker := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← m.insert_range hs.le ha, Mor.range_le_ker_iff,
      k,k,← Wires.coeff_seq,m.insert_rad hs.le _ hs.le,
      m.rad_stop hs le_rfl,Mor.zero_seq,Wires.coeff_zero]
  rw [m.snip_defect (sub_nonneg.mpr ha.le) (sub_le_self _ hs.le),sub_sub_cancel]
  exact m.rad_cost hs.le ha.le _ _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Trio.Mill
