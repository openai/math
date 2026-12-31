module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.ParamAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.SampleNorm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.GaugeBeltTube
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.JetJNorm
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.SlabSum
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Level.SlabWeight

/-!
# Recovering parameter estimates

From low bounds, each parameter kick (an instantaneous measurement)
is controlled at the corresponding ℓ²-amplitude times the inverse
weight. In particular the collection of kicks is ℓ¹-controlled, by
summability of the squared inverse weight.

Each positive derivative of the parameter within one slab is just a
fixed function times the kick. Parameter differences themselves start
at zero and are controlled by absolute summation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false
noncomputable section

section
namespace Kerr.Gauge
open SmoothBranching SmoothBranching.Extensions

open SmoothBranching.CEFE SmoothBranching.Ultra
open _root_.Filter _root_.Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology _root_.ContDiff

local notation "W" => Level.weight 3

variable (c : Ctx)

def a [UIdx] : V 4 → Frm TAlg := c.s.h.errA - c.s'.h.errA

def q [UIdx] : ℝ → V 4 := c.s.h.p - c.s'.h.p

lemma arep [UIdx] : Zone.Represents c.err.a.run (a c) :=
  ⟨fun z => (c.s.represents_errA.cd z).sub (c.s'.represents_errA.cd z), fun _ => rfl⟩

lemma qrep [UIdx] : Zone.Represents c.err.p.run (fun z => q c (z 0)) := by
  rw [c.err_p]
  exact ⟨fun z => (c.s.represents_p.cd z).sub (c.s'.represents_p.cd z), fun _ => rfl⟩

variable [Ctrl]

def kick [UIdx] (k : ℕ) : V 4 := Ctrl.measure (snapshot (a c) (tick k))

variable {c} {θ : Bool} {t : c.d.Time}

/-! ## Size of the kicks -/

lemma often_kick [CtrlLow] (h : c.err.Low c.N c.ε θ t) :
    Often fun k A => Ev (tick k ≤ t.val) → ‖kick c k‖ ≲{θ} c.ε*A/W (tick k) := by
  refine Major.mono h fun k A hk ht => ?_
  obtain ⟨C,hC,hb⟩ := exists_measure_le
  have : ∀ [UIdx], Nonempty c.d.zone.Loc := ⟨c.d.zone.loc 0⟩
  have hex : Ev (∃ z : c.d.zone.Loc, z.val 0 = tick k ∧ 0.24 ≤ x z.val ∧
      ‖kick c k‖ ≤ C * jnorm 2 (a c) z.val) := by
    filter_upwards [ht] with i ht
    have hm (y) (hy : y ∈ belt 0.01) :=
      t.dom_sub (t.good.belt_dom ⟨tick_nonneg k, ht⟩ hy)
    obtain ⟨y,hy,hb⟩ := hb (a c) (tick k) (fun y hy =>
      ((arep c).cd ⟨_, hm y hy⟩).of_le (WithTop.coe_le_coe.mpr le_top))
    exact ⟨⟨_, hm y hy⟩, tx_zero (tick k) y, (x_mem_of_belt hy _).1, hb⟩
  obtain ⟨z, hz⟩ := ev_exists'.mp hex
  have hs : Ev (z.val 0 ∈ slab t.val k) := by
    filter_upwards [hz, ht] with i hz ht
    rw [hz.1]; exact tick_mem_slab.mpr ht
  have hx : 1 ≲ x z.val := by
    apply Bound.of_at 5
    filter_upwards [hz] with i hz
    rw [abs_one]
    linarith only [hz.2.1.trans (le_abs_self _)]
  have hn : 2 ≤ c.N - 25 := by have := c.large; omega
  have hj : jnorm 2 (a c) z.val ≲{θ} c.ε*A/W (z.val 0) :=
    (Jet.pcap_iff_jnorm (.of_forall (arep c))).mp (fun l hl => (hk z hs hx).a l (hl.trans hn))
  refine Rel.pre (.of_at C ?_) (hj.trans (.of_ev_eq ?_))
  · filter_upwards [hz] with i hz
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (jnorm_nonneg ..)]
    exact hz.2.2
  · filter_upwards [hz] with i hz; rw [hz.1]

/-! ## Derivative formula -/

omit [Ctrl] in
lemma near_diff [UIdx] (s : Sheet c.d) (z : c.d.zone.Loc) :
    ∀ᶠ y in 𝓝 z.val, DifferentiableAt ℝ s.h.p (y 0) := by
  have h := (s.valid.cd_p z.property).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  exact ((continuous_apply 0).continuousAt.eventually (h.eventually (by simp))).mono
    fun _ hy => hy.differentiableAt (by simp)

lemma germ [UIdx] (v : c.Feedback)
    (z : c.d.zone.Loc) (k : ℕ) (hz : z.val 0 ∈ Icc (tick k) (tick k+32)) :
    ∀ᶠ y in 𝓝 z.val, HasDerivAt (q c) (bump (y 0 - tick k) • kick c k) (y 0) := by
  filter_upwards [v.play k z hz, near_diff c.s z, near_diff c.s' z] with y hp h h'
  exact (h.hasDerivAt.sub h'.hasDerivAt).congr_deriv hp.1

omit [Ctrl] in
lemma bump_bound (n : ℕ) :
    ∃ C : ℝ, ∀ (k : ℕ) (z : V 4), z 0 ∈ Icc (tick k) (tick k+32) → ∀ m : V 4,
      jnorm n (fun y => bump (y 0 - tick k) • m) z ≤ ‖m‖ * C := by
  have hc : ContDiff ℝ n bump := bump_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 32)).bddAbove_image
    hc.continuous_jnorm.continuousOn
  refine ⟨C, fun k z hz m => ?_⟩
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hL : ‖L‖ ≤ 1 :=
    L.opNorm_le_bound zero_le_one fun v => (norm_le_pi_norm v 0).trans_eq (one_mul _).symm
  simp only [sub_eq_add_neg]
  refine (jnorm_smul_const (hc.contDiffAt.comp z (L.contDiff.contDiffAt.add
    (contDiffAt_const (c := -tick k)))) m).trans ?_
  refine mul_le_mul_of_nonneg_left
    ((jnorm_affine_le hL hc.contDiffAt).trans (hC (mem_image_of_mem _ ?_))) (norm_nonneg _)
  change z 0 + -tick k ∈ Icc 0 32
  exact ⟨sub_nonneg.mpr hz.1, sub_le_iff_le_add'.mpr hz.2⟩

omit [Ctrl] in
lemma pd_time {f : ℝ → V 4} {y : V 4} {m : V 4} (h : HasDerivAt f m (y 0)) (i : Fin 4) :
    pd i (fun z => f (z 0)) y = if 0 = i then m else 0 := by
  have hd : DifferentiableAt ℝ (fun z => z 0) y := by fun_prop
  rw [pd_fun_comp h.differentiableAt hd, pd_proj]
  split
  · exact h.deriv
  · exact map_zero _

lemma slab_deriv (v : c.Feedback) (z : ∀ [UIdx], c.d.zone.Loc) (k : Hy ℕ)
    (hz : Ev (z.val 0 ∈ Icc (tick k) (tick k+32))) (n : ℕ) (i : Fin 4) {r : Hy ℝ}
    (hk : ‖kick c k‖ ≲{θ} r) :
    Jet.PCap z n θ (c.err.p.P i) r := by
  apply (Jet.pcap_iff_jnorm (.of_forall ((qrep c).P i))).mpr
  by_cases hi : 0 = i
  · obtain ⟨C,hC⟩ := bump_bound n
    refine Rel.pre (.of_at C ?_) hk
    filter_upwards [hz] with j hz
    rw [abs_of_nonneg (jnorm_nonneg ..), abs_of_nonneg (norm_nonneg _), mul_comm]
    exact (jnorm_congr ((germ v z k hz).mono fun _ h =>
      (pd_time h i).trans (ite_eq_left hi))).trans_le (hC _ _ hz _)
  · refine Rel.pre (.of_ev_eq ?_) Rel.zero
    filter_upwards [hz] with j hz
    exact (jnorm_congr ((germ v z k hz).mono fun _ h =>
      (pd_time h i).trans (ite_eq_right hi))).trans jnorm_zero_fun

/-! ## Value estimate -/

lemma excursion (v : c.Feedback) :
    ∃ C : ℝ, ∀ [UIdx] (s : ℝ), s ∈ Icc 0 c.d.top →
      ‖q c s‖ ≤ C * ∑ k ∈ Finset.range (current s + 1), ‖kick c k‖ := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 32)).bddAbove_image
    ramp_cd.continuous.norm.continuousOn
  obtain ⟨y,hy⟩ := belt_nonempty (by norm_num : (0:ℝ) ≤ 0.01)
  refine ⟨C, ?_⟩
  intro i s hs
  have step (k : ℕ) (u : ℝ) (hl : tick k ≤ u) (hu : u ≤ tick k + 32) (ht : u ≤ c.d.top) :
      ‖q c u‖ ≤ ‖q c (tick k)‖ + C * ‖kick c k‖ := by
    have he : q c u = q c (tick k) + ramp (u - tick k) • kick c k := by
      refine step_eq hl fun r hr => ?_
      have hr' : r ∈ Icc 0 c.d.top := ⟨(tick_nonneg k).trans hr.1, hr.2.trans ht⟩
      let z : c.d.zone.Loc := ⟨_, c.d.good.belt_dom hr' hy⟩
      have hz : z.val 0 = r := tx_zero r y
      rw [← hz]
      exact (germ v z k (by rw [hz]; exact ⟨hr.1, hr.2.trans hu⟩)).self_of_nhds
    rw [he]
    refine (norm_add_le ..).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ ?_)) (norm_nonneg _)
    exact ⟨sub_nonneg.mpr hl, sub_le_iff_le_add'.mpr hu⟩
  have ticks (n : ℕ) (hn : tick n ≤ c.d.top) :
      ‖q c (tick n)‖ ≤ C * ∑ k ∈ Finset.range n, ‖kick c k‖ := by
    induction n with
    | zero =>
      have h0 : q c 0 = 0 := sub_eq_zero.mpr c.same
      rw [tick_zero, h0, norm_zero, Finset.sum_range_zero, mul_zero]
    | succ n ih =>
      have h := tick_mono (Nat.le_succ n)
      rw [Finset.sum_range_succ, mul_add]
      exact (step _ _ h (tick_succ _).le hn).trans (add_le_add (ih (h.trans hn)) le_rfl)
  rw [Finset.sum_range_succ, mul_add]
  have h := period_current hs.1
  exact (step _ _ h.1 h.2 hs.2).trans (add_le_add (ticks _ (h.1.trans hs.2)) le_rfl)

lemma total [CtrlLow] (h : c.err.Low c.N c.ε θ t)
    (z : ∀ [UIdx], c.d.zone.Loc) (hz : Ev (z.val 0 ≤ t.val)) :
    (∑ k ∈ Finset.range (current (z.val 0)+1), ‖kick c k‖) ≲{θ} c.ε := by
  suffices (∑ k ∈ Finset.range (current (z.val 0)+1), |‖kick c k‖|) ≲{θ} c.ε from
    (by simpa only [abs_norm] using this)
  apply sum_of_often (f := fun k => ‖kick c k‖)
  majorize [often_kick h, Level.often 3 (by rw [Level.expo_three]; norm_num)] with k A hk hw
  intro hm
  have ht : Ev (tick k ≤ t.val) := by
    filter_upwards [hz,hm] with i hz hm
    exact (tick_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hm))).trans
      ((tick_current_le z.property.1.1).trans hz)
  refine (hk ht).trans ?_
  simp only [div_eq_mul_inv, pow_two, ← mul_assoc]
  exact Bound.mul .rfl (hw _ (.of_forall le_rfl))

public theorem paramAPI [CtrlLow] : ParamAPI where
  param c v _ _ h := by
    constructor
    · intro z hz
      obtain ⟨C,hC⟩ := excursion v
      refine Rel.pre (.of_at C (.of_forall ?_)) (total h z hz)
      intro j
      rw [abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), ← (qrep c).eq z]
      exact hC _ z.property.1
    · refine Major.mono (often_kick h) fun k A hk z hz n i => ?_
      have hs : Ev (z.val 0 ∈ Icc (tick k) (tick k+32)) :=
        hz.mono fun hz => ⟨hz.1, (mem_slab.mp hz).2.1⟩
      refine slab_deriv v z k hs n i ((hk (hz.mono fun hz =>
        hz.1.trans (slab_subset hz).2)).trans ?_)
      simp only [div_eq_mul_inv]
      exact Bound.mul .rfl (Level.weight_tick _ hs).inv.1

end Kerr.Gauge
end

public section
namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Kerr.Gauge.paramAPI
end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
