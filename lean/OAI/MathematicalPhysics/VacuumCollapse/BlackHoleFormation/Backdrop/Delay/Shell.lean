module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Thread.ThreadTime
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.PlusSchwarz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ConstraintRadial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The fixed exterior shell

Once separated from both horizon and infinity, a signal can reach any
sufficiently late target, even behind the horizon. Indeed one can move
arbitrarily slowly within a static shell; and any target may be pulled
back to the shell along a uniformly timelike threading. We make the
connection argument by compactness in the Schwarzschild limit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.RealArith

open Kerr Optics _root_.Set _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

def Shuttle (d : Backdrop) (δ L : ℝ) : Prop :=
  ∀ P ∈ screen, ∀ Q ∈ screen, δ ≤ x P → δ ≤ d.h.gap P → L ≤ Q 0 - P 0 →
    d.cyl.Chron P Q

section

private def annulus : Set (V 3) := rad ⁻¹' Ioo (3/2) 2

private lemma ann {z : V 4} :
    sp z ∈ annulus ↔ 0 < x z ∧ x z < 1/2 := by
  rw [annulus, mem_preimage, ← two_sub_x, mem_Ioo]
  constructor <;> intro h <;> constructor <;> rarith [h]

private lemma ann_mem {z : V 4} (ht : 0 ≤ z 0) (hs : sp z ∈ annulus) :
    z ∈ screen :=
  ⟨ht, (ann.mp hs).1.le, (ann.mp hs).2.le.trans (by norm_num [wallX])⟩

variable {ι : Type} {u : Ultrafilter ι} {C : ℝ} {d : ι → Backdrop}

/-- Spatial pairs linkable as soon as the time difference tends to infinity. -/
private def Reach (u : Ultrafilter ι) (d : ι → Backdrop) (p q : V 3) : Prop :=
  ∀ ⦃P Q : ι → V 4⦄, (∀ᶠ i in u, 0 ≤ P i 0) →
    Tendsto (fun i => sp (P i)) u (𝓝 p) → Tendsto (fun i => sp (Q i)) u (𝓝 q) →
    Tendsto (fun i => Q i 0 - P i 0) u atTop →
    ∀ᶠ i in u, (d i).cyl.Chron (P i) (Q i)

private lemma tan_lim {p q : V 3} {P Q : ι → V 4}
    (tp : Tendsto (fun i => sp (P i)) u (𝓝 p))
    (tq : Tendsto (fun i => sp (Q i)) u (𝓝 q))
    (tt : Tendsto (fun i => Q i 0 - P i 0) u atTop) :
    Tendsto (fun i => (Q i 0 - P i 0)⁻¹ • (Q i - P i)) u (𝓝 (tx 1 0)) := by
  have ts := tt.inv_tendsto_atTop.smul (tq.sub tp)
  rw [zero_smul] at ts
  have c : Continuous (tx 1 : V 3 → V 4) := continuous_const.tx continuous_id
  refine ((c.tendsto _).comp ts).congr' ?_
  filter_upwards [tt.eventually (eventually_gt_atTop 0)] with i hi
  symm
  rw [← tx_sp ((Q i 0 - P i 0)⁻¹ • (Q i - P i)), Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    inv_mul_cancel₀ hi.ne', sp_smul, sp_sub]
  rfl

private lemma cone_safe (r : Ready C) (hd : Tendsto d u general)
    {S : Set (V 3)} (hc : IsClosed S) (hs : S ⊆ annulus)
    {P Q : ι → V 4}
    (tt : Tendsto (fun i => Q i 0 - P i 0) u atTop)
    (tv : Tendsto (fun i => (Q i 0 - P i 0)⁻¹ • (Q i - P i)) u (𝓝 (tx 1 0))) :
    ∀ᶠ i in u, ∀ z : V 4, 0 ≤ z 0 → sp z ∈ S → (d i).cyl.lor.time z (Q i - P i) := by
  refine ev_all fun z => Ultrafilter.eventually_imp.mpr fun ht =>
    Ultrafilter.eventually_imp.mpr fun hz => ?_
  obtain ⟨Z, s⟩ := r.spot hd ((ht.and hz).mono fun _ h => ann_mem h.1 (hs h.2))
  obtain ⟨l, h⟩ := ann.mp (hs (hc.mem_of_tendsto s.sp_lim hz))
  filter_upwards [(s.g_lim.bil tv tv).eventually (gt_mem_nhds (Model.schwarz_static l h).1),
    tt.eventually (eventually_gt_atTop 0)] with i hi ti
  rw [bil_smul_smul] at hi
  refine ⟨?_, ti⟩
  exact neg_of_mul_neg_right hi (sq_nonneg _)

variable [Lor.PathTheory] {p q : V 3}

private lemma reach_local (r : Ready C) (hd : Tendsto d u general) (hp : p ∈ annulus) :
    ∀ᶠ q in 𝓝 p, Reach u d p q ∧ Reach u d q p := by
  obtain ⟨ε, hε, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_Ioo.preimage continuous_rad).mem_nhds hp)
  let S := Metric.closedBall p ε
  have all {a b} (ha : S ∈ 𝓝 a) (hb : S ∈ 𝓝 b) : Reach u d a b := by
    intro P Q ht tp tq tt
    have safe := cone_safe r hd Metric.isClosed_closedBall sub tt (tan_lim tp tq tt)
    filter_upwards [safe, tt.eventually (eventually_ge_atTop 0), ht, tp ha, tq hb]
      with i hcone hpq hpi aS bS
    have hqi : 0 ≤ Q i 0 := hpi.trans (sub_nonneg.mp hpq)
    have seg : segment ℝ (P i) (Q i) ⊆ {z : V 4 | 0 ≤ z 0 ∧ sp z ∈ S} := by
      rintro _ ⟨α, β, hα, hβ, e, rfl⟩
      refine ⟨add_nonneg (mul_nonneg hα hpi) (mul_nonneg hβ hqi), ?_⟩
      rw [sp_add, sp_smul, sp_smul]
      exact convex_closedBall p ε aS bS hα hβ e
    exact Lor.Chron.of_segment (fun _ hz => ann_mem (seg hz).1 (sub (seg hz).2))
      (fun _ hz => hcone _ (seg hz).1 (seg hz).2)
  have h := Metric.closedBall_mem_nhds p hε
  filter_upwards [eventually_eventually_nhds.mpr h] with q hq
  exact ⟨all h hq, all hq h⟩

private lemma reach_trans {a} (hp : Reach u d p a) (hq : Reach u d a q) :
    Reach u d p q := by
  intro P Q ht tp tq tt
  let R (i : ι) := tx ((P i 0 + Q i 0)/2) a
  have tr : Tendsto (fun i => sp (R i)) u (𝓝 a) :=
    tendsto_const_nhds.congr fun _ => (sp_tx ..).symm
  have hr : ∀ᶠ i in u, 0 ≤ R i 0 := by
    filter_upwards [ht, tt.eventually (eventually_ge_atTop 0)] with i hi hi'
    unfold R
    rw [tx_zero]
    rarith [hi, hi']
  have half := tt.atTop_div_const zero_lt_two
  have l := hp ht tp tr (half.congr fun i => by simp only [R, tx_zero]; rarith)
  have r := hq hr tr tq (half.congr fun i => by simp only [R, tx_zero]; rarith)
  filter_upwards [l, r] with i x y
  exact Lor.Chron.trans x y

private lemma reach (r : Ready C) (hd : Tendsto d u general)
    (hp : p ∈ annulus) (hq : q ∈ annulus) : Reach u d p q := by
  classical
  have hf : ContinuousOn (fun x => decide (Reach u d p x)) annulus := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [reach_local r hd hx] with y hy
    have e : Reach u d p x ↔ Reach u d p y :=
      ⟨fun h => reach_trans h hy.1, fun h => reach_trans h hy.2⟩
    simp only [e]
  have hc : IsPreconnected annulus := isPreconnected_Ioo.preimage_rad (by decide)
  apply of_decide_eq_true
  rw [hc.constant hf hq hp]
  exact decide_eq_true (reach_local r hd hp).self_of_nhds.1

end

/-! ## Back up the target -/

open Kerr.Thread

private lemma thread {ι : Type} {u : Ultrafilter ι} {C : ℝ} {d : ι → Backdrop}
    (r : Ready C) (hd : Tendsto d u general) :
    ∀ᶠ i in u, ∀ z ∈ screen, (d i).cyl.lor.time z (X z) := by
  refine ev_all fun z => Ultrafilter.eventually_imp.mpr fun hz => ?_
  obtain ⟨Z, s⟩ := r.spot hd hz
  have t := spatial_limit s.sp_lim (contDiffAt_X (n := 1) s.lt).continuousAt X_stationary
  have neg := Thread.timelike (le_trans (by norm_num) s.mem.2.1)
    (s.mem.2.2.trans (by norm_num [wallX]))
  filter_upwards [(s.g_lim.bil t t).eventually (gt_mem_nhds neg)] with i hi
  exact ⟨hi, zero_lt_one⟩

variable [Lor.PathTheory]

private lemma backtrack {d : Backdrop} (h : ∀ z ∈ screen, d.cyl.lor.time z (X z))
    {Q : V 4} (hq : Q ∈ screen) (ht : 32 ≤ Q 0) :
    d.cyl.Chron (flow (-32) Q) Q ∧ x (flow (-32) Q) ∈ Icc (1/5) (3/10) := by
  have hv := xlt hq
  have b : (-32:ℝ) < 0 := by rarith
  have mem {s} (hs : s ∈ Icc (-32:ℝ) 0) : flow s Q ∈ screen := by
    have quarter : (1/4:ℝ) ∈ Icc 0 wallX := ⟨by rarith, by norm_num [wallX]⟩
    exact ⟨by rw [flow_time]; rarith [ht, hs.1],
      x_flow_mem (convex_Icc ..) quarter hv hq.2 hs.2⟩
  constructor
  · suffices d.cyl.Chron (flow (-32) Q) (flow 0 Q) from by rwa [flow_zero] at this
    refine Lor.Chron.of_deriv (q := fun s => flow s Q) b
      (fun _ _ => contDiffAt_flow contDiffAt_id contDiffAt_const hv)
      (fun _ hs => mem hs) ?_
    intro s hs
    rw [(hasDerivAt_flow hv (shift_lt hv hs.2)).deriv]
    exact h _ (mem hs)
  · rw [x_flow_of_nonpos hv b.le]
    have bd : x Q ∈ Icc (-1) 2 := ⟨le_trans (by rarith) hq.2.1, hv.le⟩
    constructor <;> rarith [abs_lt.mp (shift_close bd le_rfl)]

private lemma connect {ι : Type} {u : Ultrafilter ι} {C δ : ℝ} {d : ι → Backdrop} {P Q : ι → V 4}
    (r : Ready C) (hδ : 0 < δ) (hd : Tendsto d u general)
    (hp : ∀ᶠ i in u, P i ∈ screen) (hq : ∀ᶠ i in u, Q i ∈ screen)
    (hx : ∀ᶠ i in u, δ ≤ x (P i)) (hg : ∀ᶠ i in u, δ ≤ (d i).h.gap (P i))
    (tt : Tendsto (fun i => Q i 0 - P i 0) u atTop) :
    ∀ᶠ i in u, (d i).cyl.Chron (P i) (Q i) := by
  obtain ⟨Z, s⟩ := r.spot hd hp
  have ha : sp Z ∈ annulus := ann.mpr ⟨hδ.trans_le (ge_of_tendsto s.x_lim hx),
    sub_pos.mp (hδ.trans_le (ge_of_tendsto s.gap_lim hg))⟩

  let R i := flow (-32) (Q i)
  have h : ∀ᶠ i in u, (d i).cyl.Chron (R i) (Q i) ∧ x (R i) ∈ Icc (1/5) (3/10) := by
    filter_upwards [hp, hq, thread r hd, tt.eventually (eventually_ge_atTop 32)]
      with i pi qi hi ti
    exact backtrack hi qi (by rarith [ti, pi.1])
  obtain ⟨Y, t⟩ := r.spot hd (z := R) (h.mono fun _ hi => hi.1.left_mem)
  have hb : sp Y ∈ annulus := by
    obtain ⟨l, b⟩ := isClosed_Icc.mem_of_tendsto t.x_lim (h.mono fun _ hi => hi.2)
    exact ann.mpr ⟨by rarith [l], by rarith [b]⟩
  have sep : Tendsto (fun i => R i 0 - P i 0) u atTop :=
    (tendsto_atTop_add_const_right _ (-32) tt).congr fun i => by
      simp only [R, flow_time]
      rarith
  filter_upwards [h, reach r hd ha hb (hp.mono fun _ hi => hi.1) s.sp_lim t.sp_lim sep]
    with i hi hc
  exact Lor.Chron.trans hc hi.1

lemma Ready.shuttle {C δ : ℝ} (r : Ready C) (hδ : 0 < δ) :
    ∃ L > 0, ∀ᶠ d in general, Shuttle d δ L :=
  bd_ultra fun _ ht hd => ev_all fun _ => Ultrafilter.eventually_imp.mpr fun hp =>
    ev_all fun _ => Ultrafilter.eventually_imp.mpr fun hq =>
      Ultrafilter.eventually_imp.mpr fun hx => Ultrafilter.eventually_imp.mpr fun hg =>
        Ultrafilter.eventually_imp.mpr fun h =>
          connect r hδ hd hp hq hx hg (tendsto_atTop_mono' _ h ht)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.Delay
