module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Recolor.Spec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Model.Solution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Speed
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Secant
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Outer.Secant
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Stabilize
import OAI.MathematicalPhysics.VacuumCollapse.VIKerrBnormLimit
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.VacuumLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Stability assuming gauge preparation and raw-field solver

Combines `Recolor.PreparationAPI` and `Outer.GermAPI` to prove
`FlowAPI`. We commit early to an operator on fields, proving
Lipschitz estimates simultaneously with settling. Metric estimates
and majorants for reading the solver are in `Stabilize.Pointwise`
and `Stabilize.Late`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped Extensions.Matrix

/-!
## The metric patch

Return a single metric field on the final cylinder. Change source at
time 0.005 from prepared slab to raw-field solver, using their
germ agreement. The parameter path, constant before handoff, needs
no matching (it starts out constant on the solver side too).
-/

section
namespace Stabilize

open Filter Set
open scoped Topology ContDiff

open SmoothBranching.CEFE
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Elementwise

open Outer Recolor

/-- Keep two path derivatives uniformly bounded for taking limits. -/
structure Strong (k : ℕ) (p : V 4) (g : Field) (m : Motion) (ε : ℝ) : Prop
    extends Settles k p g m ε where
  cd : ContDiff ℝ 2 m.path
  bound : ∀ t, jnorm 2 m.path t ≤ 1

structure Patch where
  o : Output
  h : Hist

theorem exists_radial (t : ℝ) : ∃ z : V 4, z 0 = t ∧ x z = 1/4 :=
  ⟨polar t (1/4) (Pi.single 0 1), rfl,
   x_polar t (by norm_num) (by simp [rad])⟩

variable {k : ℕ} {p z : V 4} {g : Field} {C r b : ℝ}

namespace Patch

abbrev back (z : V 4) := z + tx (-0.005) 0

def field (P : Patch) (z : V 4) : Mat 4 4 :=
  if z 0 ≤ 0.005 then P.o.g z else late P.h (back z)

def path (P : Patch) (t : ℝ) : V 4 :=
  if t ≤ 0.005 then P.h.p 0 else P.h.p (t + -0.005)

structure Valid (k : ℕ) (p : V 4) (g : Field) (P : Patch) (r b : ℝ) : Prop where
  hp : ‖p‖ ≤ r
  nonneg : 0 ≤ b
  small : b ≤ r
  good : Good p g P.o
  metric : ∀ z ∈ early, bnorm2 k 0.5 (P.o.g - Model.g p) z ≤ b
  solves : Solves p P.o.u P.h
  est : Estimate full (k+1) P.h.errA (perr P.h) b

variable {P : Patch}

theorem open_early : IsOpen early :=
  (isOpen_Ioo.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)

theorem mem_early (hz : z ∈ Cylinder) (ht : z 0 ≤ 0.005) : z ∈ early :=
  ⟨⟨hz.1, ht.trans_lt (by norm_num)⟩, hz.2.1, hz.2.2.trans (by norm_num)⟩

theorem x_one (hz : z ∈ Cylinder) : x z ∈ Ioc 0 1 :=
  ⟨hz.2.1, hz.2.2.le.trans (by norm_num)⟩

theorem back_full (hz : z ∈ Cylinder) (ht : 0.005 ≤ z 0) : back z ∈ full := by
  refine ⟨sub_nonneg.mpr ht, ?_⟩
  rw [back, x_add_time]
  exact ⟨hz.2.1, hz.2.2.le.trans (by norm_num)⟩

theorem field_late (P : Patch) (ht : 0.005 < z 0) :
    P.field =ᶠ[𝓝 z] fun y => late P.h (back y) := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (lt_mem_nhds ht)] with _ hy
  exact ite_eq_right hy.not_ge

theorem diff_late (P : Patch) (ht : 0.005 < z 0) (v : V 4) :
    P.field - Model.g v =ᶠ[𝓝 z] fun y => (late P.h - Model.g v) (back y) :=
  (P.field_late ht).sub (Eventually.of_forall fun _ => (g_shift ..).symm)

def cost (C : ℝ) := max 2 Envelope.factor * C

theorem le_cost (h : 1 ≤ C) : C ≤ cost C :=
  le_mul_of_one_le_left (zero_le_one.trans h)
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left ..))

namespace Valid

variable (v : Valid k p g P r b)
include v

theorem agree : ∀ z ∈ Cylinder, z 0 < 0.001 → P.field z = g z := by
  intro z hz h
  have ht : z 0 ≤ 0.005 := h.le.trans (by norm_num)
  exact (ite_eq_left ht).trans (v.good.eq z (mem_early hz ht) h)

theorem field_early (hz : z ∈ Cylinder) (ht : z 0 ≤ 0.005) :
    P.field =ᶠ[𝓝 z] P.o.g := by
  rcases ht.lt_or_eq with h|h
  · filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact ite_eq_left hy.le
  have hbase : back z ∈ base :=
    ⟨show z 0 + -0.005 = 0 by rw [h, add_neg_cancel], (back_full hz h.ge).2⟩
  have hc : ContinuousAt back z := continuousAt_id.add continuousAt_const
  filter_upwards [hc.eventually (v.good.seam _ hbase), hc.eventually (v.solves.eq _ hbase)]
    with y hy hm
  rw [field]
  split
  · rfl
  · change (P.h.u (back y)).metric = _
    rw [hm, hy, back, add_assoc, ← tx_add, neg_add_cancel, add_zero,
      tx_zero_zero, add_zero]

variable (R : Rates k C r)
include R

theorem late_of (hz : z ∈ full) {τ : ℝ}
    (d : At k z P.h.errA (perr P.h) b τ) :
    Late k p P.o.u P.h z b τ :=
  ⟨hz, v.hp.trans R.small, v.small.trans R.small, v.solves, d⟩

theorem exists_late (hz : z ∈ full) : ∃ τ, Late k p P.o.u P.h z b τ := by
  obtain ⟨_, d⟩ := At.exists_at v.est v.nonneg hz
  exact ⟨_, v.late_of R hz d⟩

theorem pair {P' : Patch} {g' : Field} {b' d : ℝ}
    (v' : Valid k p g' P' r b')
    (hm : ∀ z ∈ early, bnorm2 k 0.5 (P.o.g - P'.o.g) z ≤ d)
    (est : Estimate full (k+1) (P.h.errA - P'.h.errA) (perr P.h - perr P'.h) d)
    (hd : 0 ≤ d) :
    OutClose k P.field P'.field (cost C * d) := by
  intro z hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_cost R.one) hd)
  rcases le_or_gt (z 0) 0.005 with ht|ht
  · rw [bnorm2_congr ((v.field_early hz ht).sub (v'.field_early hz ht))]
    refine (bnorm2_antitone (x_one hz) (by norm_num : (0.5:ℝ) ≤ 0.875)).trans ?_
    exact (hm z (mem_early hz ht)).trans (le_mul_of_one_le_left hd R.one)
  · have hf := back_full hz ht.le
    obtain ⟨_, l⟩ := v.exists_late R hf
    obtain ⟨_, l'⟩ := v'.exists_late R hf
    have he : P.field - P'.field =ᶠ[𝓝 z] fun y => (late P.h - late P'.h) (back y) :=
      (P.field_late ht).sub (P'.field_late ht)
    rw [bnorm2_congr he, bnorm2_add_time]
    exact l.pair R l' est hd

end Valid

structure Geo (k : ℕ) (p : V 4) (P : Patch) (B : ℝ) (E : ℝ → ℝ) (z : V 4) : Prop where
  vacuum : VacuumAt ∞ P.field z
  close : bnorm2 k 0.875 (P.field - Model.g p) z ≤ B
  two : bnorm2 k 0.875 (P.field - Model.g (P.path (z 0))) z ≤ B * decay (z 0)
  conormal : bnorm k (P.field - Model.g (P.path (z 0))) z ≤ E (z 0)
  inward : |speedX P.field z - speedX (Model.g (P.path (z 0))) z| ≤ x z * E (z 0)

theorem delay {s t : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (h : |t-s| ≤ 1) :
    C * (b * decay s) ≤ cost C * b * decay t := by
  have hd := (decay_compare h).trans (mul_le_mul_of_nonneg_right
    (le_max_left 2 Envelope.factor) (decay_pos _).le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hb) hC).trans ?_
  unfold cost
  exact le_of_eq (by ring)

namespace Valid

variable (v : Valid k p g P r b) (R : Rates k C r) {E : ℝ → ℝ}
include v R

theorem geo_early (hz : z ∈ Cylinder) (ht : z 0 ≤ 0.005)
    (maj : ∀ t, |t| ≤ 1 → C*b ≤ E t) :
    Geo k p P (cost C * b) E z := by
  have ha : |z 0| ≤ 1 := abs_le.mpr
    ⟨le_trans (by norm_num) hz.1.le, ht.trans (by norm_num)⟩
  have hp : P.path (z 0) = p := (ite_eq_left ht).trans (v.solves.start 0 (by simp))
  have he := mem_early hz ht
  have eq := v.field_early hz ht
  have vac := vacuum_iff.mp v.good.vac z he
  have m : bnorm2 k 0.875 (P.field - Model.g p) z ≤ C*b := by
    rw [bnorm2_congr (eq.sub (EventuallyEq.refl _ (Model.g p)))]
    refine le_trans (bnorm2_antitone (x_one hz) (by norm_num : (0.5:ℝ) ≤ 0.875)) ?_
    exact (v.metric z he).trans (le_mul_of_one_le_left v.nonneg R.one)
  refine ⟨vac.congr eq, m.trans (mul_le_mul_of_nonneg_right (le_cost R.one) v.nonneg),
    ?_, ?_, ?_⟩
  · rw [hp]
    refine m.trans ?_
    simpa [decay] using delay (zero_le_one.trans R.one) v.nonneg
      (show |z 0 - 0| ≤ 1 by simpa)
  · rw [hp]
    exact (bnorm_le_bnorm2.trans m).trans (maj _ ha)
  · rw [hp, speed_congr eq.self_of_nhds]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (maj _ ha) hz.2.1.le)
    exact R.early (mem_rangeP_small (v.hp.trans R.small)) (abs_le.mp ha)
      ⟨hz.2.1, hz.2.2.le.trans (by norm_num)⟩ vac
      (Eventually.mono (open_early.mem_nhds he) (fun _ hy => v.good.vac.symm _ hy))
      ((bnorm2_mono (Nat.zero_le k)).trans (v.metric z he)) v.small

theorem geo_late [ReadAPI] (hz : z ∈ Cylinder) (ht : 0.005 < z 0)
    {τ : ℝ} (l : Late k p P.o.u P.h (back z) b τ) (maj : C*τ ≤ E (z 0)) :
    Geo k p P (cost C * b) E z := by
  have hp : P.path (z 0) = P.h.p (back z 0) := ite_eq_right ht.not_ge
  refine ⟨l.vacuum.shift.congr (P.field_late ht), ?_, ?_, ?_, ?_⟩
  · rw [bnorm2_congr (P.diff_late ht _), bnorm2_add_time]
    exact (l.close R).trans (mul_le_mul_of_nonneg_right (le_cost R.one) v.nonneg)
  · rw [hp, bnorm2_congr (P.diff_late ht _), bnorm2_add_time]
    exact (l.two R).trans (delay (zero_le_one.trans R.one) v.nonneg
      (by norm_num [back, tx_zero]))
  · rw [hp, bnorm_congr (P.diff_late ht _), bnorm_add_time]
    exact (l.conormal R).trans maj
  · have hx : x z < 2 := hz.2.2.trans (by norm_num)
    have hs q : speedX (Model.g q) z = speedX (Model.g q) (back z) :=
      (speed_congr (g_shift q z (-0.005)).symm).trans (speed_shift hx _)
    rw [hp, hs, speed_congr (g' := fun y => late P.h (back y))
      (P.field_late ht).self_of_nhds, speed_shift hx]
    refine (l.inward R v.small).trans ?_
    rw [back, x_add_time]
    exact mul_le_mul_of_nonneg_left maj hz.2.1.le

theorem path_data (nn : ∀ t, 0 ≤ E t)
    (maj : ∀ z ∈ full, ∃ τ, Late k p P.o.u P.h z b τ ∧ C*τ ≤ E (z 0 + 0.005))
    (t : ℝ) :
    ContDiffAt ℝ 2 P.path t ∧ jnorm 2 P.path t ≤ 1 ∧
      ‖P.path t - p‖ ≤ b ∧ ‖deriv P.path t‖ ≤ E t := by
  rcases le_or_gt t 0.005 with h|h
  · have he : P.path =ᶠ[𝓝 t] fun _ => p := by
      filter_upwards [gt_mem_nhds (h.trans_lt (by norm_num : (0.005:ℝ) < 1))] with s hs
      rw [path]
      split
      · exact v.solves.start 0 (by simp)
      · rename_i h
        exact v.solves.start _ ⟨sub_nonneg.mpr (lt_of_not_ge h).le,
          le_trans (sub_le_self _ (by norm_num)) hs.le⟩
    rw [jnorm_congr he, jnorm_const, he.self_of_nhds, sub_self, norm_zero,
      he.deriv_eq, deriv_const, norm_zero]
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,
      (v.hp.trans R.small).trans (by norm_num), v.nonneg, nn t⟩
  obtain ⟨z, ht, hx⟩ := exists_radial (t + -0.005)
  obtain ⟨τ, l, m⟩ := maj z ⟨by rw [ht]; exact sub_nonneg.mpr h.le, by rw [hx]; constructor <;> norm_num⟩
  rw [ht, neg_add_cancel_right] at m
  have he : P.path =ᶠ[𝓝 t] fun s => P.h.p (s + -0.005) := by
    filter_upwards [lt_mem_nhds h] with _ hs
    exact ite_eq_right hs.not_ge
  rw [jnorm_congr he, he.deriv_eq, deriv_comp_add_const, jnorm_comp_add_right,
    show P.path t = P.h.p _ from he.self_of_nhds, ← ht]
  refine ⟨?_, (jnorm_mono (Nat.le_add_left 2 k)).trans l.jet.path.bound, l.near,
    l.rate.trans ((le_mul_of_one_le_left l.data.nonneg R.one).trans m)⟩
  apply ContDiffAt.congr_of_eventuallyEq _ he
  have cd : ContDiffAt ℝ 2 P.h.p (t + -0.005) := by
    rw [← ht]
    exact l.cd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  exact cd.comp t (contDiffAt_id.add contDiffAt_const)

theorem strong [ReadAPI] : ∃ m, Strong k p P.field m (cost C * b) := by
  have cn := zero_le_one.trans R.one
  obtain ⟨F, hF, early, after⟩ := At.exists_envelope v.est v.nonneg
  let E t := C * F t
  have hE : Envelope E (cost C * b) := by
    apply hF.scale cn
    rw [← mul_assoc, mul_comm C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) cn) v.nonneg
  have maj : ∀ z ∈ full, ∃ τ, Late k p P.o.u P.h z b τ ∧ C*τ ≤ E (z 0 + 0.005) := by
    intro z hz
    obtain ⟨_, d, m⟩ := after z hz
    exact ⟨_, v.late_of R hz d, mul_le_mul_of_nonneg_left m cn⟩
  have geo : ∀ z ∈ Cylinder, Geo k p P (cost C * b) E z := by
    intro z hz
    rcases le_or_gt (z 0) 0.005 with ht|ht
    · exact v.geo_early R hz ht (fun t h => mul_le_mul_of_nonneg_left (early t h) cn)
    · obtain ⟨τ, l, m⟩ := maj _ (back_full hz ht.le)
      change _ ≤ E (z 0 + -0.005 + 0.005) at m
      rw [neg_add_cancel_right] at m
      exact v.geo_late R hz ht l m
  have data := v.path_data R hE.nonneg maj
  have cd := contDiff_iff_contDiffAt.mpr (fun t => (data t).1)
  have sm := cd.of_le (by norm_num : (1:ℕ∞ω) ≤ 2)
  have near t := (data t).2.2.1.trans
    (le_mul_of_one_le_left v.nonneg (R.one.trans (le_cost R.one)))
  have rate t := (data t).2.2.2
  obtain ⟨q, tq, lim⟩ := hE.limit sm rate
  refine ⟨⟨P.path, q, E⟩, {
    vacuum := vacuum_iff.mpr ?_
    close := fun z hz => (geo z hz).close
    smooth := sm
    near := near
    final_near := le_of_tendsto' (tq.sub tendsto_const_nhds).norm near
    limit := lim
    rate := rate
    env_cont := hE.cont
    env_nonneg := hE.nonneg
    env_le := hE.bound
    env_slow := hE.slow
    env_integral := fun t ht => by simpa [decay] using hE.tail 0 t le_rfl ht
    conormal := fun z hz => (geo z hz).conormal
    two := fun z hz => (geo z hz).two
    inward := fun z hz => (geo z hz).inward
    cd := cd
    bound := fun t => (data t).2.1
  }⟩
  intro z hz
  have w := (geo z hz).vacuum
  exact ⟨w.cd.of_le (WithTop.coe_le_coe.mpr (show (k:ℕ∞)+2 ≤ ⊤ from le_top)), w.symm, w.ricci⟩

end Valid
end Patch

/-! ## Composition of the two solution operators -/

open SmoothBranching.Ultra

abbrev SmoothInput (n : ℕ) (p : V 4) (g : Field) (η : ℝ) := InputOK n η p g

def Agrees (g h : Field) : Prop := ∀ z ∈ Cylinder, z 0 < 0.001 → h z = g z

structure Operator (k n : ℕ) (p : V 4) (C δ : ℝ) (E : Field → Field) : Prop where
  one : ∀ {g η}, 0 < η → η ≤ δ → SmoothInput n p g η →
    Agrees g (E g) ∧ ∃ m, Strong k p (E g) m (C * η)
  pair : ∀ {g g' d}, SmoothInput n p g δ → SmoothInput n p g' δ →
    0 < d → InClose n g g' d → OutClose k (E g) (E g') (C * d)
  secant (θ : Quad) (g : Hy (Four → Field)) :
    Ev (∀ a, SmoothInput n p (g a) δ) →
    θ.Tame (InClose n) g → θ.Calm InSlab g →
    θ.Calm Cylinder (fun a => E (g a))

theorem in_mono {g' : Field} (h : InClose k g g' b) (le : b ≤ r) : InClose k g g' r :=
  fun z hz => (h z hz).trans le

theorem small_mono {u : V 4 → Raw} (h : Small k u b) (le : b ≤ r) :
    Small k u r where
  e z hz := (h.e z hz).trans le
  lam z hz := (h.lam z hz).trans le
  gam z hz := (h.gam z hz).trans le
  a z hz := (h.a z hz).trans le
  r z hz := (h.r z hz).trans le

theorem smooth_stage [ConformalAPI] [Model.Solution] [ReadAPI]
    [PreparationAPI] [GermAPI] (k : ℕ) :
    ∃ n C δ, k ≤ n ∧ 0 < C ∧ 0 < δ ∧
      ∀ p : V 4, ‖p‖ ≤ δ → ∃ E, Operator k n p C δ E := by
  obtain ⟨C, r, R⟩ := rates k
  obtain ⟨N, A, s, hN, hA, hs, outer⟩ := GermAPI.solve (k+1)
  obtain ⟨n, B, t, hn, hB, ht, prep⟩ := PreparationAPI.prepare N
  have hk : k ≤ N := (Nat.le_succ k).trans hN
  let D := max B (A*B)
  have hD : 0 < D := hB.trans_le (le_max_left ..)
  obtain ⟨δ, hδ, δr, δs, δt, δB, δD⟩ : ∃ δ, 0 < δ ∧ δ ≤ r ∧ δ ≤ s ∧ δ ≤ t ∧
      B*δ ≤ s ∧ D*δ ≤ r := by
    have := R.pos
    simp_rw [← le_div_iff₀' hB, ← le_div_iff₀' hD, ← le_min_iff]
    exact ⟨_, by positivity, le_rfl⟩
  have pc := zero_lt_one.trans_le (R.one.trans (Patch.le_cost R.one))
  refine ⟨n, Patch.cost C * D, δ, hk.trans hn, mul_pos pc hD, hδ, fun p hp => ?_⟩
  obtain ⟨solve, sprop⟩ := outer p (hp.trans δs)
  obtain ⟨make, pre⟩ := prep p (hp.trans δt)
  let P (g : Field) : Patch := ⟨make g, solve (make g).u⟩
  have metric {o o' : Output} {d : ℝ} (hd : 0 < d) (cl : Close N o o' (B*d)) :
      ∀ z ∈ early, bnorm2 k 0.5 (o.g - o'.g) z ≤ D*d :=
    fun z hz => (bnorm2_mono hk).trans ((cl.metric z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hd.le))
  have pad {d : ℝ} (hd : 0 < d) : B*d ≤ D*d/A := by
    rw [le_div_iff₀' hA, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) hd.le
  have valid {g η} (pos : 0 < η) (le : η ≤ δ) (inp : SmoothInput n p g η) :
      Patch.Valid k p g (P g) r (D*η) ∧ Small N ((make g).u - Model.raw p) s := by
    obtain ⟨good, cl⟩ := pre.single pos.le (le.trans δt) inp
    have sm := small_mono cl.germ ((mul_le_mul_of_nonneg_left le hB.le).trans δB)
    obtain ⟨sol, est⟩ := sprop.solves _ good.germ sm
    refine ⟨⟨hp.trans δr, by positivity, (mul_le_mul_of_nonneg_left le hD.le).trans δD,
      good, (metric pos cl : _), sol, ?_⟩, sm⟩
    rw [← mul_div_cancel₀ (D*η) hA.ne']
    exact est _ (by positivity) (small_mono cl.germ (pad pos))
  have grow {g} (i : SmoothInput n p g δ) : InputOK n t p g :=
    ⟨i.1, in_mono i.2 δt⟩
  refine ⟨fun g => (P g).field, ?_, ?_, ?_⟩
  · intro g η pos le inp
    rw [mul_assoc]
    have v := (valid pos le inp).1
    exact ⟨v.agree, v.strong R⟩
  · intro g g' d i j hd hgg
    rw [mul_assoc]
    obtain ⟨v, sm⟩ := valid hδ le_rfl i
    obtain ⟨v', sm'⟩ := valid hδ le_rfl j
    have cl := pre.pair (grow i) (grow j) hd.le hgg
    refine v.pair R v' (metric hd cl) ?_ (by positivity)
    rw [← mul_div_cancel₀ (D*d) hA.ne']
    exact sprop.lip _ _ v.good.germ v'.good.germ sm sm' _ (by positivity)
      (small_mono cl.germ (pad hd))
  · intro θ g inp tm calm
    obtain ⟨early, base⟩ := pre.secant θ g (inp.mono fun i a => grow (i a)) tm calm
    have germ : Ev (∀ a, Germ p (make (g a)).u ∧ Small N ((make (g a)).u - Model.raw p) s) :=
      inp.mono fun i a =>
        let hv := valid hδ le_rfl (i a)
        ⟨hv.1.good.germ, hv.2⟩
    have tame : θ.Tame (fun u v => Small N (u - v)) (fun a => (make (g a)).u) :=
      tm.map hB (inp.mono fun i a b _ hd h =>
        (pre.pair (grow (i a)) (grow (i b)) hd.le h).germ)
    have raw := sprop.secant θ _ germ tame base
    have cd : ContDiff ℝ 1 Raw.metric := cd_gram.comp leg.contDiff
    intro z hz
    simp only [Patch.field]
    by_cases ht : z 0 ≤ 0.005
    · simp only [ite_eq_left ht]
      exact early z (Patch.mem_early hz ht)
    simp only [ite_eq_right ht]
    exact (raw _ (Patch.back_full hz (le_of_not_ge ht))).post cd.contDiffAt

end Stabilize
end

/-!
## Settling estimates in a limit

For metrics converging locally in `C^(k+2)`, keep the same settling
estimates. Use an ultrafilter throughout to select all the witnesses
in a row.

* Path compactness: `C^2` bounds from the smooth construction.
* Envelope compactness: slow variation supplies equicontinuity.
* Metric invertibility in passing the vacuum equation to the limit
  uses smallness of the final error bound.

Then pass the Lipschitz solution operator to inputs approximable by
smooth vacuum fields. The Lipschitz estimate allows us first to use
completeness in uniform weighted jet norms for the metric limit. Thus
the final derivative count needs no further loss here.
-/

namespace Stabilize

open Filter Set
open scoped Topology ContDiff

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastCLM
open scoped Matrix Matrix.Norms.Elementwise
sb_fix_matrix
open scoped SmoothBranching.FastInstances.Elementwise

section Closed
open SmoothBranching.Extensions

variable {ι : Type} {k : ℕ} {p z : V 4}

def Slow (e : ℝ → ℝ) : Prop :=
  ∀ t s, e t ≤ Real.exp (0.001 * |t-s|) * e s

theorem slow_eval {l : Filter ι} {E : ι → ℝ → ℝ} {x : ι → ℝ} {t a : ℝ}
    (hs : ∀ i, Slow (E i)) (h : Tendsto (fun i => E i t) l (𝓝 a))
    (hx : Tendsto x l (𝓝 t)) :
    Tendsto (fun i => E i (x i)) l (𝓝 a) := by
  have he : Tendsto (fun i => Real.exp (0.001 * |x i - t|)) l (𝓝 1) := by
    simpa using ((hx.sub_const t).abs.const_mul 0.001).rexp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (div_one a ▸ h.div he one_ne_zero)
    (one_mul a ▸ he.mul h)
    _ (fun i => hs i _ _)
  intro i
  simp only [Pi.div_apply]
  rw [div_le_iff₀' (Real.exp_pos _), abs_sub_comm]
  exact hs i _ _

theorem Slow.cont {e : ℝ → ℝ} (h : Slow e) : Continuous e :=
  continuous_iff_continuousAt.mpr fun _ =>
    slow_eval (fun _ => h) tendsto_const_nhds tendsto_id

open intervalIntegral in
theorem slow_integral {l : Filter ι} {E : ι → ℝ → ℝ} {e : ℝ → ℝ}
    (hs : ∀ i, Slow (E i)) (se : Slow e)
    (h : ∀ x, Tendsto (fun i => E i x) l (𝓝 (e x))) (a b : ℝ) :
    Tendsto (fun i => ∫ s in a..b, E i s) l (𝓝 (∫ s in a..b, e s)) := by
  refine Metric.tendsto_nhds.mpr (fun ε he => ?_)
  obtain ⟨δ, hd, hd'⟩ := exists_between (show 0 < ε / (|b-a| + 1) by positivity)
  have u : ∀ᶠ i in l, ∀ x ∈ uIcc a b, ‖E i x - e x‖ ≤ δ :=
    isCompact_uIcc.eventually_all fun x _ =>
      ((slow_eval (fun p => hs p.1) ((h x).comp (f := Prod.fst) tendsto_fst) tendsto_snd).sub
        ((se.cont.tendsto x).comp tendsto_snd)).norm.eventually (ge_mem_nhds (by simpa))
  filter_upwards [u] with i hi
  rw [dist_eq_norm, ← integral_sub ((hs i).cont.intervalIntegrable ..)
    (se.cont.intervalIntegrable ..)]
  refine (norm_integral_le_of_norm_le_const (fun x hx => hi x (uIoc_subset_uIcc hx))).trans_lt ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_lt
    ((lt_div_iff₀ (by positivity)).mp hd')

variable {u : Ultrafilter ι} {G : ι → Field} {m : ι → Motion}
variable {A : ι → ℝ} {ε : ℝ}

structure Converges (u : Ultrafilter ι) (m : ι → Motion) (q : Motion) : Prop where
  path : ∀ t, TendsCAt 1 u (fun i => (m i).path) q.path t
  final : Tendsto (fun i => (m i).final) u (𝓝 q.final)
  env : ∀ t, Tendsto (fun i => (m i).env t) u (𝓝 (q.env t))

theorem compact_trajectory (h : ∀ i, Strong k p (G i) (m i) (A i))
    (ta : Tendsto A u (𝓝 ε)) : ∃ q, Converges u m q := by
  have fin : ∃ x, Tendsto (fun i => (m i).final) u (𝓝 x) := by
    obtain ⟨x, _, hx⟩ := (isCompact_closedBall p (ε+1)).ultrafilter_le_nhds
      (u.map (fun i => (m i).final)) (le_principal_iff.mpr (show
        ∀ᶠ i in (u : Filter ι), dist (m i).final p ≤ ε+1 from
        (ta.eventually (ge_mem_nhds (by linarith : ε < ε+1))).mono fun i hi =>
          (dist_eq_norm ..).le.trans ((h i).final_near.trans hi)))
    exact ⟨x, hx⟩
  have env (t : ℝ) : ∃ x, Tendsto (fun i => (m i).env t) u (𝓝 x) := by
    have ev : ∀ᶠ i in (u : Filter ι), (m i).env t ∈ Icc 0 (ε * decay t + 1) := by
      filter_upwards [(ta.mul_const (decay t)).eventually
        (ge_mem_nhds (lt_add_one _))] with i hi
      exact ⟨(h i).env_nonneg t, ((h i).env_le t).trans hi⟩
    obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := 0) (b := ε * decay t + 1)).ultrafilter_le_nhds
      (u.map (fun i => (m i).env t)) (le_principal_iff.mpr ev)
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ := fin
  choose e he using env
  refine ⟨⟨fun t => limUnder (u : Filter ι) (fun i => (m i).path t), x, e⟩, ?_, hx, he⟩
  intro t
  exact TendsCAt.ascoli (k := 1) (Eventually.of_forall fun z =>
    ⟨(h z.1).cd.contDiffAt, (h z.1).bound _⟩)

variable {g : Field} {l : Filter ι}

theorem tendsto_speed {n : ℕ∞ω} (t : TendsCAt n l G g z) (hd : (g z).det ≠ 0) :
    Tendsto (fun i => speedX (G i) z) l (𝓝 (speedX g z)) := by
  let f (a : Mat 4 4) := covX z ⬝ᵥ (a⁻¹ *ᵥ covX z)
  have cd : ContDiffAt ℝ 0 f (g z) :=
    contDiffAt_const.dotProduct
      ((contDiffAt_id.matrix_inv hd).matrix_mulVec contDiffAt_const)
  simp_rw [speed_covX]
  exact cd.continuousAt.tendsto.comp (t.tendsto_apply tendsto_const_nhds)

theorem cyl_x (hz : z ∈ Cylinder) : x z ∈ Icc 0 0.6 :=
  ⟨hz.2.1.le, hz.2.2.le.trans (by norm_num)⟩

theorem cyl_pos (hz : z ∈ Cylinder) : x z ∈ Ioo 0 2 :=
  ⟨hz.2.1, hz.2.2.trans (by norm_num)⟩

theorem out_limit [l.NeBot] {G' : ι → Field} {g' : Field}
    (t : TendsCOn (k+2) l G g Cylinder) (t' : TendsCOn (k+2) l G' g' Cylinder)
    (ta : Tendsto A l (𝓝 ε)) (h : ∀ i, OutClose k (G i) (G' i) (A i)) :
    OutClose k g g' ε :=
  fun z hz => le_of_tendsto_of_tendsto'
    (((t z hz).sub (t' z hz)).bnorm2 (cyl_pos hz) tendsto_const_nhds)
    ta (fun i => h i z hz)

theorem finite_le (k : ℕ) : (k:ℕ∞ω) + 2 ≤ ∞ :=
  WithTop.coe_le_coe.mpr (show (k:ℕ∞)+2 ≤ ⊤ from le_top)

theorem tends_model {v : ι → V 4} (tv : Tendsto v l (𝓝 p)) (hp : p ∈ rangeP) :
    TendsCOn (k+2) l (fun i => Model.g (v i)) (Model.g p) Cylinder :=
  fun _ hz => ((tendsCAt_const tv).prodMk tendsCAt_id).post
    ((Model.contDiffAt_g_joint (small hp) (band (cyl_x hz))).of_le (finite_le k))

structure Robust (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 1/400
  det : ∀ {p z}, p ∈ rangeP → z ∈ Cylinder →
    ∀ {a : Mat 4 4}, ‖a - Model.g p z‖ ≤ r → a.det ≠ 0

theorem robust : ∃ r, Robust r := by
  obtain ⟨r, hr, h⟩ := robust_det
  exact ⟨min (1/400) r, by positivity, min_le_left ..,
    fun hp hz _ ha => h hp (cyl_x hz) (ha.trans (min_le_right ..))⟩

theorem settles_limit {r : ℝ} (rr : Robust r) (hp : ‖p‖ ≤ r) (small : ε ≤ r)
    (h : ∀ i, Strong k p (G i) (m i) (A i))
    (tg : TendsCOn (k+2) u G g Cylinder) (ta : Tendsto A u (𝓝 ε)) :
    ∃ q, Settles k p g q ε := by
  obtain ⟨q, tq⟩ := compact_trajectory h ta
  have path t := (tq.path t).tendsto_apply tendsto_const_nhds
  have near t := le_of_tendsto_of_tendsto' ((path t).sub_const p).norm ta
    (fun i => (h i).near t)
  have pm := mem_rangeP_small (hp.trans rr.small)
  have qm t : q.path t ∈ rangeP := mem_rangeP.mpr
    ((norm_le_norm_sub_add _ p).trans ((add_le_add
      (((near t).trans small).trans rr.small) (hp.trans rr.small)).trans (by norm_num)))
  have tm t := tends_model (k := k) (path t) (qm t)
  have close := out_limit tg (tends_model tendsto_const_nhds pm) ta (fun i => (h i).close)
  have hd z (hz : z ∈ Cylinder) : (g z).det ≠ 0 :=
    rr.det pm hz ((norm_le_bnorm k (g - Model.g p) z).trans
      (bnorm_le_bnorm2.trans ((close z hz).trans small)))
  have slow : Slow q.env := fun t s =>
    le_of_tendsto_of_tendsto' (tq.env t) ((tq.env s).const_mul _)
      (fun i => (h i).env_slow t s)
  refine ⟨q, {
    vacuum := vacuum_iff.mpr ?_
    close := close
    smooth := contDiff_iff_contDiffAt.mpr fun t => (tq.path t).contDiffAt
    near := near
    final_near := le_of_tendsto_of_tendsto' (tq.final.sub_const p).norm ta
      (fun i => (h i).final_near)
    limit := fun t ht => le_of_tendsto_of_tendsto' ((path t).sub tq.final).norm
      (ta.mul_const _) (fun i => (h i).limit t ht)
    rate := ?_
    env_cont := slow.cont
    env_nonneg := fun t => ge_of_tendsto' (tq.env t) (fun i => (h i).env_nonneg t)
    env_le := fun t => le_of_tendsto_of_tendsto' (tq.env t) (ta.mul_const _)
      (fun i => (h i).env_le t)
    env_slow := slow
    env_integral := fun t ht => le_of_tendsto_of_tendsto'
      (slow_integral (fun i => (h i).env_slow) slow tq.env 0 t) ta
      (fun i => (h i).env_integral t ht)
    conormal := fun z hz => le_of_tendsto_of_tendsto'
      ((((tg z hz).sub (tm (z 0) z hz)).of_le le_self_add).bnorm (cyl_pos hz).2 tendsto_const_nhds)
      (tq.env _) (fun i => (h i).conormal z hz)
    two := fun z hz => le_of_tendsto_of_tendsto'
      (((tg z hz).sub (tm (z 0) z hz)).bnorm2 (cyl_pos hz) tendsto_const_nhds)
      (ta.mul_const _) (fun i => (h i).two z hz)
    inward := ?_
  }⟩
  · intro z hz
    obtain ⟨hs, hr⟩ := vacuum_limit (cyl_pos hz) (hd z hz)
      ((tg z hz).of_le le_add_self)
      (Eventually.of_forall fun i => (h i).vacuum.symm z hz)
      (Eventually.of_forall fun i => (h i).vacuum.ricci z hz)
    exact ⟨(tg z hz).contDiffAt, hs, hr⟩
  · intro t
    have td := ((tq.path t).fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds
    have c : Continuous (fun L : ℝ →L[ℝ] V 4 => L 1) :=
      continuous_id.clm_apply continuous_const
    exact le_of_tendsto_of_tendsto' ((c.tendsto _).comp td).norm
      (tq.env t) (fun i => (h i).rate t)
  · intro z hz
    have s := tendsto_speed (tg z hz) (hd z hz)
    have v := tendsto_speed (tm (z 0) z hz)
      (model_det (qm (z 0)) (band (cyl_x hz)))
    exact le_of_tendsto_of_tendsto' (s.sub v).abs ((tq.env _).const_mul _)
      (fun i => (h i).inward z hz)

end Closed

/-!
## Extending the solution operator

We choose approximants for each input, convergence parameter indexed
by naturals viewed with a nonprincipal ultrafilter. Thresholds have slack.
By smooth-stage Lipschitz and completeness, for each input choose a limit
metric and this gives the extension. To prove the secant claim at a point,
choose approximants to within the square of secant scale for both the
input and the limit metric at that point; approximate agreement to this
precision preserves smoothness of quadruples.
-/

variable {n : ℕ} {g g' : Field} {p : V 4} {d δ : ℝ}

theorem in_nonneg (h : InClose n g g' d) : 0 ≤ d := by
  obtain ⟨z, ht, hx⟩ := exists_radial 0
  exact (bnorm2_nonneg ..).trans (h z (by norm_num [InSlab, ht, hx]))

theorem input_mono (h : Input n p g d) (le : d ≤ δ) : Input n p g δ :=
  ⟨h.smooth, in_mono h.close le, h.approx⟩

open SmoothBranching.Ultra

lemma perturb {θ : Quad} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q r : Hy (Four → E)} (s : θ.Smooth q)
    (h : ∀ a, Ev (dist (q a) (r a) ≤ θ.ε^2)) : θ.Smooth r := by
  have t := θ.near_zero.tendsto
  refine .of_near (x := Quad.limit q) (v := θ.sec q false) ?_ ?_
  · exact fun a => (s.near a).tendsto.congr_dist
      (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (h a) (by simpa using t.pow 2))
  · intro i
    rw [s.sec_const false i]
    refine (s.secant i).tendsto.congr_dist (squeeze_zero'
      (Eventually.of_forall fun _ => dist_nonneg) ?_ (add_zero (0:ℝ) ▸ t.add t))
    filter_upwards [h (i, true), h (i, false), θ.pos] with _ h₁ h₂ hp
    rw [Quad.slope, Quad.slope, dist_smul₀, norm_inv, Real.norm_of_nonneg hp.le,
      inv_mul_le_iff₀ hp, mul_add, ← sq]
    exact (dist_sub_sub_le ..).trans (add_le_add h₁ h₂)

theorem extend_operator {k : ℕ} {C R r : ℝ} {E : Field → Field}
    (op : Operator k n p C R E)
    (rr : Robust r) (hp : ‖p‖ ≤ r)
    (hC : 0 < C) (hδ : 0 < δ) (gap : δ + δ ≤ R) (cost : C*δ ≤ r) :
    ∃ F, IsEvolution k n C δ p F := by
  let u : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨a, _, ha, ta⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let e i := min δ (a i)
  have ep i : 0 < e i := lt_min hδ (ha i)
  have te : Tendsto e u (𝓝 0) := by
    simpa [hδ.le] using (tendsto_const_nhds (x := δ)).min (ta.mono_left (Ultrafilter.of_le _))
  have app (g) (i) (h : Input n p g δ) := h.approx _ (ep i)
  choose! f vac cl using app
  let out g i := E (f g i)
  have x2 z (hz : z ∈ InSlab) : x z < 2 := hz.2.2.trans (by norm_num)
  have model z (hz : z ∈ InSlab) :=
    (Model.contDiffAt_g (small (mem_rangeP_small (hp.trans rr.small)))
      (band (z := z) ⟨hz.2.1.le, hz.2.2.le.trans (by norm_num)⟩)).of_le (finite_le n)
  have cd {g} (h : Input n p g δ) i z (hz : z ∈ InSlab) :=
    ((vac g i h).smooth z hz).of_le (finite_le n)
  have ab i {η} (le : η ≤ δ) : e i + η ≤ R :=
    (add_le_add (min_le_left ..) le).trans gap
  have smooth {g η} (le : η ≤ δ) (h : Input n p g η) i :
      SmoothInput n p (f g i) (e i + η) := by
    have h' := input_mono h le
    exact ⟨vac g i h', fun z hz =>
      (bnorm2_triangle (x2 z hz) (cd h' i z hz) (h.smooth z hz) (model z hz)).trans
        (add_le_add (cl g i h' z hz) (h.close z hz))⟩
  have sol {g η} (le : η ≤ δ) (h : Input n p g η) i :=
    op.one (add_pos_of_pos_of_nonneg (ep i) (in_nonneg h.close)) (ab i le) (smooth le h i)
  have big {g} (h : Input n p g δ) i : SmoothInput n p (f g i) R :=
    ⟨vac g i h, in_mono (smooth le_rfl h i).2 (ab i le_rfl)⟩
  have approx {g g' d} (h : Input n p g δ) (h' : Input n p g' δ)
      (m : InClose n g g' d) (i j) :
      InClose n (f g i) (f g' j) (e i + (d + e j)) := by
    intro z hz
    refine (bnorm2_triangle (x2 z hz) (cd h i z hz) (h.smooth z hz) (cd h' j z hz)).trans
      (add_le_add (cl g i h z hz) ?_)
    refine (bnorm2_triangle (x2 z hz) (h.smooth z hz) (h'.smooth z hz) (cd h' j z hz)).trans
      (add_le_add (m z hz) ?_)
    rw [bnorm2_sub_comm]
    exact cl g' j h' z hz
  have lip {g g' d} (h : Input n p g δ) (h' : Input n p g' δ)
      (m : InClose n g g' d) (i j) :
      OutClose k (out g i) (out g' j) (C * (e i + (d + e j))) := by
    exact op.pair (big h i) (big h' j)
      (add_pos (ep i) (add_pos_of_nonneg_of_pos (in_nonneg m) (ep j))) (approx h h' m i j)
  have lim (g) (h : Input n p g δ) :
      ∃ v, TendsCOn (k+2) u (out g) v Cylinder := by
    have ho : IsOpen Cylinder :=
      (isOpen_Ioi.preimage (continuous_apply _)).inter (isOpen_Ioo.preimage continuous_x)
    apply Exists.imp (fun _ hv => hv.left)
      (exists_limit_of_bnorm2_cauchy (α := 0.875) ho (fun _ hz => cyl_pos hz) ?_ ?_)
    · exact Eventually.of_forall fun i => (sol le_rfl h i).2.choose_spec.vacuum.smooth
    · intro ε hε
      have self : InClose n g g 0 := fun _ _ => by rw [sub_self, bnorm2_zero]
      have t : Tendsto (fun ij => C * (e ij.1 + (0 + e ij.2)))
          ((u : Filter ℕ) ×ˢ (u : Filter ℕ)) (𝓝 (C * (0+(0+0)))) :=
        ((te.comp tendsto_fst).add ((te.comp tendsto_snd).const_add 0)).const_mul C
      exact (t.eventually (ge_mem_nhds (by simpa))).mono fun ij hi z hz =>
        (lip h h self ij.1 ij.2 z hz).trans hi
  choose! F tF using lim
  refine ⟨F, ?_, ?_, ?_⟩
  · intro g η le h
    have h' := input_mono h le
    have tg := tF g h'
    constructor
    · intro z hz ht
      have hin : z ∈ InSlab := ⟨⟨hz.1, ht.trans (by norm_num)⟩,
        hz.2.1, hz.2.2.trans (by norm_num)⟩
      apply sub_eq_zero.mp
      apply norm_le_zero_iff.mp
      refine le_of_tendsto_of_tendsto'
        (((tg z hz).tendsto_apply tendsto_const_nhds).sub_const (g z)).norm te fun i => ?_
      have eq : out g i z = f g i z := (sol le h i).1 z hz ht
      change ‖out g i z - g z‖ ≤ _
      rw [eq]
      exact (norm_le_bnorm n (f g i - g) z).trans
        (bnorm_le_bnorm2.trans (cl g i h' z hin))
    · choose m hm using fun i => (sol le h i).2
      have t : Tendsto (fun i => C * (e i + η)) u (𝓝 (C * η)) := by
        simpa using (te.add_const η).const_mul C
      exact settles_limit rr hp ((mul_le_mul_of_nonneg_left le hC.le).trans cost) hm tg t
  · intro g g' d h h' m
    have t : Tendsto (fun i => C * (e i + (d + e i))) u (𝓝 (C*d)) := by
      simpa using (te.add (te.const_add d)).const_mul C
    exact out_limit (tF g h) (tF g' h') t (fun i => lip h h' m i i)
  · intro θ q inp tm calm z hz
    have find (g ε) (h : Input n p g δ) (he : 0 < ε) :
        ∃ i, e i ≤ min (ε^2) ε ∧ dist (out g i z) (F g z) ≤ ε^2 :=
      ((te.eventually (ge_mem_nhds (by positivity))).and
        (((tF g h z hz).tendsto_apply tendsto_const_nhds).eventually
          (Metric.closedBall_mem_nhds _ (by positivity)))).exists
    choose! idx hi ho using find
    let v : Hy (Four → Field) := fun a => f (q a) (idx (q a) θ.ε)
    have ok : Ev (∀ a, SmoothInput n p (v a) R) := inp.mono fun h a => big (h a) _
    have tv : θ.Tame (InClose n) v := by
      intro a b
      obtain ⟨d, pace, near⟩ := tm a b
      have ε := θ.pace_ε a b
      refine ⟨fun [UIdx] => θ.ε + (d + θ.ε), ε.add (pace.add ε), ?_⟩
      filter_upwards [inp, θ.pos, near] with _ h pos m
      refine in_mono (approx (h a) (h b) m _ _) ?_
      exact add_le_add ((hi _ _ (h a) pos).trans (min_le_right ..))
        (add_le_add le_rfl ((hi _ _ (h b) pos).trans (min_le_right ..)))
    have cv : θ.Calm InSlab v := by
      intro y hy
      refine perturb (calm y hy) (fun a => ?_)
      filter_upwards [inp, θ.pos] with _ h pos
      rw [dist_comm, dist_eq_norm]
      exact (norm_le_bnorm n (v a - q a) y).trans (bnorm_le_bnorm2.trans
        ((cl _ _ (h a) y hy).trans ((hi _ _ (h a) pos).trans (min_le_left ..))))
    exact perturb (op.secant θ v ok tv cv z hz)
      (fun a => (inp.and θ.pos).mono fun h => ho _ _ (h.1 a) h.2)

/-- Stability, given gauge preparation and the raw-field solver. -/
public theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.stability_aux [ConformalAPI] [Model.Solution]
    [Outer.ReadAPI] [Recolor.PreparationAPI] [Outer.GermAPI] : FlowAPI := by
  refine ⟨fun k => ?_⟩
  obtain ⟨n, C, R, hn, hC, hR, op⟩ := smooth_stage k
  obtain ⟨r, rr⟩ := robust
  obtain ⟨δ, hδ, dR, dr, cost⟩ : ∃ δ, 0 < δ ∧ δ ≤ R/2 ∧ δ ≤ r ∧ C*δ ≤ r := by
    have := rr.pos
    simp_rw [← le_div_iff₀' hC, ← le_min_iff]
    exact ⟨_, by positivity, le_rfl⟩
  refine ⟨n, C, δ, hn, hC, hδ, fun p hp => ?_⟩
  obtain ⟨_, e⟩ := op p (hp.trans (by linarith))
  exact extend_operator e rr (hp.trans dr) hC hδ (by linarith) cost

end Stabilize

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
