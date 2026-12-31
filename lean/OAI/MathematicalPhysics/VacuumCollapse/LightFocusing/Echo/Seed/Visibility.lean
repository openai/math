module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed.Profile
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ChartAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCausal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthBarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic

/-!
# Visibility from the second similarity horizon

We transfer timelike chains to our spacetime; in the outer chart, the final
point should be on or before the horizon, so the entire polygon stays in
the domain of interest by the barrier property. We can reach points on the
horizon later than a whole reachable cut, following null generators (push
up to timelike in that chart *before* applying the barrier). Under the echo,
that cut moves to the past, so all points of the horizon see arbitrarily high
curvature of both signs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed

set_option autoImplicit false

open Set Filter Topology Real
open StableAttractors.Cyl
open StableAttractors.First

open StableAttractors

variable {k : ℕ} (S : Seed k) {x y : X 4} {s : Side}

/-! ## Mapping chains from the cylinders -/

theorem side (s : Side) : GoodSide 1 s (S.G s) :=
  (S.good.side s).of_le ((by decide : (1 : ℕ∞) ≤ 20).trans (le_max_left ..))

theorem timelike (hx : x ∈ tube 1) {v : X 4} (hv : Timelike (S.G s x) dtCov v) :
    Timelike (S.g (pun s x)) dtCov (fderiv ℝ (pun s) x v) := by
  rw [← jac_mv]
  constructor
  · rw [← Mat.pull_bil]
    rw [G, toPair, timelike_smul (exp_pos _)] at hv
    exact hv.1
  · rw [dtCov_dot]
    exact (S.good.good s x hx).temporal.isTime_iff.mp
      (pun_isTime S.good s hx) v hv.future hv.ne

section
open StableAttractors.Extensions

variable {U : Set (X 4)}
  (past : ∀ {x y}, Ch (S.G s) x y → y ∈ U → x ∈ U)
  (map : ∀ {x}, x ∈ tube 1 → x ∈ U → pun s x ∈ S.D)
include past map

theorem arc_step (step : Step (S.G s) x y) (hy : y ∈ U) :
    Arc S.D S.g (pun s x) (pun s y) := by
  let r (t : ℝ) := x + t • (y - x)
  have r1 : r 1 = y := by simp [r]
  have mem : MapsTo r (Icc 0 1) (tube 1) :=
    fun _ ht => (tube_convex _).add_smul_sub_mem step.start step.stop ht
  refine ⟨fun t => pun s (r t), by simp [r], congrArg _ r1, fun t ht => ?_⟩
  have d (u) : HasDerivAt r (y-x) u := hasDerivAt_affine ..
  have c := pun_cAt s 1 (r t)
  refine ⟨map (mem ht) ?_, c.comp t (by unfold r; fun_prop), ?_⟩
  · have h1 : r 1 ∈ U := r1.symm ▸ hy
    rcases ht.2.eq_or_lt with rfl|lt
    · exact h1
    have sub := Icc_subset_Icc_left (b := 1) ht.1
    exact past (Ch.of_curve (S.side s).regular lt (fun _ e => mem (sub e))
      (fun u _ => (d u).hasDerivWithinAt) (fun u e => step.time u (sub e))) h1
  · rw [((c.differentiableAt (by decide)).along_path (d _) rfl).deriv]
    exact S.timelike (mem ht) (step.time t ht)

theorem chain (ch : Ch (S.G s) x y) (hy : y ∈ U) :
    Chronological S.D S.g (pun s x) (pun s y) := by
  induction ch with
  | single h => exact .single (S.arc_step past map h hy)
  | tail _ h ih => exact .tail (ih (past (.single h) hy)) (S.arc_step past map h hy)

end

theorem barrier (ch : Ch (S.G .outer) x y)
    (hy : 0 ≤ gap (S.h .outer) y) : 0 ≤ gap (S.h .outer) x := by
  have lt : (1 : ℕ∞) ≤ max 20 (k : ℕ∞) := le_max_of_le_left (by decide)
  have b := ((S.horizon .outer).of_le lt).barrier_ch (S.side _) ch
  simp only [Side.sign, one_mul] at b
  exact (lt_of_not_ge (fun h => hy.not_gt (b h))).le

theorem see (hs : Send S.G x y) (hy : gap (S.h .outer) y = 0) :
    Chronological S.D S.g (pun .inner x) (pun .outer y) := by
  obtain ⟨z, via⟩ := hs
  have leg := S.chain (U := {x | 0 ≤ gap (S.h .outer) x}) S.barrier S.outer via.second hy.ge
  obtain ⟨a, b⟩ := over_rad via.via
  rw [show pun .outer (cross .inner z) = _ from pun_cross .inner b a] at leg
  rcases via.first with path | ⟨rfl, _⟩
  · exact Relation.TransGen.trans (S.chain (U := univ) (fun _ _ => trivial)
      (fun h _ => S.inner h) path trivial) leg
  · exact leg

/-! ## Seeing from later cuts -/

/-- Follow the null generator backwards. -/
theorem earlier (hy : gap (S.h .outer) y = 0) {a : ℝ} (ha : a ≤ y 0) :
    ∃ z, z 0 = a ∧ gap (S.h .outer) z = 0 ∧ (spacetime (S.G .outer)).Le z y := by
  have h := S.horizon .outer
  have lt : 2 ≤ max 20 (k : ℕ∞) := le_max_of_le_left (by decide)
  have ne : X.tail y ≠ 0 :=
    len_pos.mp (lt_trans (by norm_num) (h.rad_mem trivial hy).1)
  obtain ⟨seg, end_, mem⟩ := h.invariant lt
    (fun p hp _ => (S.good.good _ p hp).of_le lt) (subset_univ (uIcc (y 0) a)) ne
  have go := le_segment_of_ge (S.side _).regular ha seg
  let lift := horLift .outer (S.h .outer) (y 0) (X.tail y)
  have eq : Ray.event (y 0) lift = y := by
    simp only [lift, Ray.event, horLift, h.pos_eq trivial hy, X.cons_tail]
  let start := Ray.event a (Ray.dflow (toPair S.g .outer) (y 0) a lift)
  have carry : (spacetime (S.G .outer)).Le start (Ray.event (y 0) lift) := go
  refine ⟨start, X.cons_zero _ _, ?_, eq ▸ carry⟩
  unfold start
  rw [end_]
  exact h.gap_lift trivial (ne_zero_of_mem_shell mem)

theorem cut (t : ℝ) : ∃ a : ℝ, ∀ y, gap (S.h .outer) y = 0 → a ≤ y 0 →
    Chronological S.D S.g (S.ray t) (pun .outer y) := by
  obtain ⟨a, send⟩ := S.reach.cut _ (S.on_graph t)
  refine ⟨a, fun y hy le => S.see ?_ hy⟩
  obtain ⟨z, time, hz, go⟩ := S.earlier hy le
  obtain ⟨w, via⟩ := send z time hz
  exact ⟨w, via.via, via.first, via.second.trans_le (S.side _) le_rfl go⟩

/-! ## Iterating the echo -/

theorem arc_shift (h : Arc S.D S.g x y) :
    Arc S.D S.g (exp (-S.L) • x) (exp (-S.L) • y) := by
  obtain ⟨f, rfl, rfl, ok⟩ := h
  refine ⟨fun t => exp (-S.L) • f t, rfl, rfl, fun t ht => ?_⟩
  obtain ⟨mem, reg, time⟩ := ok t ht
  refine ⟨(smul_domain (exp_pos _) _).mpr mem, reg.const_smul _, ?_⟩
  beta_reduce
  rw [S.components, deriv_fun_const_smul _ (reg.differentiableAt (by decide))]
  exact time.smul (exp_pos _)

theorem shift (h : Chronological S.D S.g x y) (n : ℕ) :
    Chronological S.D S.g (exp (-(n * S.L)) • x) (exp (-(n * S.L)) • y) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, neg_add_rev, exp_add, mul_smul, mul_smul]
    exact Relation.TransGen.lift (exp (-S.L) • ·) (fun _ _ => S.arc_shift) _ _ ih

theorem nL : Tendsto (fun n : ℕ => n * S.L) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const S.pos

theorem eventually_seen (hy : gap (S.h .outer) y = 0) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop, Chronological S.D S.g (S.ray (t + n * S.L)) (pun .outer y) := by
  obtain ⟨a, go⟩ := S.cut t
  filter_upwards [S.nL.eventually (eventually_ge_atTop (a - y 0))] with n hn
  let z := Cyl.echo .outer (-(n * S.L)) y
  have late : a ≤ z 0 := by
    simpa only [z, echo_time, Side.sign, one_mul, sub_neg_eq_add] using sub_le_iff_le_add'.mp hn
  have hz : gap (S.h .outer) z = 0 := by
    unfold z
    rw [gap, rad_echo, ((S.periodic _).nat_mul n).neg.echo]
    exact hy
  have eq : pun .outer y = exp (-(n * S.L)) • pun .outer z := by
    unfold z
    rw [pun_echo, smul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul]
  rw [eq, S.ray_shift]
  exact S.shift (go z hz late) _

public theorem visibility : Visibility S.D S.g S.ray (S.sheet .outer) := by
  rintro _ ⟨y, hy, rfl⟩ M
  have tend : Tendsto (fun n : ℕ => exp (4 * (n * S.L))) atTop atTop :=
    tendsto_exp_atTop.comp (S.nL.const_mul_atTop (by norm_num))
  constructor
  · obtain ⟨t, ht⟩ := S.high
    obtain ⟨n, seen, big⟩ := ((S.eventually_seen hy t).and
      ((tend.atTop_mul_const ht).eventually (eventually_gt_atTop M))).exists
    exact ⟨_, lt_of_lt_of_eq big (S.K_shift t n).symm, seen⟩
  · obtain ⟨t, ht⟩ := S.low
    obtain ⟨n, seen, big⟩ := ((S.eventually_seen hy t).and
      ((tend.atTop_mul_const_of_neg ht).eventually (eventually_lt_atBot (-M)))).exists
    exact ⟨_, lt_of_eq_of_lt (S.K_shift t n) big, seen⟩

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Echo.Seed
