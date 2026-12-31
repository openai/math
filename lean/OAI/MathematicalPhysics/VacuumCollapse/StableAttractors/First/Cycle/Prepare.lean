module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Studio
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Equip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Mix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Launch
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Gain
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Amp.Sound
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Static
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.DriveAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Eff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

/-!
# Preparing an instrument

At the exact sphere family:
* `Equip` globalizes the frames with solver hypotheses.
* `Static` builds observations on stationary metrics.
* `Amplify` and its development supply tangent solutions with control
  of horizon radiation; also a variation increasing second horizon height.
* `DriveAPI` turns radiation control into control of observations via
  elliptic calculations.
* `Passage` provides the model seam.
* `Solve.Eff` provides the nonlinear retraction.

Together these inputs produce an instrument, used in `Prescribe`.
-/

open Solve Drive Amp Topology Filter

variable {n : ℕ}

/-! ## Lift the retraction and its first-order control -/

section retract

private abbrev Ret (n : ℕ) (R : ℝ → Frame → Frame) (t : ℝ) (x : Canvas (high n)) :=
  Retracts n (high n) (fee n) R t x.frame

private def lift (n : ℕ) (R : ℝ → Frame → Frame) (p : ℝ × Canvas (high n)) :
    Canvas (fee n) := by
  classical
  let u := R p.1 p.2.frame
  exact if h : Admissible (fee n) u then ⟨u, h⟩ else 0

variable {t : ℝ} {x : Canvas (high n)} {R : ℝ → Frame → Frame}

private theorem lift_eq {p : ℝ × Canvas (high n)}
    (h : Usable n (R p.1 p.2.frame)) :
    (lift n R p).frame = R p.1 p.2.frame := by
  have ha : Admissible (fee n) (R p.1 p.2.frame) :=
    ⟨h.reg.has h.css.periodic, h.css, h.allowed⟩
  simp only [lift, ha, ↓reduceDIte]

private theorem near (h : Ret n R t x) :
    lift n R (t, x) = thin x ∧
    Warm (lift n R) (t, x) ∧
    ∀ᶠ p in 𝓝 (t, x), (lift n R p).frame = R p.1 p.2.frame := by
  obtain ⟨he, ⟨d, C, hd, h⟩, -⟩ := h
  let B := Metric.ball (t, x) d
  have hB : B ∈ 𝓝 (t, x) := Metric.ball_mem_nhds _ hd
  have args {p} (hp : p ∈ B) :
      |p.1 - t| < d ∧ Gear.norm 1 (high n) (p.2.frame - x.frame) < d := by
    have hp := Metric.mem_ball.mp hp
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hp
    exact hp
  have ok {p} (hp : p ∈ B) := h p.1 _ p.2.adm (args hp).1 (args hp).2
  have eq {p} (hp : p ∈ B) := lift_eq (p := p) (ok hp).1
  have us : ∀ᶠ p in 𝓝 (t, x), Usable n (lift n R p).frame := by
    filter_upwards [hB] with p hp
    rw [eq hp]
    exact (ok hp).1
  refine ⟨Canvas.ext ((eq (Metric.mem_ball_self hd)).trans he),
    ⟨us, ⟨⟨2*|C|, by positivity⟩, B, hB, ?_⟩⟩,
    eventually_of_mem hB fun _ hp => eq hp⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro p hp q hq
  rw [dist_eq_norm]
  change Gear.norm _ _ ((lift n R p).frame - (lift n R q).frame) ≤ 2*|C| * _
  rw [eq hp, eq hq]
  refine ((ok hp).2 q.1 _ q.2.adm (args hq).1 (args hq).2).trans ?_
  change C * (|p.1-q.1| + ‖p.2-q.2‖) ≤ _
  rw [← Real.dist_eq, ← dist_eq_norm, mul_comm 2, mul_assoc, two_mul]
  gcongr
  · exact le_abs_self C
  · exact le_max_left ..
  · exact le_max_right ..

-- Strict directional derivative property, allowing secant directions
-- merely converging to an exact tangent by the Lipschitz bound.

private theorem fixes (h : Ret n R t x)
    {d : ℋ ℝ} {a b : ℋ (Input n)} {v : Canvas (high n)}
    (hv : x.frame.derr v.frame = 0) (s : CvStep d a b (t, x) (0, v)) :
    CvStep d (lift n R a) (lift n R b) (thin x) (thin v) := by
  obtain ⟨eq, warm, he⟩ := near h
  let m : ℋ (Input n) := a + d • ((0, v) : Input n)
  have leg : CvStep d a m (t, x) (0, v) := .line s.tiny s.pos s.left cv_const
  suffices hm : CvStep d (lift n R a) (lift n R m) (thin x) (thin v) from
    hm.move (warm.slow s.right leg.right (s.diff leg))
  rw [← eq]
  refine ⟨s.tiny, s.pos, s.left.post warm.cont, ?_⟩
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hw⟩ := h.2.2 _ v.adm hv (ε/2) (half_pos hε)
  evt [s.left.ev he, leg.right.ev he, s.left.ev (Metric.ball_mem_nhds _ hδ),
    s.tiny.ev (Metric.ball_mem_nhds _ hδ), s.pos] with ea em ha hd hp
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at ha
  rw [Real.dist_eq, sub_zero] at hd
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_of_mul_le_mul_left _ (abs_pos.mpr hp.ne')
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_inv_smul₀ hp.ne']
  change Gear.norm _ _ ((lift n R m).frame - (lift n R a).frame - d • v.frame) ≤ _
  rw [ea, em, show m.1 = a.1 by simp [m]]
  exact hw a.1 _ d a.2.adm ha.1 ha.2 hd

end retract

/-! ## Pass the high-mode curvature test -/

private theorem kick (a : Model) : Boost a.u.g (a.kernel.map metricPart) := by
  obtain ⟨_, l⟩ := launch a
  obtain ⟨r, c, pos, s⟩ := support a l (corrector a.q a.qbig _ a.seed)
  let L := metricPart.comp r
  refine ⟨c/2, by positivity, fun ε he => ?_⟩
  let Test (m : ℕ) (w : Response) :=
    smallOn 2 m ε (L w) ∧ smallOn 1 m (ε*m) (dRic a.u.g (L w)) ∧
      c/2 ≤ pairing w (dRic a.u.g (L w))
  suffices h : ∀ᶠ m in atTop, ∀ w, Amp.Pure m w → power w = 1 → Test m w by
    obtain ⟨M, hM⟩ := eventually_atTop.mp h
    refine ⟨M, fun m hm => ⟨L, fun w hw => ?_⟩⟩
    refine ⟨?_, mix _ r s.tangent hw, hM m hm w hw⟩
    exact (r w).nice (by have := a.large; omega)
  apply eventually_of_follows
  intro m big
  refine Ev.forall_imp.mpr fun w pw => Ev.imp_iff.mpr fun unit => ?_
  have high : High m w := ⟨fun k => big.ev (eventually_ge_atTop k), pw, unit⟩
  obtain ⟨h, f, rh, eq, ge⟩ := s.excite high
  have read := heard high rh
  have small := read.paired.eventually (le_mem_nhds (neg_lt_zero.mpr (half_pos pos)))
  evt [read.metric ε he, read.ric ε he, small, ge, eq] with met ric low high agree
  change h.g = L w at agree
  unfold Test
  rw [← agree]
  exact ⟨met, ric, by linarith only [low, high]⟩

/-! ## Combine the inputs -/

/-- All the ingredients are prepared to perturb the spherical family
with exact prescriptions. -/
public theorem ready [Cut] (n : ℕ) (h : Cut.M ≤ n) : Nonempty (Instrument n) := by
  obtain ⟨cfg, he⟩ := equip n h
  let u := fun t => (cfg.seed t).frame
  have seed (t) : Seed (fee (fee n)) (u t) :=
    he.seed t _ (by unfold fee; omega) (by unfold stock high fee; omega)
  have le : (10:ℝ) * fee n ≤ stock n := by
    exact_mod_cast show 10 * fee n ≤ stock n by unfold stock high fee; omega
  obtain ⟨R, hR⟩ := retract n (Cut.hM.trans h) u seed (by
    intro t _; rw [nhdsWithin_univ]
    exact tendsto_of_follows fun _ c => (he.freeze c).norm_cv le _)
  have adm (t) : Admissible (high n) (u t) :=
    let s := seed t
    ⟨(s.reg.has s.css.periodic).lower (by
      exact_mod_cast (by unfold high fee; omega : high n ≤ fee (fee n))), s.css, s.allowed⟩
  let x (t) : Canvas (high n) := ⟨u t, adm t⟩
  have ret (t) : Ret n R t (x t) := hR t
  have ho (t) := (he.ready t (thin (x t)) rfl).studio
  have base (t) : Base (cfg.seed t).g := (ho t).base
  let a := standard he base
  obtain ⟨rad, c, ok⟩ := Amp.raise he base
  refine ⟨{
    x := x
    κ := fun t => (cfg.seed t).κ
    read := Section.reading
    out := fun t => Section.out (cfg.seed t).g
    tangent := fun t => (a t).kernel
    r := lift n R
    radial := rad
    cx := ?_
    cκ := cfg.continuous_κ
    pos := fun t => (cfg.seed t).κ_pos
    small := cfg.small_rate
    studio := ho
    ref := fun t => (near (ret t)).1
    warm := fun t => (near (ret t)).2.1
    fixes := fun mem => fixes (ret _) mem
    drives := fun t => (kick (a t)).drives (base t) (ho t).output
    cr := c
    radial_ok := ok
    swing := ?_
  }⟩
  · rw [continuous_iff_continuousAt]
    intro t
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine tendsto_of_follows fun _ c => (he.freeze c).norm_cv ?_ _
    exact_mod_cast (by unfold stock fee; omega : high n ≤ stock n)
  · exact cfg.profilePath.swing (fun t => (cfg.seed t).round)
      (by simpa only [Radial.Seed.rate_inner] using cfg.small_rate)
      (stereoPole_mem _)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle
