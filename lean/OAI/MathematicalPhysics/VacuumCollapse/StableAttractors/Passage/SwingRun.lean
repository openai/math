module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.SwingGeom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Steer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Shadow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthSegment
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonCompare
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeLagAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.Exits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonHorizontal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonAttractor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.SixthHorizonLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConeCrossingAPI
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Launching for swing

In a CSS field with static inner lift at North (`Still`), a short
horizontal arc (tangent to the fast-contact plane) launches us onto an
exiting ray. In fact **any** such arc ending at an exit gives a `Run`
as in `SwingGeom`, in particular:

* Exact zero energy; velocity itself in the transported fast-contact
  plane ("time mode").
* Key step `Still.d_energy`: along the arc, energy obeys a linear ODE.
  Indeed velocity is fast by the asymptotic label; to put it in contact
  we need only subtract (energy × auxiliary fast vector). Then pair it
  with the arc derivative and use isotropy.

`SwingInput.fly` at the end transfers such an arc and gives a `Flyby`:
therefore all the asymptotic tests needed in `SwingGeom` also hold. Most
notably, `Flyby.mode`: take an infinitesimal variation in that plane in
the limit geometry, upon entering the outer cylinder. If **not** outer
fast, continuing the variation for very long in the perturbed geometry
will lead to a limiting horizontal vector (here in the sense of the
horizon dynamics API: tangent to lifted horizon).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage

set_option autoImplicit false

open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Set

open Cyl Ray SwingGeom Filter Topology

abbrev throne (h : Side → Horizon) (N : X 3) :=
  horLift .inner (h .inner) 0 N

/-- Static direction through `throne`. Only uses `pole` at time zero. -/
structure Still (g : Pair) (h : Side → Horizon) (N : X 3)
    (pole : ℝ → Phase 3) : Prop where
  world : World g h
  north : N ∈ shell 3
  css (s : Side) (L : ℝ) : Periodic (g s) L
  fixed : dir (pole 0) = throne h N
  steady (t : ℝ) : dflow (g .inner) 0 t (throne h N) = throne h N

/-! ### Static lift and fixed label -/

section
variable {g : Pair} {h : Side → Horizon} {N : X 3} {pole : ℝ → Phase 3}
  {z : Phase 3} {x : X 3} {f : ℝ → Phase 3}

lemma World.label_throne (w : World g h) (hN : N ∈ shell 3) :
    label .inner (g .inner) (h .inner) 0 (throne h N) = N := by
  have hn := ne_zero_of_mem_shell hN
  rw [throne, (w.attractor _).label_lift 0 hn, (w.hor _).flow_self (mem_univ _) hn,
    ang_of_mem hN]

namespace Still
variable (a : Still g h N pole)
include a

lemma seat : Gen g h .inner 0 (throne h N) := by
  rw [← a.fixed]
  exact (show Gen g h .inner 0 (pole 0) from ⟨a.world, N, a.north, a.fixed⟩).to_dir

lemma label_path (p : RudderArc g h pole 0 x 0 f) {r : ℝ} (hr : r ∈ line) :
    pastLabel g h 0 (f r) = N := by
  rw [p.fixed_label a.world hr, p.start, a.fixed]
  exact a.world.label_throne a.north

/-- Label stays North when measured back in the original slice. -/
lemma label_along {t : ℝ} (hs : Segment (g .inner) 0 t z (tube 1))
    (hl : pastLabel g h 0 z = N) :
    pastLabel g h 0 (flow (g .inner) 0 0 t z) = N := by
  have attr := a.world.attractor .inner
  have fix := attr.label_dflow (a.seat.seg t)
  rw [a.steady] at fix
  have eq := attr.label_period (a.css _ (-t)) t a.seat.lt.le a.seat.snd
  rw [add_neg_cancel, fix, a.world.label_throne a.north] at eq
  unfold pastLabel at hl ⊢
  have e := attr.label_period (a.css _ (-t)) t hs.mem hs.flows.ne_flow
  rw [add_neg_cancel, attr.label_flow hs, hl, ← eq] at e
  exact e

lemma good_zero (s : Side) (hx : z.1 ∈ ball 1) (hn : z.2 ≠ 0) :
    Ray.Good (g s) 0 0 z :=
  (a.world.same s hx hn).flows.start

/-- Differentiate `label_along` (a one-sided derivative suffices). -/
lemma time_fast (hx : z.1 ∈ ball 1) (hn : z.2 ≠ 0)
    (hl : pastLabel g h 0 z = N) :
    rhs (g .inner) 0 0 z ∈ fast .inner (g .inner) (h .inner) 0 z := by
  have d := (a.world.backward hx hn (le_refl 0)).flows.hasDerivAt
  rw [flow_self] at d
  have r := ((a.world.attractor .inner).label_fixed_reg 0 hx hn).diff (by decide)
  have h := r.hasFDerivAt.comp_hasDerivAt_of_eq _ d flow_self.symm
  apply (uniqueDiffWithinAt_Iic _).eq_deriv _ h.hasDerivWithinAt
  exact (hasDerivWithinAt_const _ _ N).congr_of_mem
    (fun _ ht => a.label_along (a.world.backward hx hn ht) hl) self_mem_Iic

lemma energy_at : H (g .inner) 0 0 (throne h N) = 0 := by
  have d : HasDerivAt _ _ _ := (a.seat.seg 0).flows.hasDerivAt.fst
  rw [flow_self] at d
  have zero : (rhs (g .inner) 0 0 (throne h N)).1 = 0 :=
    d.unique ((hasDerivAt_const 0 (throne h N).1).congr_of_eventuallyEq
      (.of_forall fun t => (congrArg Prod.fst (a.steady t) :)))
  rw [← (a.good_zero _ a.seat.lt.le a.seat.snd).taut_rhs, taut, zero, dotProduct_zero]

end Still

/-! ### Zero energy along the arc -/

/-- A canonical fast vector pairing to one (at nonfocal unit phases). -/
def mast (g : Pair) (h : Side → Horizon) (z : Phase 3) :=
  hoist (g .inner) (h .inner) 0 z z.2

namespace Still
variable (a : Still g h N pole) (p : RudderArc g h pole 0 x 0 f)
include a

lemma d_energy (c : Helm (g .inner) (h .inner) 0 z) (hu : freq z = 1)
    (hl : pastLabel g h 0 z = N) {v : Phase 3} (hv : v ∈ fastI g h 0 z) :
    fderiv ℝ (H (g .inner) 0 0) z v =
      H (g .inner) 0 0 z * omega v (mast g h z) := by
  let e := H (g .inner) 0 0 z
  let w := rhs (g .inner) 0 0 z
  obtain ⟨he, hm, -⟩ := c.hoist_spec z.2
  have hf := a.time_fast c.ball c.ne hl
  have h1 : taut z (mast g h z) = 1 := by
    rw [mast, taut, he]
    exact dot_of_mem_shell hu
  have hw : w - e • mast g h z ∈ fastI g h 0 z := by
    constructor
    · exact Submodule.sub_mem _ hf (Submodule.smul_mem _ _ hm)
    · have ht : taut z w = e := (a.good_zero .inner c.ball c.ne).taut_rhs
      change taut z _ = 0
      unfold taut at h1 ht ⊢
      rw [Prod.fst_sub, dotProduct_sub, Prod.smul_fst, dotProduct_smul, h1, ht,
        smul_eq_mul, mul_one, sub_self]
  have zero := c.lag.isotropic _ hv _ hw
  rw [← omega_hamil]
  change omega v w = e * _
  unfold omega taut at zero ⊢
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
    dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul] at zero
  linear_combination zero

include p
lemma path_energy : H (g .inner) 0 0 (f 1) = 0 := by
  let e := H (g .inner) 0 0 ∘ f
  let F (r : ℝ) := omega (deriv f r) (mast g h (f r))
  have hc : ContinuousOn F line := by
    have cm : ContinuousOn (fun r => mast g h (f r)) line := fun _ hr =>
      ((p.helm a.world hr).hoist_reg _).continuousAt.comp_continuousWithinAt
        (f := fun r => (f r, (f r).2)) ((p.cont _ hr).prodMk (p.cont _ hr).snd)
    have cd := p.der_cont a.world
    have pair : Continuous (fun x : Phase 3 × Phase 3 => omega x.1 x.2) :=
      (continuous_fst.snd.dotProduct continuous_snd.fst).sub
        (continuous_snd.snd.dotProduct continuous_fst.fst)
    exact (pair.comp_continuousOn (cd.prodMk cm) :)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hd (r) (hr : r ∈ line) : HasDerivAt e (e r * F r) r := by
    have h : DifferentiableAt ℝ (H (g .inner) 0 0) (f r) :=
      (a.good_zero .inner (p.ball hr) (p.ne hr)).reg_H.right.diff (by decide)
    have h := h.hasFDerivAt.comp_hasDerivAt r (p.der hr)
    rwa [a.d_energy (p.helm a.world hr) (p.unit hr) (a.label_path p hr) (p.tangent hr)] at h
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := e) (K := K)
    (fun _ hr => (hd _ hr).continuousAt.continuousWithinAt)
    (fun _ hr => (hd _ (Ico_subset_Icc_self hr)).hasDerivWithinAt)
    (by unfold e; rw [Function.comp_apply, p.start, a.fixed, a.energy_at])
    ?_ 1 right_line
  intro r hr
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK _ (Ico_subset_Icc_self hr)) (norm_nonneg _)

lemma fan_launch : rhs (g .inner) 0 0 (f 1) ∈ fastI g h 0 (f 1) := by
  have hx := p.ball right_line
  have hn := p.ne right_line
  exact ⟨a.time_fast hx hn (a.label_path p right_line),
    (a.good_zero .inner hx hn).taut_rhs.trans (a.path_energy p)⟩

omit p

/-! ### Time mode along the ray -/

variable {s : Side} {t : ℝ}

/-- Autonomy across the switch. Instead of tracking moving hitting
times, differentiate joint translation of launch and arrival times. -/
lemma time_identity (he : Exits g 0 z) (hw : Window g s 0 t z) :
    center s 1 • rhs (g s) 0 t (band g z s t) =
      fderiv ℝ (through g s 0 t) z (rhs (g .inner) 0 0 z) := by
  let x (L : ℝ) := (0 + L, t + center s L, z)
  have dx : HasDerivAt x (1, center s 1, 0) 0 := by
    have i := hasDerivAt_id (0 : ℝ)
    have d : HasDerivAt (center s) (center s 1) 0 := by
      cases s
      · exact i
      · exact i.neg
    exact (i.const_add _).prodMk ((d.const_add _).prodMk (hasDerivAt_const _ z))
  have x0 : x 0 = (0, t, z) := by cases s <;> simp [x, center]
  have reg := (he.reg a.world.good3 hw).diff (by decide)
  have d := reg.hasFDerivAt.comp_hasDerivAt_of_eq _ dx x0.symm
  rw [he.fderiv_all a.world.good3 hw, one_smul, zero_sub,
    ContinuousLinearMap.map_neg, ← sub_eq_add_neg] at d
  refine sub_eq_zero.mp (d.unique ((hasDerivAt_const _ (through g s 0 t z)).congr_of_eventuallyEq
    (.of_forall fun L => ?_)))
  exact he.through_shift a.world.good3 (a.css _ L) (a.css _ L) s t

include p
lemma time (he : Exits g 0 (f 1)) (hw : Window g s 0 t (f 1)) :
    rhs (g s) 0 0 (band g (f 1) s t) ∈ fan g h (f 1) s t := by
  have e : rhs (g s) 0 t = rhs (g s) 0 0 := by simpa using (a.css s t).rhs 0
  rw [← e]
  have hc : center s 1 ≠ 0 := by cases s <;> simp [center]
  exact (Submodule.smul_mem_iff _ hc).mp ⟨_, a.fan_launch p, (a.time_identity he hw).symm⟩

lemma run (he : Exits g 0 (f 1)) : Run g h (f 1) := by
  have tour : Tour g h 0 (f 1) := ⟨a.world, he⟩
  have en {s t} (hw : Window g s 0 t (f 1)) : H (g s) 0 0 (band g (f 1) s t) = 0 := by
    rw [← (a.good_zero s (tour.ball_through hw) (tour.ne_through hw)).taut_rhs]
    exact (tour.lag hw).contact _ (a.time p he hw)
  refine ⟨he, @en, fun {s t} hw => ?_, a.time p he⟩
  rw [dir, H_dil _ (inv_nonneg.mpr (he.freq_pos tour.good hw).le), en hw, mul_zero]

/-! ### Starting a short path -/

lemma exits (hne : (f 1).1 ≠ (throne h N).1) : Exits g 0 (f 1) := by
  apply BiAttractor.exits_of a.world (p.inside _ right_line).1 (p.ne right_line)
  rintro ⟨θ, hm, e⟩
  change dir (f 1) = throne h θ at e
  rw [dir_of_freq (p.unit right_line)] at e
  have eq := a.label_path p right_line
  unfold pastLabel at eq
  rw [e, a.world.label_throne hm] at eq
  exact hne (congrArg Prod.fst (eq ▸ e))

end Still

/-- A rudder arc that starts moving doesn't come back: projection on `x`
is monotone with derivative the squared speed. -/
lemma RudderArc.no_return
    (p : RudderArc g h pole 0 x 0 f) (hne : rudder x 0 (f 0) ≠ 0) :
    (f 1).1 ≠ (f 0).1 := by
  let F (r) := x ⬝ᵥ (f r).1
  have d (r) (hr : r ∈ line) :
      HasDerivAt F (len (rudder x 0 (f r)) ^ 2) r := by
    have dm : HasDerivAt F (x ⬝ᵥ (deriv f r).1) r :=
      HasDerivAt.fun_sum fun i _ => ((hasDerivAt_pi.mp (p.der hr).fst) i).const_mul _
    rw [p.velocity hr] at dm
    rw [len_sq_dot]
    nth_rw 1 [rudder]
    rw [sub_dotProduct, smul_dotProduct, rudder_dot (p.ne hr), neg_zero, smul_zero, sub_zero]
    exact dm
  have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (fun r hr => (d r hr).continuousAt.continuousWithinAt)
    (fun r hr => (d r (interior_subset hr)).hasDerivWithinAt) (fun _ _ => sq_nonneg _)
  intro e
  have e : F 1 = F 0 := congrArg (x ⬝ᵥ ·) e
  have const (r) (hr : r ∈ line) : F r = F 0 :=
    le_antisymm ((m hr right_line hr.2).trans_eq e) (m left_line hr hr.1)
  exact pow_ne_zero 2 (len_pos.mpr hne).ne' ((uniqueDiffOn_Icc zero_lt_one _ left_line).eq_deriv _
    (d _ left_line).hasDerivWithinAt ((hasDerivWithinAt_const _ _ (F 0)).congr const rfl))

lemma Gen.tail {z₀ : Phase 3} {z : ℋ (Phase 3)} (p : Gen g h .inner 0 z₀)
    (cz : Cv z z₀) (he : Ev (Exits g 0 z)) :
    Ev (∀ t ≤ 0, Projects 2 (fastAt g h 0 z .inner t)) := by
  refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
  apply p.world.fixed.view.tail (he.mono fun h => Tour.mk p.world h)
  -- Any such slice is unlimitedly earlier than exit.
  refine tendsto_atBot.mpr fun b => ?_
  have seg := p.world.fixed.frost.segment_ev .inner (Cv.zero_centerC 0) cz (Cv.zero_centerC (-b))
    (p.seg (-b)) p.lt (p.along (-b)).lt
  change Ev (t - endTime g 0 z ≤ b)
  evt [ht, he, seg] with ht he seg
  linarith only [ht, (he.inner_iff p.world.good3).mp seg]

/-- A short arc out of the pole. By making it short we get rank two
on the whole past of its endpoint. -/
lemma Still.short (a : Still g h N pole) :
    ∃ x f, RudderArc g h pole 0 x 0 f ∧ Exits g 0 (f 1) ∧
      ∀ t ≤ 0, Projects 2 (fastAt g h 0 (f 1) .inner t) := by
  have gen := a.seat
  have rest : RudderArc g h pole 0 0 0 (fun _ => throne h N) := by
    refine ⟨a.fixed.symm, fun _ _ => ⟨gen.range.2.trans (by norm_num), gen.snd, gen.proj⟩,
      fun r _ => ?_⟩
    simp [rudder, hasDerivAt_const]
  obtain ⟨v, hv, ne⟩ := Projects.one_iff.mp (gen.proj.mono (by decide))
  obtain ⟨ε, c, pos⟩ := exists_follows (frequently_gt_nhds (0 : ℝ))
  have cx : Cv (ε • v.1) 0 := (zero_smul ℝ v.1) ▸ Cv.smulC c (Cv.constC v.1)
  obtain ⟨f, path, cf⟩ := rest.perturb a.world cx cv_const
  have exit : Ev (Exits g 0 (f 1)) := by
    evt [path, pos] with p hε
    apply a.exits p
    rw [← a.fixed, ← p.start]
    apply p.no_return
    rw [p.start, a.fixed, rudder_fixed]
    · exact smul_ne_zero hε.ne' ne
    · rw [dotProduct_smul, show (throne h N).2 ⬝ᵥ v.1 = 0 from hv.2, smul_zero]
  apply Ev.const_iff.mp
  evt [path, exit, gen.tail (cv_const.nearC (cf 1 (.all right_line))) exit] with p e t
  exact ⟨_, _, p, e, t⟩

/-! ### Terminal horizontal vector -/

/-- Any fan vector gives a `Mode`: for energy, pair with the time mode. -/
lemma mode_dir (w : World g h) (r : Run g h z) {t : ℝ}
    (ht : birth g 0 z ≤ t) {v : Phase 3} (hv : v ∈ fan g h z .outer t) :
    Mode g h z t (fderiv ℝ dir (tail g z t) v) := by
  have tour : Tour g h 0 z := ⟨w, r.exits⟩
  have lag := tour.lag (s := .outer) ht
  have hn := tour.ne_through (s := .outer) ht
  constructor
  · rw [fderiv_dir_fst hn]; exact ⟨_, hv⟩
  · rw [taut, fderiv_dir_fst hn, dir, dil, smul_dotProduct,
      show _ ⬝ᵥ _ = _ from lag.contact _ hv, smul_zero]
  · rw [← omega_hamil]
    change omega _ (rhs (g .outer) 0 0 (dir _)) = _
    rw [fderiv_dir hn, dir, rhs_dil _ (inv_pos.mpr (freq_pos.mpr hn)), omega_dil]
    exact mul_eq_zero_of_right _ (lag.isotropic _
      (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ lag.radial)) _ (r.time ht))

/-- Phase at birth (switch into the outer cylinder). -/
abbrev hatch (g : Pair) (z : Phase 3) := tail g z (birth g 0 z)

namespace Tour
variable (p : Tour g h 0 z) {t : ℝ} (ht : birth g 0 z ≤ t)
include p ht

lemma flap : Segment (g .outer) (birth g 0 z) t (hatch g z) (tube 1) :=
  p.exits.change p.good (s := .outer) le_rfl ht

lemma unfold_tail : flow (g .outer) 0 (birth g 0 z) t (hatch g z) = tail g z t :=
  p.exits.flow_change p.good (s := .outer) le_rfl ht

/-- Propagate a mode from birth, then normalize; scalar arbitrary. -/
lemma mode (r : Run g h z) {v : Phase 3} (hv : v ∈ fan g h z .outer (birth g 0 z)) (c : ℝ) :
    Mode g h z t (c • fderiv ℝ (dflow (g .outer) (birth g 0 z) t) (hatch g z) v) := by
  rw [(p.flap ht).flows.ddflow, p.unfold_tail ht, ← map_smul]
  apply mode_dir p.world r ht
  apply Submodule.smul_mem
  unfold fan fastAt
  rw [← relay_change p.good p.exits (s := .outer) le_rfl ht]
  exact ⟨_, hv, rfl⟩

end Tour
end

/-- Position detects a tangent to the cap lift. -/
lemma detect {g : GField} {h : Horizon} (hor : IsHorizon 2 .outer g univ h) {θ u : X 3}
    (hn : θ ≠ 0) (hv : fderiv ℝ (horLift .outer h 0) θ u ≠ 0) :
    (fderiv ℝ (horLift .outer h 0) θ u).1 ≠ 0 := by
  intro hz
  have zero := hor.diff_ang_lift le_rfl (mem_univ 0) hn u
  rw [hz, ContinuousLinearMap.map_zero] at zero
  have hn' := ne_zero_of_mem_shell (ang_mem hn)
  have d : DifferentiableAt ℝ (horLift .outer h 0) (ang θ) :=
    (hor.reg_lift (j := 1) (by decide) (mem_univ 0) hn').right.diff1
  apply hv
  rw [← funext (hor.lift_ang 0), fderiv_chain d (differentiableAt_ang hn), ← zero,
    ContinuousLinearMap.map_zero]

/-- Perturbed runs shadowing one exit, arbitrary-time outer comparison. -/
structure Flyby (g₀ : Pair) (z₀ : Phase 3) (g : ℋ Pair)
    (h : ℋ (Side → Horizon)) (z : ℋ (Phase 3)) : Prop where
  shade : Shadow g₀ both g h (fun _ => Corr.id) 0 univ 0 z₀ 0 z
  phase : Cv z z₀
  runs : Ev (Run g h z)
  cmp (B : ℋ ℝ) : MetCmp 2 (g .outer) B (g₀ .outer)

namespace Flyby
variable {g₀ : Pair} {z₀ : Phase 3}
  {g : ℋ Pair} {h : ℋ (Side → Horizon)} {z : ℋ (Phase 3)}
  (p : Flyby g₀ z₀ g h z)
include p

lemma start : Cv (birth g 0 z) (birth g₀ 0 z₀) := by
  simpa [center] using p.shade.cv_birth

lemma finite {t : ℋ ℝ} {t₀ : ℝ} (ht : Ev (birth g 0 z ≤ t)) (ct : Cv t t₀) :
    Cv (tail g z t) (tail g₀ z₀ t₀) :=
  (p.shade.frost.cv_through .outer p.shade.time p.phase p.shade.exits
    (by simpa [center]) ht).2

lemma weak (B : ℋ ℝ) :
    WeakCmp (g .outer) Corr.id B (g₀ .outer) univ :=
  MetCmp.weak (p.cmp B) (p.shade.frost.side2 _) (p.shade.ref.world.side2 _)

variable {t : ℋ ℝ} (far : Follows t atTop)
include far

lemma long (R : ℝ) : Ev (R ≤ Side.outer.sign * (t - birth g 0 z)) := by
  have h : Ev (R ≤ t + -birth g 0 z) := tendsto_atTop.mp (far.atTop_add p.start.neg) R
  simpa only [Side.sign, one_mul, sub_eq_add_neg] using h

lemma late : Ev (birth g 0 z ≤ t) := by
  simpa only [Side.sign, one_mul, sub_nonneg] using p.long far 0

lemma segment : Ev (Segment (g .outer) (birth g 0 z) t (hatch g z) (tube 1)) := by
  evt [p.shade.tour, p.late far] with q ht
  exact q.flap ht

lemma cv_end {z₁ : Phase 3} (c : Cv (dir (tail g z t)) z₁) :
    Cv (dflow (g .outer) (birth g 0 z) t (hatch g z)) z₁ := by
  apply c.congr_ev
  evt [p.shade.tour, p.late far] with q ht
  exact (congrArg dir (q.unfold_tail ht)).symm

lemma align : ∃ θ ∈ shell 3, Cv (dir (tail g z t)) (horLift .outer sphereH 0 θ) := by
  obtain ⟨w, -, -, cw⟩ := phase_compact (p.shade.ball_through .outer (p.late far))
    (p.shade.ne_through .outer (p.late far))
  have ref := p.shade.ref.world
  obtain ⟨θ, m, e⟩ := (p.weak t).enter (ref.hor2 _) (ref.attractor _).attracts
    (p.segment far) (p.long far) (b₁ := 0) (by simp) (p.cv_end far cw)
  exact ⟨θ, m, e ▸ cw⟩

lemma mode (hL : Lives g₀ both z₀) {θ} (hm : θ ∈ shell 3)
    (ct : Cv (dir (tail g z t)) (horLift .outer sphereH 0 θ)) :
    ∃ (w : ℋ (Phase 3)), Ev (Mode g h z t w) ∧
      ∃ w₀ : Phase 3, w₀.1 ≠ 0 ∧ Cv w w₀ ∧
        ∃ v, w₀ = fderiv ℝ (horLift .outer sphereH 0) θ v := by
  -- Pick a perturbation of the birth vector (projectively).
  obtain ⟨v₀, m, n⟩ := hL
  have cw : Ev (Window g .outer 0 (birth g 0 z) z) := .all le_rfl
  have start := p.shade.cv_birth
  obtain ⟨v, hv, cv⟩ := p.shade.lifts_relay .outer start cw p.shade.lifts_fast _ m
  have fr := p.shade.glaze.freezes .outer
  have cmp := p.shade.glaze.outer
  have att := p.shade.ref.world.attractor .outer
  have ch := p.shade.cv .outer start cw
  have nf := (att.fast_dir (birth g₀ 0 z₀)
    (p.shade.ref.ball_through (s := .outer) le_rfl)
    (p.shade.ref.ne_through (s := .outer) le_rfl) v₀).not.mpr n
  -- Propagate; it survives since birth limit was not fast.
  have hfst := fr.horizontal_fst cmp att start ch (fun _ _ => mem_univ _) cv nf
    (p.segment far) (p.long far)
  let w : ℋ (Phase 3) := fderiv ℝ (dflow (g .outer) (birth g 0 z) t) (hatch g z) v
  have ne : Ev (w ≠ 0) := hfst.mono fun h e => h (congrArg Prod.fst e)
  obtain ⟨w₀, nw, lim⟩ := exists_cv_norm ne

  -- The normalized limit is tangent to the cap lift.
  obtain ⟨u, e⟩ := fr.horizontal cmp att start ch (fun _ _ => mem_univ _) cv nf
    (p.segment far) (p.long far) (p.weak t) att (b₁ := 0) (by simp) (p.cv_end far ct)
    (fun _ _ => mem_univ _) (r := ‖w‖⁻¹) (lim.congr_ev ((p.segment far).mono fun s => by
      rw [Corr.diff_id _ s.flows.ne_dflow, fderiv_dir_of_tangent s.flows.freq_dflow
        (s.flows.ddflow_tangent v)]))
  have hor := p.shade.ref.world.hor2 .outer
  have hn := ne_zero_of_mem_shell hm
  change w₀ = fderiv ℝ (horLift .outer (both .outer) 0)
    (ang (horLift .outer (both .outer) 0 θ).1) u at e
  rw [hor.ang_lift (mem_univ _) hn, ang_of_mem hm] at e
  refine ⟨_, ?_, w₀, ?_, lim, u, e⟩
  · evt [p.shade.tour, p.runs, p.late far, hv] with q r ht hv
    exact q.mode ht r hv _
  · rw [e] at nw ⊢
    exact detect hor hn nw

omit far

lemma testing : Testing g₀ z₀ g h z :=
  ⟨p.runs, p.start, p.finite, p.align, fun l _ far => p.mode far l⟩

end Flyby

/-! ### Obtain a Flyby -/

namespace SwingInput
variable {g₀ : Pair} {pole₀ : ℝ → Phase 3} {N target drift : X 3}
  {g : ℋ Pair} {h : ℋ (Side → Horizon)} {pole : ℋ (ℝ → Phase 3)}
  {μ : ℋ ℝ}
  (i : SwingInput g₀ N target drift g h pole μ)
include i

lemma still (hn : N ∈ shell 3) : Ev (Still g h N pole) := by
  evt [i.bi, i.css, i.sol, i.fixed] with w c s e
  refine ⟨w, hn, fun a L => (c a L).1, e _, fun t => ?_⟩
  have seg := s.mono (subset_univ (uIcc 0 t))
  have pe : horLift .inner (h .inner) t = horLift .inner (h .inner) 0 := by
    simpa using (c .inner t).2.lift .inner 0
  unfold throne
  rw [← e, seg.flows.dflow_dir, dflow, seg.flow_eq, e, pe, e]

lemma fly (a : Still g₀ both N pole₀) {x : X 3} {f : ℝ → Phase 3}
    (p : RudderArc g₀ both pole₀ 0 x 0 f) (he : Exits g₀ 0 (f 1)) :
    ∃ F : ℋ (ℝ → Phase 3), Ev (RudderArc g h pole 0 x 0 F) ∧ Flyby g₀ (f 1) g h (F 1) := by
  have st := i.still a.north
  have glaze := glaze_zero a.world i.bi i.cmp
    ⟨1, i.css.mono fun c => ⟨1, ⟨zero_lt_one, le_rfl⟩, fun s => (c s 1).1⟩⟩
  have t : Cv ((0 : ℝ) - 0) 0 := by simp
  have cs : Cv (dir (pole 0)) (dir (pole₀ 0)) := by
    rw [a.fixed]
    exact (glaze.frost.cv_lift .inner t (Cv.constC N) (ne_zero_of_mem_shell a.north)).congr_ev
      (st.mono fun b => b.fixed.symm)
  obtain ⟨F, pF, cv⟩ := glaze.steer t cv_const cv_const p cs (by simp)
  have cF := cv_const.nearC (cv 1 (.all right_line))
  have s : Shadow g₀ both g h (fun _ => Corr.id) 0 univ 0 (f 1) 0 (F 1) :=
    ⟨glaze, he, (p.helm a.world right_line).proj, fun _ _ => mem_univ _, t,
      cF.dirC (p.ne right_line), pF.mono fun h => h.ne right_line⟩
  refine ⟨F, pF, s, cF, ?_, fun B => ?_⟩
  · evt [st, pF, s.tour] with a p q
    exact a.run p q.exits
  · exact MetCmp.shift (i.cmp _) (i.css.mono fun c => (c _ _).1)

end SwingInput

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage
