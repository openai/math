module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Pull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.VelocityAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Jump -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.ChartAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAugMeasures -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.Contact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack -- internal
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import Mathlib.Analysis.Calculus.TangentCone.Pi -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondTailPlayPull

/-!
# Varying the pullback

The aligned tensor (not just component functions) is used for
the packet reading. The first variation includes the physical
Lie derivative by the chart motion, and satisfies linearized
contact alignment.

Here the nonlinear
plays are augmented solutions (`Solves`). Besides specializing the
formulas to slabs, we give:

* `LinWith.residual`: tangent slot equation. The error is stationary
  along the affine variation; we don't need to integrate the nonlinear
  dynamics.
* `LinWith.contacts`: tangent alignment. We evaluate skew on the
  actual curve of aligned metrics (pose action applied to slot error).
  Stationarity means vanishing contact slots of the linearized
  Hamiltonian (at fixed rates); differentiating these slots is valid
  by a regularity margin over the reading order.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false
public section
noncomputable section

open scoped Source.Config

open ER Set Wedge Filter Topology
open scoped Accelerate
open Tail Tail.Pull -- internal

variable {c : Source.Config}

theorem linPull_zero (p : Play c) : p.linPull 0 = 0 := /-impl-/ by
  funext z
  unfold Play.linPull Play.lin
  simp only [smul_zero, add_zero, deriv_const', Pi.zero_apply]

namespace Solves
variable {p : Play c} (hp : p.Solves)
include hp

theorem linPull_shift (x : Run c ℝ) (m : ℤ) :
    p.linPull (x.shift (m*p.L)) = ER.shift (m*p.L) (p.linPull x) := /-impl-/ by
  have hg : Cyl.Periodic p.g (m*p.L) := by
    have e := Function.Periodic.zsmul hp.periodic.g m
    rwa [← Int.cast_smul_eq_zsmul ℝ, ← X.cons_smul, smul_zero] at e
  funext z
  unfold ER.shift Play.linPull Play.lin
  congr 1
  funext a
  symm
  apply pull_translate
  · intro t
    change (p.slots _ + a • x.slots _).1.1 = _
    rw [hp.periodic.slots.int_mul m]
    rfl
  · intro w
    change p.g _ + a • x.g _ = _
    rw [hg]
    rfl

variable {I : Set ℝ} {x y : Run c ℝ} {z : X 4}

theorem linPhi_support (x : Run c ℝ) (hs : 0.04 ≤ ‖X.tail z - Cyl.focus‖) :
    p.linPhi x z = 0 := /-impl-/ by
  have hv := hp.charts.pose_valid (z 0)
  have hc : ContinuousAt (fun t => (line p 0 x t).pose (z 0)) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  rw [← line_zero p 0 x] at hv
  have e : (fun t => (line p 0 x t).phi z) =ᶠ[𝓝 0] fun _ => z := by
    filter_upwards [hc.eventually hv.eventually] with t ht
    rw [Play.phi, Source.chart, ht.fwd_support _ hs, X.cons_tail]
  exact e.deriv_eq.trans (deriv_const _ _)

variable (hx : p.Reg I c.W x)
include hx

theorem linPhi_reg : COn c.W (p.linPhi x) {u | u 0 ∈ I} := /-impl-/
  fun _ hz => lin_phi_reg (hp.charts.pose_valid _)
    (hp.sol.reg.slots _ trivial) (hx.slots _ hz)

variable [c.Ready]

theorem linPull_reg :
    COn ↑(c.W - 1 : ℕ) (p.linPull x) (p.slab I) := /-impl-/
  fun _ hz => (spot hp hx hz).pull_reg c.two_W (by budget c [])

variable (hz : z ∈ p.slab I)
include hz

/-- The physical formula (Eulerian variation plus chart motion). -/
theorem linPull_eq :
    p.linPull x z = pullTen p.phi
      (x.g + JPhys (fun q => -q 0) p.g (p.linPhi x ∘ p.psi)) z := /-impl-/
  (Pull.lo hp hx hz).phys le_rfl

theorem linPull_smul (a : ℝ) :
    p.linPull (a • x) z = a • p.linPull x z := /-impl-/ by
  simpa using (lo hp hx hz).combo (lo hp hx hz) a 0

theorem linPull_add (hy : p.Reg I c.W y) :
    p.linPull (x + y) z = p.linPull x z + p.linPull y z := /-impl-/ by
  simpa using (lo hp hx hz).combo (lo hp hy hz) 1 1

theorem linPull_sub (hy : p.Reg I c.W y) :
    p.linPull (x - y) z = p.linPull x z - p.linPull y z := /-impl-/ by
  simpa [sub_eq_add_neg] using (lo hp hx hz).combo (lo hp hy hz) 1 (-1)

theorem linPull_congr (hy : p.Reg I c.W y) (hi : UniqueDiffWithinAt ℝ I (z 0))
    (h : p.Same I x y) :
    p.linPull x z = p.linPull y z := /-impl-/ by
  have a := lo hp hx hz
  have b := lo hp hy hz
  have hk : (1 : ℕ∞) ≤ 2 := by decide
  have e (w : X 4) (hw : w 0 ∈ I) : p.linPhi x w = p.linPhi y w := by
    have hv := hp.charts.pose_valid (w 0)
    simp only [Play.linPhi_eq _ hv, Play.displace, h.slots hw]
  have hu : UniqueDiffWithinAt ℝ (Set.pi {0} (fun _ => I)) z := by
    apply UniqueDiffWithinAt.pi; simpa only [mem_singleton_iff, forall_eq] using hi
  have ef := hu.eq (a.linPhi.diff hk).hasFDerivAt.hasFDerivWithinAt
    ((b.linPhi.diff hk).hasFDerivAt.hasFDerivWithinAt.congr
      (fun w hw => e w (hw 0 rfl)) (e z hz.2))
  have ej : jac (p.linPhi x) z = jac (p.linPhi y) z := by unfold jac; rw [ef]
  simp only [a.formula le_rfl, b.formula le_rfl, a.linG_eq hk, b.linG_eq hk, e z hz.2,
    h.g ⟨z, hz, rfl⟩, ej]

end Solves

/-! ## Slot residual -/

open Source
section
open StableAttractors.Extensions
variable {p : Play c} {x : Run c ℝ} {u : Feed ℝ} {free : Bool}
  {I : Set ℝ} {t : ℝ}

/-- On an affine variation through a linearized solution, the residual of
the slot ODE is stationary to first order. -/
theorem LinWith.residual [c.Ready] (h : p.LinWith free I u x) (ht : t ∈ I)
    (hs : p.Valid) (hp : p.Solves) (ha : p.Settings) (hb : Good c p.rates) :
    let q (a : ℝ) := p.withVars (p.feed + a • u) (p.path + a • x)
    HasDerivAt (fun a => (q a).velocity t - deriv (q a).slots t) 0 0 := /-impl-/ by
  intro q
  have hreg : CAt (c.arity+1) x.g ((p.slots t).pose.event t) :=
    (h.reg.g _ ⟨_, ⟨hs.ray t, ht⟩, rfl⟩).lower c.arity_one_W
  have hv : HasDerivAt (fun a => (q a).velocity t) (p.linVelocity u x t) 0 :=
    linVelocity_hasDerivAt (hp.usable hs hb ha t) hreg u.speed (x.slots t)
  have hw : HasDerivAt (fun a => deriv (q a).slots t) (p.linVelocity u x t) 0 := by
    refine (hasDerivAt_affine (p.velocity t) _ _).congr_of_eventuallyEq
      (Eventually.of_forall fun a => ?_)
    exact ((hp.sol.slots t trivial).add ((h.slots t ht).const_smul a)).deriv
  exact (hv.sub hw).congr_deriv (sub_self _)

/-! ## Linearized alignment -/

-- begin internal
-- Smooth family of maps fixing zero: stationary at zero on a stationary argument.

private theorem stationary {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z v : ℝ → E} (hz : DifferentiableAt ℝ z 0) (hv : HasDerivAt v 0 0) (e : v 0 = 0)
    (f : E → E → E) (hf : DifferentiableAt ℝ (Function.uncurry f) (z 0, 0))
    (ho : ∀ᶠ x in 𝓝 (z 0), f x 0 = 0) :
    HasDerivAt (fun a => f (z a) (v a)) 0 0 := by
  have hu := hz.hasDerivAt
  have ha := hf.along_path (hu.prodMk hv) (Prod.ext rfl e)
  have hb := hf.along_path (hu.prodMk (hasDerivAt_const _ (0 : E))) rfl
  exact ha.congr_deriv (hb.unique ((hasDerivAt_const _ (0 : E)).congr_of_eventuallyEq
    (hz.continuousAt.eventually ho)))

-- Skew as action applied to the slot error; see Source.pose_skew.

private theorem skew_stationary [c.Ready] {q : ℝ → Play c}
    (h : Plot c.W q (X.cons t Cyl.focus))
    (he : deriv (q 0).slots t = (q 0).velocity t)
    (hv : HasDerivAt (fun a => (q a).velocity t - deriv (q a).slots t) 0 0)
    (ht : Temporal ((q 0).tensor ((q 0).ray t))) :
    HasDerivAt (fun a => skew c (q a).rates ((q a).aligned ∘ X.cons t)) 0 0 := by
  have hp : ((q 0).pose t).Valid := h.valid
  have hs : CAt 1 (fun z => (q z.1).slots z.2) (0, t) := h.slots.lower (by budget c [])
  refine (stationary (CAt.diff1 hs.left.fst.fst) hv.fst_val.fst_val
    (by rw [he, sub_self]; rfl)
    Pose.action ((hp.smooth_action 0).diff le_top) ?_).congr_of_eventuallyEq ?_
  · exact hp.eventually.mono fun _ h => (h.iso_apply 0).symm.trans (map_zero _)
  -- Prepare to apply pose_skew along the curve (nearby poses still valid,
  -- metric still temporal).
  have path : Tendsto (fun a => (a, (q a).ray t)) (𝓝 0) (𝓝 (0, (q 0).ray t)) :=
    tendsto_id.prodMk_nhds h.phi.left.continuousAt
  have hg : CAt (c.N+1) (fun z => (q z.1).tensor z.2) (0, (q 0).ray t) :=
    (h.g.lower (by budget c [])).clm unpackCLM
  filter_upwards [path.eventually (hg.ev (by simp)), path.eventually
      (hg.continuousAt.eventually ht.eventually),
    hs.left.fst.fst.continuousAt.eventually hp.eventually,
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (hs.ev (by decide))]
    with a hg ht hp hs
  have ht' := TemporalAt.of_symm hg.right (ht (unpack_symm _))
    (.of_forall fun _ => unpack_symm _)
  have e : deriv (q a).pose t = (deriv (q a).slots t).1.1 :=
    hs.right.diff1.hasDerivAt.fst_val.fst_val.deriv
  exact (pose_skew (p := (q a).pose) hs.right.fst.fst hp ht' (q a).rates).trans (by rw [e]; rfl)

-- Differentiating a stationary contact alignment. The tangent
-- contact Hamiltonian has vanishing axial slots.

private theorem zero_contacts {b : Cyl.Rates}
    {m : ℝ → X 4 → Mat 4} {dm : X 4 → Mat 4}
    (hg : CAt (c.N+2) (Function.uncurry m) (0, X.cons t Cyl.focus))
    (ht : Temporal (m 0 (X.cons t Cyl.focus)))
    (hd : ∀ᶠ z in 𝓝 (X.cons t Cyl.focus), HasDerivAt (fun a => m a z) (dm z) 0)
    (h : HasDerivAt (fun a => skew c b (m a ∘ X.cons t)) 0 0) :
    let df (z : Source.Stage) := fderiv ℝ (fun G => contact G z.2)
      (m 0 (X.cons t z.1)) (dm (X.cons t z.1))
    CAt (c.N+1) df pole ∧ read c df = 0 := by
  intro df
  let loc (u : Source.Stage) := X.cons t u.1
  have hl : CAt (c.N+2) loc pole := contDiffAt_const.xcons contDiffAt_fst
  have hs := CAt.thenPost (contDiffAt_fst.prodMk
    (CAt.thenPost (show CAt _ Prod.snd ((0 : ℝ), pole) from contDiffAt_snd) hl)) hg
  have hu : CAt (c.N+2) (fun p => (m p.1 (loc p.2), p.2.2)) (0, pole) :=
    hs.prodMk contDiffAt_snd.snd
  let f (a : ℝ) (u : Source.Stage) := contact (m a (loc u)) u.2
  have hc := contact_reg ht 0
  have hf : CAt (c.N+2) (Function.uncurry f) (0, pole) :=
    hu.thenPost (hc.lower le_top)
  have e : df =ᶠ[𝓝 pole] fun u => deriv (f · u) 0 := by
    filter_upwards [hl.continuousAt.eventually hd,
      hu.right.continuousAt.eventually ((hc.lower (le_top : (1 : ℕ∞) ≤ _)).ev (by decide))]
      with u h₁ h₂
    exact (h₂.left.diff1.along_path h₁ rfl).deriv.symm
  refine ⟨?_, (read_congr c e).trans (((hasDerivAt_read c hf).sub_const _).unique h)⟩
  exact CAt.congr ((hf.fderiv_fst le_rfl).right.clm_apply (CAt.const 1)) e

-- end internal

end

/-- Linearized alignment: packed pullback, vanishing axial contacts.
Here we vary at fixed rates. -/
theorem LinWith.contacts [c.Ready] {p : Play c} {x : Run c ℝ} {u : Feed ℝ}
    {free : Bool} {I : Set ℝ} (h : p.LinWith free I u x)
    (hs : p.Valid) (hp : p.Solves) (ha : p.Settings) (hb : Source.Good c p.rates)
    (hv : u.speed = 0) {t} (ht : t ∈ I) :
    let f (z : Source.Stage) := fderiv ℝ (fun G => contact G z.2)
      (ER.tensor p.pull (X.cons t z.1)) (ER.tensor (p.linPull x) (X.cons t z.1))
    CAt (c.N+1) f pole ∧ read c f = 0 := /-impl-/ by
  have H := spot hp h.reg (z := X.cons t Cyl.focus) ⟨hs.ray t, ht⟩
  let q := line p u x
  let m (a : ℝ) := ER.tensor (q a).pull
  have plot := H.plot u
  have e : q 0 = p := line_zero p u x
  have em : m 0 = ER.tensor p.pull := congrArg (fun r => ER.tensor r.pull) e
  have room : (c.N : ℕ∞) + 2 + 1 ≤ c.W := by budget c []
  rw [← em]
  refine zero_contacts (b := p.rates) ((plot.pull room).clm unpackCLM)
    (em.symm ▸ (hp.pull_temporal (hs.ray t)).temporal) ?_ ?_
  · filter_upwards [(H.lower c.two_W).ev (by decide)] with w hw
    exact unpackCLM.hasFDerivAt.comp_hasDerivAt 0
      ((hw.plot u).pull (j := 1) le_rfl).left.diff1.hasDerivAt
  · have rates (a) : (q a).rates = p.rates := by
      change p.rates + a • u.speed = p.rates
      rw [hv, smul_zero, add_zero]
    have H' := skew_stationary (q := q) plot
      (by rw [e]; exact (hp.sol.slots t trivial).deriv)
      (h.residual ht hs hp ha hb)
      (by rw [e]; exact (hp.usable hs hb ha t).temporal)
    simp only [m, tensor_pull]
    simp only [rates] at H'
    exact H'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play
