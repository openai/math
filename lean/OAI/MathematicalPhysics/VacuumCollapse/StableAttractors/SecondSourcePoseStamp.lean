module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Pull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.PoseAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullLinear

-- internal

/-!
# Inverse change jet for a slice

Only the value, velocity and acceleration of pose (a `PoseStamp`)
are needed to compute the inverse change jet of the aligning chart on
the entire slice. We model on a quadratic through time zero to see this
calculation (`snap`) depends smoothly on those three inputs and spatial
coordinates. Thus arbitrarily high spatial derivatives are available too.
`TimedStamp` keeps the time as well, so `mark` can give the full
spacetime location along with the inverse change jet.

Used in VelocityWave for finite dependence of wave slots;
also in Aug for the augmented evolution estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Source

open Wave
open scoped Accelerate FastAdditive

/-- Value, velocity and acceleration of pose. -/
abbrev PoseStamp (c : Config) := Pose c × Pose c × Pose c

variable {c : Config} {p q : ℝ → Pose c} {t : ℝ}

namespace PoseStamp

def of (p : ℝ → Pose c) (t : ℝ) : PoseStamp c :=
  (p t, deriv p t, deriv (deriv p) t)

lemma jet_iff (hp : CAt 2 p t) (hq : CAt 2 q t) :
    JEq t 2 p q ↔ of p t = of q t := /-impl-/ by
  have e (f : ℝ → Pose c) : pd () f = deriv f := funext (pd_real f)
  simp only [of, Prod.mk.injEq, ← e]
  constructor
  · exact fun h => ⟨h.value, h.jets [()] (by simp), h.jets [(), ()] (by simp)⟩
  · rintro ⟨a, b, c⟩
    refine ⟨hp, hq, ?_⟩
    intro w hw
    match w with
    | [] => exact a
    | [_] => exact b
    | [_, _] => exact c
    | _::_::_::_ => norm_cast at hw

def quad (j : PoseStamp c) (t u : ℝ) :=
  j.1 + (u-t) • j.2.1 + ((u-t)^2/2) • j.2.2

section
variable (j : PoseStamp c) (t : ℝ)

lemma center : quad j t t = j.1 := by simp [quad]

lemma quad_reg : CAt ⊤ (quad j t) t := /-impl-/ by unfold quad CAt; fun_prop

lemma roundtrip : of (quad j t) t = j := /-impl-/ by
  have d (u) : deriv (quad j t) u = j.2.1 + (u-t) • j.2.2 := by
    have h := (hasDerivAt_id' u).sub_const t
    have v := ((h.smul_const j.2.1).const_add j.1).add (((h.pow 2).div_const 2).smul_const j.2.2)
    exact v.deriv.trans (by simp)
  refine Prod.ext (center j t) (Prod.ext ?_ ?_)
  · exact (d t).trans (by simp)
  · change deriv (deriv (quad j t)) t = j.2.2
    rw [funext d]
    refine ((((hasDerivAt_id' t).sub_const t).smul_const j.2.2).const_add j.2.1).deriv.trans ?_
    exact one_smul _ _

lemma hasDerivAt : HasDerivAt (quad j t) j.2.1 t := /-impl-/ by
  have h := (j.quad_reg t).diff le_top
  exact h.hasDerivAt.congr_deriv (congrArg (fun a => a.2.1) (j.roundtrip t))
end

def bridge (j : PoseStamp c) (t : ℝ) := chart (j.quad t)

lemma bridge_pt (j : PoseStamp c) (t : ℝ) (x : X 3) :
    bridge j t (X.cons t x) = X.cons t (j.1.fwd x) := /-impl-/ by
  simp [bridge, chart, center]

/-- Inverse change jet at the corresponding spatial point (any slice time). -/
def snap (j : PoseStamp c) (x : X 3) := invChange (j.bridge 0) (X.cons 0 x)

lemma snap_bridge (j : PoseStamp c) (t : ℝ) (x : X 3) :
    invChange (bridge j t) (X.cons t x) = snap j x := /-impl-/ by
  have shift (y : X 4) : bridge j t (X.cons t 0 + y) = X.cons t 0 + bridge j 0 y := by
    simp [bridge, chart, quad, ← X.cons_add]
  have h (y : X 4) : jac (bridge j t) (X.cons t 0 + y) = jac (bridge j 0) y := by
    unfold jac
    rw [← fderiv_comp_add_left, funext shift, fderiv_const_add]
  rw [show X.cons t x = X.cons t 0 + X.cons 0 x by rw [← X.cons_add, add_zero, zero_add]]
  unfold snap invChange changeJet pd
  rw [h, ← fderiv_comp_add_left, funext h]

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq.invChange {φ ψ : X 4 → X 4} {x} (e : JEq x 2 φ ψ) :
    Wave.invChange φ x = Wave.invChange ψ x := /-impl-/ by
  have j : JEq x 1 (jac φ) (jac ψ) :=
    .pi fun i => .pi fun d => (e.pd d (m := 1) (by decide)).post (p := fun a => a i)
      (contDiffAt_pi.mp contDiffAt_id i)
  exact congrArg Change.invert (Prod.ext j.value (funext fun i => j.jets [i] (by simp)))

lemma snap_of (x : X 3) (hp : CAt 2 p t) (hv : (p t).Valid) :
    invChange (chart p) (X.cons t x) = (of p t).snap x := /-impl-/ by
  rw [← snap_bridge _ t]
  have e : JEq (X.cons t x 0) 2 p ((of p t).quad t) := by
    rw [X.cons_zero]
    exact (jet_iff hp ((quad_reg _ _).lower le_top)).mpr (roundtrip (of p t) t).symm
  have ht : CAt 2 (fun y => y 0) (X.cons t x) := contDiffAt_pi.mp contDiffAt_id _
  have h := (e.pre (p := fun y : X 4 => y 0) ht).prodMk (.refl X.contDiff_tail.contDiffAt)
  have v : (p (X.cons t x 0)).Valid := by simpa using hv
  apply JEq.invChange
  exact ((JEq.refl ht).prodMk (h.post ((v.smooth_fwd _).lower le_top))).post
    X.contDiff_cons.contDiffAt

lemma snap_ok {j : PoseStamp c} (hv : j.1.Valid) (x : X 3) :
    CAt ⊤ (Function.uncurry snap) (j, x) ∧
      (j.snap x).1.det ≠ 0 ∧ (j.snap x).time := /-impl-/ by
  let y := X.cons 0 x
  let φ (j : PoseStamp c) := j.bridge 0
  have hy : y 0 = 0 := X.cons_zero ..
  have v : (j.quad 0 (y 0)).Valid := by simpa [hy, center] using hv
  have hb : CAt ⊤ (Function.uncurry φ) (j, y) := by
    have t : CAt ⊤ (fun q => q.2 0) (j, y) := contDiffAt_pi.mp contDiffAt_snd _
    have q : CAt ⊤ (fun q => q.1.quad 0 (q.2 0)) (j, y) := by unfold quad CAt; fun_prop
    have r := q.prodMk (X.contDiff_tail.contDiffAt.comp _ contDiffAt_snd)
    exact CAt.thenPost (t.prodMk (CAt.thenPost r (v.smooth_fwd _))) X.contDiff_cons.contDiffAt
  have hq : CAt 1 (j.quad 0) (y 0) := by rw [hy]; exact (quad_reg j 0).lower le_top
  have hd := (chart_det hq v).ne'
  refine ⟨?_, ?_, (changeJet_time (chart_reg hq v).diff1
    (Filter.Eventually.of_forall (chart_time _))).invert hd⟩
  · let J (j) := jac (φ j)
    have h : CAt ⊤ (Function.uncurry J) (j, y) :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun k =>
        contDiffAt_pi.mp (hb.pds_joint [k] le_top) i
    have hc : CAt ⊤ (fun q => changeJet (φ q.1) q.2) (j, y) :=
      h.prodMk (contDiffAt_pi.mpr fun i => h.pds_joint [i] le_top)
    have hy' : CAt ⊤ (fun q => (q.1, X.cons 0 q.2)) (j, x) :=
      contDiffAt_fst.prodMk (X.contDiff_cons.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_snd))
    exact hy'.thenPost (hc.thenPost (cAt_change_invert hd))
  · change (jac (chart _) y).inv.det ≠ 0; simpa using hd

end PoseStamp

abbrev TimedStamp (c : Config) := ℝ × PoseStamp c

namespace TimedStamp

def of (p : ℝ → Pose c) (t : ℝ) : TimedStamp c :=
  (t, PoseStamp.of p t)

/-- Location with inverse chart jet. -/
def mark (z : TimedStamp c) (x : X 3) : X 4 × Change :=
  (X.cons z.1 (z.2.1.fwd x), z.2.snap x)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq.timedStamp (e : JEq t 2 p q) :
    of p t = of q t :=
  Prod.ext rfl ((PoseStamp.jet_iff e.left e.right).mp e)

lemma mark_of {x : X 4} (hr : CAt 2 p (x 0)) (hv : (p (x 0)).Valid) :
    (of p (x 0)).mark x.tail = (chart p x, invChange (chart p) x) := /-impl-/ by
  refine Prod.ext rfl ?_
  have e := PoseStamp.snap_of x.tail hr hv
  rw [X.cons_tail] at e; exact e.symm

lemma mark_ok {z : TimedStamp c} (hv : z.2.1.Valid) (y : X 3) :
    CAt ⊤ (Function.uncurry mark) (z, y) ∧
      (z.mark y).2.1.det ≠ 0 ∧ (z.mark y).2.time := /-impl-/ by
  have h := PoseStamp.snap_ok hv y
  have f : CAt ⊤ (fun q => (q.1.2.1, q.2)) (z, y) :=
    contDiffAt_fst.snd.fst.prodMk contDiffAt_snd
  have s : CAt ⊤ (fun q => (q.1.2, q.2)) (z, y) := contDiffAt_fst.snd.prodMk contDiffAt_snd
  have x := CAt.thenPost (contDiffAt_fst.fst.prodMk (f.thenPost (hv.smooth_fwd y)))
    X.contDiff_cons.contDiffAt
  exact ⟨x.prodMk (s.thenPost h.1), h.2⟩

end TimedStamp
end Source

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
