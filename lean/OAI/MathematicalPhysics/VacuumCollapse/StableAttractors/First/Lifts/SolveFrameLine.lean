module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameFreeze
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Local -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleSecant

-- internal

/-!
# Local response

In `Solve.Lift` we work on smooth (or finite-order) test profiles,
before nonlocal reduction. A background pair (Scene) sets a local
response function `res` on those profiles. We use it for limits as
well, on punctured-space windows, not assuming periodicity.

Here: the fifth-order regular frame class used there, continuity of
response, and verification of linearity on
test profiles via `Frame.derr_lin` (`Cycle.Secant`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts

set_option autoImplicit false
open scoped Accelerate FastAdditive FastGear

open Gear First.Frame
open Red (Temp)

variable {ι : Type}

/-- A background and a reference metric. -/
abbrev Scene := Frame × Met

def Temporal (x : Scene) := Temp x.1.g ∧ Temp x.2

structure Live (x : Scene) : Prop where
  reg : C 5 x
  temporal : Temporal x

abbrev res (x : Scene) (h : Frame) := x.1.response x.2 h

structure Test (h : Frame) : Prop where
  reg : C 5 h
  symm : h.g.Symm

variable {h j : Frame} {x : Scene}

lemma Test.zero : Test 0 := ⟨c_zero, Met.Symm.zero⟩

lemma Test.add (a : Test h) (b : Test j) : Test (h + j) :=
  ⟨a.reg.add b.reg, a.symm.add b.symm⟩

lemma Test.smul (a : Test h) (c : ℝ) : Test (c • h) :=
  ⟨a.reg.smul _, a.symm.smul _⟩

lemma Test.sum {s : Finset ι} {u : ι → Frame} (hu : ∀ i ∈ s, Test (u i)) :
    Test (∑ i ∈ s, u i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero hu

-- Symmetry is convenient for linearization identities; it's also closed.

lemma close_symm {n : ℕ∞} {v : ℋ Met} {v' : Met} (hf : Freeze n v v') (hv : Ev v.Symm) :
    v'.Symm :=
  Met.Symm.closed.mem_of_tendsto hf.cv_field hv

lemma Live.freeze {v : ℋ Frame} {y : ℋ Scene} (hx : Live x) (hy : Freeze 5 y x)
    (ht : Ev (Temporal y)) (hv : Freeze 5 v h) (hs : Ev v.g.Symm) :
    Freeze 0 (res y v) (res x h) :=
  (hy.fst.lower (by decide)).response (ht.mono fun a => a.1) hx.temporal.1
    (hy.snd.lower (by decide)) (ht.mono fun a => a.2) hx.temporal.2
    (hv.lower (by decide)) hs (close_symm hv.metric hs)

lemma Live.c (hx : Live x) (a : Test h) : C 0 (res x h) :=
  (hx.freeze hx.reg.freeze (Ev.all hx.temporal) a.reg.freeze (Ev.all a.symm)).reg₀

/-- Linearity of the local response on test profiles. -/
lemma Live.lin (hx : Live x) (a : Test h) (b : Test j) (s t : ℝ) :
    res x (s • h + t • j) = s • res x h + t • res x j := /-impl-/ by
  have reg {u : Frame} (p : Test u) : C 1 (x.1.derr u).2.1 :=
    ((hx.reg.freeze.fst.lower (by decide)).derr (n := 1) (Ev.all hx.temporal.1) hx.temporal.1
      (p.reg.freeze.lower (by decide)) (Ev.all p.symm) p.symm).snd.fst.reg₀
  have hz : Red.Z x.2 (s • (x.1.derr h).2.1 + t • (x.1.derr j).2.1) =
      s • Red.Z x.2 (x.1.derr h).2.1 + t • Red.Z x.2 (x.1.derr j).2.1 :=
    funext fun y => Red.Z_lin _ _ ((reg a).2 y) ((reg b).2 y)
  have l : (2 : ℕ∞) ≤ 5 := by decide
  simp only [res, response, Frame.derr_lin hx.temporal.1 (hx.reg.fst.lower l)
    (a.reg.lower l) (b.reg.lower l) a.symm b.symm, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, hz]
  refine Prod.ext ?_ rfl
  simp only [Prod.fst_add, Prod.smul_fst, smul_add]
  exact add_add_add_comm ..

lemma Live.smul (hx : Live x) (a : Test h) (c : ℝ) : res x (c • h) = c • res x h := by
  simpa only [zero_smul, add_zero] using hx.lin a a c 0

lemma Live.zero (hx : Live x) : res x 0 = 0 := by
  simpa only [zero_smul] using hx.smul Test.zero 0

lemma Live.add (hx : Live x) (a : Test h) (b : Test j) : res x (h + j) = res x h + res x j := by
  simpa only [one_smul] using hx.lin a b 1 1

lemma Live.sum (hx : Live x) {s : Finset ι} {w : ι → Frame} (hw : ∀ i ∈ s, Test (w i)) :
    res x (∑ i ∈ s, w i) = ∑ i ∈ s, res x (w i) :=
  map_sum_on Test (res x) Test.add Test.zero hx.add hw

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts
