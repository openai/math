module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Window
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Pull
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TwistWidth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2.Rect

open Log

attribute [local instance 2000] Preorder.smallCategory


variable {A P S R : Type*} [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
  [Controls P] [Controls S] [ControlsFlip S]
  [Ring R] {r : P} {L : Plot R} {M : Support A R}
  [Mass P ℝ] [ControlsMass P] [ControlsLattice P]
  [Mass S ℝ] [ControlsMass S]
  {d : Stage} {I ι : Type} [Finite I] {b : Budget ι}

omit [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S] [Controls S] [ControlsFlip S]
  [Mass S ℝ] [ControlsMass S] in
theorem offset_at [IsOrderedAddMonoid S] [SeamFlip S] [Nulls S]
    [Controls S] [ControlsFlip S] [Mass S ℝ] [ControlsMass S]
    {I ι : Type} [Finite I] {b : Budget ι} (s : SeamTuple I (Ctrl b.u S)) (j : ι) (i : I) :
    s.offset i j = (atSeam j s).offset i := by
  cases nonempty_fintype I
  simp only [SeamTuple.offset, finsum_eq_sum_of_fintype, Ctrl.sum_apply]
  rfl

namespace WindowLaw
variable {W : ScalarCore (d.layout A S r) L M}

/-- Family implies pointwise. -/
theorem here (h : WindowLaw d W) (k : I ↪ A) (s : d.Rows I S) :
    BoxLaw s.val.offset ((hereWin d W k).obj s) := by
  let b : Budget Unit := .basic 0
  let k' : Unit → I ↪ A := fun _ => k
  let S' : SeamTuple I (Ctrl b.u S) := {
    atPair i j := Ctrl.const b.u (s.val i j)
    diagonal i := Ctrl.ext (funext fun _ => s.val.diagonal i)
    symm i j := Ctrl.ext (funext fun _ => s.val.symm i j) }
  let s' : d.Rows I (Ctrl b.u S) := ⟨S', Stage.ok_ctrl.mpr fun _ => s.2⟩
  let f : P →o Ctrl b.u P := ⟨Ctrl.const _,fun _ _ h _ => h⟩
  let r₀ : ℝ →+o Ctrl b.u ℝ := ⟨Ctrl.const _,fun _ _ h _ => h⟩
  have g (i) : Align (s.val.offset i) (s'.val.offset i) f r₀ :=
    ⟨fun t => ⟨Ctrl.ext (funext fun _ => t.inf_eq),Ctrl.ext (funext fun _ => t.sup_eq)⟩,
      fun a => Ctrl.ext <| funext fun _ => congrArg (mass a + ·) (offset_at s'.val _ i),
      fun _ => Ctrl.ext (funext fun _ => rfl)⟩
  exact ((h.vp b k' s').post (VP.evalOver ())).pull (f := fun _ => f) (s := fun _ => r₀) g

theorem raw (h : WindowLaw d W) (k : I ↪ A) (s : d.Rows I S) :
    BoxLaw s.val.offset ((rawWin d W k).obj s) :=
  (h.here k s).post (RawOver.forget _)

end WindowLaw

namespace RectLaw
variable {W : ScalarCore (RectLayout A S r) L M}

theorem window (h : RectLaw W) : WindowLaw .rect W where
  vp b k s := by
    rcases s with ⟨s,e⟩
    change s = 0 at e; subst s
    simpa only [SeamTuple.offset_zero] using! h b k

theorem raw (h : RectLaw W) (k : I ↪ A) : BoxLaw 0 (rawRect W k) := by
  simpa only [SeamTuple.offset_zero] using h.window.raw k ⟨0,rfl⟩

end RectLaw

end BSD.P2.Rect

end OAI.NumberTheory.BirchSwinnertonDyer
