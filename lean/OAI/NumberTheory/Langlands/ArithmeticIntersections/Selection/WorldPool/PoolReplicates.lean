module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.WorldPool
public import OAI.NumberTheory.Langlands.EN.ReplicationAPI
public import OAI.NumberTheory.Langlands.EN.SwapDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Selector.Flip

/-!
# Replication of selected states

Simultaneously for generic, local, heights and specialization.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.WorldPool

open EN Lab Filter

variable {K L : LabelKit} {R : Grid K L} {V : Type}
    {W : World L V} (P : WorldPool R W)

private def motions (i : Axis) : Motions P.world
  | .gen => P.gen.selector.motion i
  | .loc v => (P.loc v).selector.motion i

private theorem preserves
    (hh : ∀ {A} (e : Gate A A) (x : State W.gen A), W.height (push e x) = W.height x)
    (i : Axis) :
    Preserves P.world (motions P i) where
  sun {A B} v x := by
    let S := P.gen.selector
    let T := (P.loc v).selector
    have k (x : State P.world.gen (A.prod B)) :
        T.rep 1 (P.world.sun v x) = W.sun v (S.rep 1 x) :=
      (P.stable v).rep_solar 1 x
    change P.world.sun v ((S.motion i).left x) = (T.motion i).left _
    apply T.injective 1
    erw [k,S.rep_left,T.rep_left,k,(W.sun v).map_push]
  height {A B} x := by
    have k (x : State P.world.gen (A.prod B)) :
        P.world.height x = W.height (P.gen.selector.rep 1 x) := by
      rw [show P.gen.selector.rep 1 x = _ from P.gen.rep_one x]; rfl
    change P.world.height ((P.gen.selector.motion i).left x) = _
    erw [k,k,P.gen.selector.rep_left,hh]

public theorem replicates [ReplicationResults]
    (hg : SwapSplit W.gen) (hl : ∀ v, SwapSplit (W.loc v))
    (hh : ∀ {A} (e : Gate A A) (x : State W.gen A), W.height (push e x) = W.height x) :
    Replicates P.world := by
  apply replicates_of_flips _ cocountable (motions P) (preserves P hh)
  intro p
  cases p with
  | gen => exact P.gen.selector.flips hg
  | loc v => exact (P.loc v).selector.flips (hl v)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.WorldPool
