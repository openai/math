module

public import OAI.NumberTheory.BSD.C11.Script.Grading
public import OAI.NumberTheory.BSD.C11.A.Twin.Defs
public import OAI.NumberTheory.BSD.C11.A.Twin.CanPad
public import OAI.NumberTheory.BSD.C11.A.Bridge.Net

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11
open ShaFiniteness

/-- Fee update by grading, using the same equation on sheets of all words. -/
def FeeUpdate {M : Stage} [M.Tensor] [M.Full]
    {ι J : Type} [PartialOrder J] [Fintype J] {X Y : M.Obj}
    (S : Script X ι) {m : Mural J X Y}
    (b : Book m) (q : J → QHerm ι) (β : ℝ)
    (fee : (w : Word X ι) → Sheet w.obj → QCol w.axis → ℝ)
    (fee' : (w : Word Y ι) → Sheet w.obj → QCol w.axis → ℝ) : Prop :=
  ∀ (w : Duo X Y ι) (t : Sheet w.right.obj) (x : QCol w.axis),
    let a := Sheet.copies w.left.obj t.idx
    ∀ n, (b.mur w).Columns a t (.refl _) n →
      Bridge.cost (((S.col w.left).d a).probe x) β (fee w.left a x)
        n.net.grading ((fun j => -(w.shifts q j).eval x) ∘ n.net.idxEquiv.symm) =
        fee' w.right t x

/-- Simultaneous realizations transfer through grading. -/
class TwinGrading : Prop where
  grade {G : PhaseGroup} {D : Deck G} {I : Type}
    {s : D.Story} {E : D.Shop I}
    {ι J : Type} [Fintype ι] [PartialOrder J] [Fintype J]
    {X Y : E.M.Obj} {S : Script X ι} {T : Script Y ι}
    {m : Mural J X Y} {b : Book m} {q : J → QHerm ι}
    {β : ℝ}
    {fee : (w : Word X ι) → Sheet w.obj → QCol w.axis → ℝ}
    {fee' : (w : Word Y ι) → Sheet w.obj → QCol w.axis → ℝ}
    (pad : CanPad s) (back : E.Flashback s)
    (g : S.Grading T b q) (hβ : 0 < β)
    (cf : FeeUpdate S b q β fee fee')
    {t : Twins false E ι X} (good : t.Good S)
    (claims : t.Claims S) (weaves : t.Weaves S β fee) :
    ∃ v : Twins true E ι Y, v.Good T ∧ v.Claims T ∧ v.Weaves T β fee'

end OAI.NumberTheory.BSD.C11
