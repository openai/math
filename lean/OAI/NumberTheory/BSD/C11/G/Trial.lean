module
public import OAI.NumberTheory.BSD.C11.G.Accord
public import OAI.NumberTheory.BSD.C11.G.Receipt
public import OAI.NumberTheory.BSD.C05.Energy.EI

/-!
# A finite stage for moment comparison

For each finite stage of the W construction we need a certain construction of a
modified middle and relations between it and a graded master object.
This file packages what is needed at that stage independently of the
underlying gradings, frames, etc.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR Paints ShaFiniteness Stage Obj Plane

variable {β : Set.Ioc (0 : ℝ) 1} {C : Stage} [C.Full] {V : C.Obj}

/-- Master object V, already graded; four distinguished marks,
four crossing maps; also an initial middle H (only one test on H here)
and two Euler forms. -/
structure Platform (β : Set.Ioc (0 : ℝ) 1) (V : C.Obj) where
  D : PlaneDegree β V.Cut
  mark : Bool → Bool → V.Cut
  cross : Bool → Bool → V ⟶ₒ V
  H : C.Obj
  pre : Degree H.Cut
  middle : (twoInk β).Euler
  both : (twoInk β).Euler

/-- A modified middle X, degree E; joint master degree F; relations L. -/
structure Trial (flip : Bool) (p : Platform β V) (k K : ℝ) where
  X : C.Obj
  E : PlaneDegree β X.Cut
  F : PlaneDegree β (V ×ₒ X).Cut
  vol : X.vol = p.H.vol
  pair : Pairing p.D E F
  ei : E.EI p.middle
  mixed : F.EI p.both
  zero : E.dm ⊤ = 0
  L : Bool → Bool → (V ×ₒ X).Cut
  pattern : Pattern p.mark p.cross X.vol L
  reg : ∀ i j, F.reg (L i j)
  good : ∀ i j, 0 ≤ F.dm (L i j)
  receipt : Receipt p.pre (E.pp (A flip))
    ((inr ..).comap (L true false)) ((snd ..).map (L true false)) k K

/-- Existence at all penalties. -/
def Platform.Ready (flip : Bool) (p : Platform β V) : Prop :=
  ∀ k K, 0 ≤ k → k < K → Nonempty (Trial flip p k K)

end OAI.NumberTheory.BSD.C11.G
