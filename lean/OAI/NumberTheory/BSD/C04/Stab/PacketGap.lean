module

public import OAI.NumberTheory.BSD.C04.Wall.Defs
public import OAI.NumberTheory.BSD.Cat.Qlen

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD
open ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj
open HeckeWeil.AR

namespace WallAct
variable {ι : Type} [Finite ι] {C : Stage}
  {X : Herm ι ℚ → C.Obj} (D : WallAct WallPos.weight X)

/--
Local test: quotients with packet dimensions, normal direction `v`
where padding already gives injections on quotients, transverse pair
respecting the cuts and satisfying cover.
-/
structure TransverseTest (S : Herm ι ℚ → Prop) (U : ∀ A, (X A).Cut)
    (v : Col ι) (w w' : Wall ι) (c d : ℝ) : Prop where
  transverse : ¬ v.Parallel w.col
  alt : w.Alt w'
  d_nonneg : 0 ≤ d
  normal {A} : S A → ∀ t : ℚ, S (A + t • v.sq ℚ)
  ray {A} : S A → ∀ t : ℚ, S (A + t • w.sq ℚ)
  vol {A} : S A →
    qlen (U A) = c * A.delta * min 1 (d / (A.span (v.vec ℚ)))
  comap_normal {A} (h : S A) (t : Thick ℚ) {B} (e : A + t.val • v.sq ℚ = B) :
    ((D.single (v.wall 0) t).run A B).comap (U B) = U A
  map {A} (h : S A) (t : Thick ℚ) {B} (e : A + t.val • w.sq ℚ = B) :
    ((D.single w t).run A B).map (U A) ≤ U B
  map' {A} (h : S A) (t : Thick ℚ) {B} (e : A + t.val • w.sq ℚ = B) :
    ((D.single w' t).run A B).map (U A) ≤ U B
  cover {A} : S A → D.CoverAt w w' A

/-- Exact pullback (injections on quotients). -/
def Pulls (S : Herm ι ℚ → Prop) (U : ∀ A, (X A).Cut) (w : Wall ι) : Prop :=
  ∀ {A} (_ : S A) (t : Thick ℚ) {B} (_ : A + t.val • w.sq ℚ = B),
    ((D.single w t).run A B).comap (U B) = U A

end WallAct

class PacketPullGap : Prop where
  pulls {ι : Type} [Finite ι] {C : Stage} [C.Strict]
      {X : Herm ι ℚ → C.Obj} {D : WallAct WallPos.weight X}
      {S U v w w' c d} :
    D.TransverseTest S U v w w' c d → D.Pulls S U w

theorem WallAct.TransverseTest.pulls [PacketPullGap]
    {ι : Type} [Finite ι] {C : Stage} [C.Strict]
    {X : Herm ι ℚ → C.Obj} {D : WallAct WallPos.weight X}
    {S U v w w' c d} (h : D.TransverseTest S U v w w' c d) :
    D.Pulls S U w :=
  PacketPullGap.pulls h

end OAI.NumberTheory.BSD
