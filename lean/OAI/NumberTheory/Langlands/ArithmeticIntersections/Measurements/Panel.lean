module

public import OAI.NumberTheory.Langlands.WireSys.DoubleSpec
public import OAI.NumberTheory.Langlands.WireSys.WireFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kite

/-!
# The literal center identity, on a panel of objects

A panel with a center, two wings, and a gate. Add also two
spectators. Feed flags from the wings, watch how they move under
the gate and form their pairwise positive spans.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

/-- A center C, wings X and Y packed into Z, whole panel
packed into M, gate on M. -/
structure Panel {K : Ac} [Tensor K] (C X Y Z M : K) where
  pair : IsoA (X ⊗ₒ Y) Z
  roof : IsoA (C ⊗ₒ Z) M
  gate : IsoA M M

namespace Panel

variable {K : Ac} [Tensor K] {C X Y Z M H : K}
  (p : Panel C X Y Z M) (W : WireSys K)

open Kite

/-- Left-wing injection onto doubly spectated panel (both spectators H). -/
def lhs (H : K) :
    RankHom (W.pred (H ⊗ₒ X)) (W.pred ((H ⊗ₒ H) ⊗ₒ Z)) :=
  (W.rankIso ((IsoA.refl _).tensor p.pair)).comp
    ((W.rkCyl12 Y).comp (W.fore H))

def rhs (H : K) : RankHom (W.pred (H ⊗ₒ Y)) (W.pred ((H ⊗ₒ H) ⊗ₒ Z)) :=
  (W.rankIso ((IsoA.refl _).tensor p.pair)).comp
    ((W.rkCyl13 X).comp (W.aft H))

def up (A : K) : RankHom (W.pred (A ⊗ₒ Z)) (W.pred (A ⊗ₒ M)) :=
  (W.rankIso ((IsoA.refl _).tensor p.roof)).comp (W.rkCyl13 C)

variable [W.Complete]

def beam {A : K} (z : W.Silk (A ⊗ₒ Z)) (a : Weights) : W.Silk (A ⊗ₒ M) :=
  let f := (p.up W _).mapScore2 z
  ray f (W.slide ((IsoA.refl _).tensor p.gate) f) a

def left (x : W.Silk (H ⊗ₒ X)) := p.beam W ((p.lhs W _).mapScore2 x)
def right (y : W.Silk (H ⊗ₒ Y)) := p.beam W ((p.rhs W _).mapScore2 y)

/-- The interchange law. -/
def Splits (H : K) : Prop :=
  ∀ (x x' : W.Silk (H ⊗ₒ X)) (y y' : W.Silk (H ⊗ₒ Y)) (a a' b b' : Weights),
    (p.left W x a + p.right W y b) + (p.left W x' a' + p.right W y' b') =
      (p.left W x a + p.left W x' a') + (p.right W y b + p.right W y' b')

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
