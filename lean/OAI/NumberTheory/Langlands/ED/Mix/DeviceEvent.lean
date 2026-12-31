module

public import OAI.NumberTheory.Langlands.ED.Mix.Deck
import OAI.NumberTheory.Langlands.ED.Mix.RotateSpan

/-!
# Cylinder reduction with events

Use mover compatibility only for the finitely many relations required, assumed
rational; motions' landing will ensure this.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {d e : Type} [Fintype d] [Fintype e]
variable {R S : Arith}

/-- The mixed pipe with a spectator wire. The last argument is a probe for
the **complement** of the right event. -/
@[instance_reducible]
def Pipe.event (L : Shape d e) (X : RelDiagram d S) (Y : RelDiagram e S) (P : S.Bundle)
    (p : Probe ((X 0).tensor P)) (c : Probe (P.tensor (Y 0))) : Pipe L S where
  X := X.tensor P
  Y := Y
  p := (tRight _).relMap p
  c := (tAssoc ..).hom.asRel ≫ᵣ (tLeft _).relMap c ≫ᵣ (tAssoc ..).inv.asRel

namespace Device

variable {W : Ac.{0}} [Tensor W]
variable (F : TFun W R.B) (G : TFun W S.B)
variable {L : Shape d e} (T : Pattern L)
variable (X : RelDiagram d R) (Y : RelDiagram e S) (P : W)
variable (p : Probe ((X 0).tensor (F.bundle P))) (c : Probe ((G.bundle P).tensor (Y 0)))

@[instance_reducible]
def event : Device F G T.N where
  X0 := X 0
  X := X (up L.left)
  P := P
  Y := Y 0
  Y1 := Y (up L.right)
  p := p
  first k j := (tRight _).relMap (X.rel (T.f k j))
  second i k := (tLeft _).relMap (Y.rel (T.g i k))
  c := c

variable {F G} {m : AddMap R S} {M : m.Mover F G}

theorem event_match (h : M.Valid)
    (hr : ∀ k j, ((X 0).bip (X (up L.left))).Rational (X.rel (T.f k j)).sb) :
    ((event F G T X Y P p c).cylinder.patch M).Match
      ((Pipe.event L (X.post m) Y (G.bundle P) (M.rotate _ _ P P p) c).patch T) := by
  refine Link.connect (h := h) {
    a := exitDeck (stay m G P (X 0)) _
    b := exitDeck (stay m G P (X (up L.left))) _
    z := exitDeck (stay m G P (X (up L.left))) _
    left := front_entry h _ _ (gate_rotate h p) (Y 0)
    f := fun k j => ?_
    right := rear_base _ _ c
    g := fun i k => rear_entry _ (Y.rel (T.g i k)) }
  have e := gate_rotate (P := P) (X := X 0) (X' := X (up L.left)) h
    ((tRight (F.bundle P).gen).relMap (X.rel (T.f k j)))
  rw [rotate_whisker h _ _ _ _ (hr k j)] at e
  exact front_entry h _ _ e (Y 0)

end Device
end OAI.NumberTheory.Langlands.ED.Mix
