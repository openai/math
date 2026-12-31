module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge.Picture
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-! # Ticket passage over a strict seed map -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge

open _root_.CategoryTheory DG CategoryTheory.Langlands.Form LatticeModifications.Emission

variable {G H : Graph} (u : G.Map H)

def strictSignal : Signal G H where
  v := u.obj
  paths _ := Unit
  den _ _ := none
  num a _ := u.map a

abbrev sendTicket (a : Ticket G) : Ticket H := a.push (strictSignal u)

lemma sends_strict {X : Picture G} {Y : Picture H} {f : X.C ⟶ Y.C}
    (g : Nonempty (X.gen.post f.h ≅ Y.gen.pre u)) (a : Ticket G) :
    X.Sends Y f a (sendTicket u a) := by
  have full : (strictSignal u).Full := fun _ => ⟨()⟩
  let carry : (strictSignal u).Carry (Y.gen.pre u) Y.gen :=
    ⟨fun _ => Iso.refl _, fun _ _ => inferInstanceAs (IsIso (𝟙 _)), by
      intro _ _ a _
      exact (by simp : 𝟙 _ ≫ 𝟙 _ ≫ Y.gen.map (u.map a) ≫ 𝟙 _ = Y.gen.map (u.map a))⟩
  exact a.post_carry (C := X.C.triCat) (D := Y.C.triCat) f.exact full (carry.left g.some)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Wedge
