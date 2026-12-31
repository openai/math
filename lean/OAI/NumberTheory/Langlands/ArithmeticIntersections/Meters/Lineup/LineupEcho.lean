module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup

/-!
# Lane products of F atoms
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Lineup

open Measurements Epoch Filter Cuts
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

variable {X : Type} [Finite X] [Nonempty X]
variable {x y : e.Clip (fun _ => X)} (I : Type) [Finite I]

lemma End.echo {m a} (h : End m x a) :
    End m (Epoch.echo I x) (fun s => Nat.card I * a s) where
  tame := h.tame.echo _
  price s := by
    let := Fintype.ofFinite I
    rw [Epoch.echo,family,price_crowd _ (fun _ => h.tame.clear s), EReal.toReal_coe]
    simp [h.price, Nat.card_eq_fintype_card]

lemma Letters.echo {a b v} (h : Letters x y a b v) :
    Letters (Epoch.echo I x) (Epoch.echo I y) (Nat.card I*a) (Nat.card I*b) (Nat.card I*v) where
  left := h.left.echo I
  right := h.right.echo I
  there := h.there.echo _
  back := h.back.echo _

end Lineup
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
