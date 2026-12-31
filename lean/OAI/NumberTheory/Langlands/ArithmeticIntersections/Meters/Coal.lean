module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Lineup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Floor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Epoch.Cloth

/-!
# Heat at a Floor tape
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

def mass (S : Floor) := S.dec.size ()

def slot (S : Floor) (s) : S.flat s ≃ S.dec.drawer () s :=
  (S.dec.openAt s).trans ⟨fun x => x (), fun x _ => x, fun _ => rfl, fun _ => rfl⟩

lemma size (S : Floor) : Shelf.HasSize S.flat (mass S) :=
  (S.dec.ok ()).congr fun s => (slot S s).symm

def cost (S : Floor) (x : ℝ) (s) := x * log (Nat.card (S.flat s))

variable (e)

lemma oven (S : Floor) (x : ℝ) :
    e.oven S (fun _ => x) = e.heat x := by
  funext s
  rw [Epoch.oven,weave_eq,iSup_unique]
  exact congrFun (e.heat_pull (slot S) x) s

variable [Nontrivial N] [VerticalSystem] [TestAPI]

lemma pay (S : Floor) {x} (hx : 0 ≤ x) : End norming (X := S.flat) (e.heat x) (cost S x) where
  tame := e.heat_tame (size S) hx
  price s := by rw [heat,price_fire _ _ hx, EReal.toReal_coe]; rfl

lemma tape (S : Floor) {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Pair norming (X := S.flat) (e.heat x) (e.heat y) (cost S x) (cost S y) (mass S * (x-y)^2) where
  left := pay e S hx
  right := pay e S hy
  there := e.heat_curve (size S) hx hy
  back := by rw [sub_sq_comm]; exact e.heat_curve (size S) hy hx

lemma letters (X : Type) [Finite X] [Nonempty X] {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Letters (X := fun _ => X) (e.heat x) (e.heat y)
      (x * log (Nat.card X)) (y * log (Nat.card X)) (log (Nat.card X)*(x-y)^2) where
  left := ⟨e.heat_letter X hx, fun _ => by rw [heat,price_fire _ _ hx, EReal.toReal_coe]⟩
  right := ⟨e.heat_letter X hy, fun _ => by rw [heat,price_fire _ _ hy, EReal.toReal_coe]⟩
  there := e.heat_letter_curve X hx hy
  back := by rw [sub_sq_comm]; exact e.heat_letter_curve X hy hx

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
