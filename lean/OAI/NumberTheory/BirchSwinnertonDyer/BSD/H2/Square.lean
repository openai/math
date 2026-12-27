module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.GatesBasic

/-!
# Doubling labels
The braided endofunctor `Label.square`. The anchor rules hold for a pulled
back double-label device (`Device.Coil.square`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory MonoidalCategory
open BSD.P2.Count

namespace BSD.H2
namespace Label
variable {σ : Option Scale}

@[instance_reducible] def square (σ : Option Scale) : Label σ ⥤ Label σ where
  obj A := A ⊗ A
  map f := f ⊗ₘ f
  map_id _ := rfl
  map_comp _ _ := rfl

instance (σ : Option Scale) : (Label.square σ).Braided where
  ε := (λ_ _).inv
  η := (λ_ _).hom
  μ A B := (shuffle4 A A B B).hom
  δ A B := (shuffle4 A B A B).hom
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  δ_natural_left _ _ := rfl
  δ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl
  oplax_associativity _ _ _ := rfl
  oplax_left_unitality _ := rfl
  oplax_right_unitality _ := rfl
  ε_η := rfl
  η_ε := rfl
  μ_δ _ _ := rfl
  δ_μ _ _ := rfl
  braided _ _ := rfl

theorem square_μ (A B : Label σ) :
    Functor.Monoidal.μIso (Label.square σ) A B = shuffle4 A A B B := rfl

end Label
open Label (Map square)

namespace Device
variable {σ : Option Scale} {X : Device (Label σ)}

def doubleMap {A B : Label σ} (f : Map A B) : Map (A ⊗ A) (B ⊗ B) :=
  fun n a => (f n a.1, f n a.2)

variable {A B : Label σ}

theorem square_displacement (f : Map A B)
    (x : X.pt (A ⊗ A)) (y : X.pt (B ⊗ B)) :
    displacement (X := X.pull (Label.square σ)) x f y =
      displacement x (doubleMap f) y := by
  change dist
    ((Label.square σ).mapIso (Label.S f) ◃ shuffle4 .. ◃ (x ⊗ₛ y))
    (shuffle4 .. ◃ (x ⊗ₛ y)) = _
  rw [← act_trans, show shuffle4 .. ≪≫ (Label.square σ).mapIso (Label.S f)
      = Label.S (doubleMap f) ≪≫ shuffle4 .. from rfl,
      act_trans, dist_act]
  rfl

theorem EA.square {c : X.Family} (h : EA c) : EA (c.pull (Label.square σ)) := by
  intro A B C f g x
  rw [square_displacement, square_displacement]
  exact h (doubleMap f) (doubleMap g) x

theorem Control.square {c d : X.Family} (h : Control c d) :
    Control (c.pull (Label.square σ)) (d.pull (Label.square σ)) := by
  intro A B g
  let p := c (A ⊗ A) ⊗ₛ d (B ⊗ B)
  change (Label.square σ).mapIso (Label.control g) ◃ shuffle4 .. ◃ p =
    shuffle4 A A B B ◃ p
  let g' (n) (a : (A ⊗ A) n) : Equiv.Perm ((B ⊗ B) n) :=
    Equiv.prodCongr (g n a.1) (g n a.2)

  rw [← act_trans, show shuffle4 .. ≪≫ (Label.square σ).mapIso (Label.control g)
      = Label.control g' ≪≫ shuffle4 .. from rfl,
      act_trans, act_inj]
  exact h g'

theorem Coil.square {S : Set ℝ} {c : ℝ → X.Family} (h : Coil S c) :
    Coil S (fun t => (c t).pull (Label.square σ)) where
  coherent t ht := (h.coherent t ht).pull _
  control hs ht hle := (h.control hs ht hle).square
  ea t ht := (h.ea t ht).square

/-- Obvious map on states. -/
def double (x : X.pt A) : (X.pull (Label.square σ)).pt A :=
  X.ten x x

theorem double_act (e : A ≅ B) (x : X.pt A) :
    double (e ◃ x) = e ◃ double x :=
  (X.act_tensor e e x x).symm

theorem double_ten (x : X.pt A) (y : X.pt B) :
    double (x ⊗ₛ y) = double x ⊗ₛ double y :=
  (act_shuffle4 x x y y).symm

theorem Coherent.double {c : X.Family} (h : Coherent c) (A : Label σ) :
    c.pull (Label.square σ) A = Device.double (c A) :=
  h.tensor A A

end Device
end BSD.H2

end OAI.NumberTheory.BirchSwinnertonDyer
