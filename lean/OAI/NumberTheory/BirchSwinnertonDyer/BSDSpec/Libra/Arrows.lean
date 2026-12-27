module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Grain
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Rational arrows

One chart at infinity and one at each prime. A rational arrow
with a mild growth condition (`QMap`) is pinned by its archimedean
component alone; thus one can state equations simply in that chart.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped TensorProduct

namespace BSDSpec.Libra

open Laurent Ports

variable {P : Plaza} {L : Alphabet P} {B : Board L ℝ}

/-- A mild growth condition (on one arrow). -/
def Mild {X Y : B.C} (f : X ⟶ Y) : Prop :=
  B.Weigh (fun _ : Unit => 0) (fun _ => 0) (fun _ => f)

variable (p : Nat.Primes) (X Y : Grain B)

def towerGroup : AddSubgroup (∀ n, X.red p n ⟶ Y.red p n) where
  carrier := {f | ∀ m n (h : m ≤ n), f n ≫ Y.cut p h = X.cut p h ≫ f m}
  zero_mem' _ _ _ := by simp
  add_mem' hf hg m n h := by simp [Preadditive.add_comp, Preadditive.comp_add, hf m n h, hg m n h]
  neg_mem' hf m n h := by simp [hf m n h]

/-- Compatible maps on reductions at `p`. -/
abbrev Tower := ↥(towerGroup p X Y)

/-- Maps at `p` up to denominator. -/
abbrev QTw := ℚ ⊗[ℤ] Tower p X Y

def Tower.id : Tower p X X :=
  ⟨fun _ => 𝟙 _, fun _ _ _ => by simp⟩

variable {p X Y} {Z : Grain B}

def Tower.q : Tower p X Y →+ QTw p X Y :=
  (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom

def Tower.comp : Tower p X Y →ₗ[ℤ] Tower p Y Z →ₗ[ℤ] Tower p X Z :=
  LinearMap.mk₂ ℤ
    (fun f g =>
      ⟨fun n => f.val n ≫ g.val n, fun m n h => by
        rw [Category.assoc, g.property m n h, ← Category.assoc, f.property m n h, Category.assoc]⟩)
    (fun _ _ _ => Subtype.ext <| funext fun _ => Preadditive.add_comp ..)
    (fun _ _ _ => Subtype.ext <| funext fun _ => Preadditive.zsmul_comp ..)
    (fun _ _ _ => Subtype.ext <| funext fun _ => Preadditive.comp_add ..)
    (fun _ _ _ => Subtype.ext <| funext fun _ => Preadditive.comp_zsmul ..)

/-- Composition in reading order, by base change. -/
def QTw.comp : QTw p X Y →ₗ[ℚ] QTw p Y Z →ₗ[ℚ] QTw p X Z :=
  (LinearMap.baseChangeHom ℤ ℚ _ _ ∘ₗ Tower.comp).liftBaseChange ℚ

variable (p X) in
def QTw.id : QTw p X X := Tower.q (Tower.id p X)

/-- \(p^n\) times an integral tower. -/
def QTw.Close (n : ℕ) (f : QTw p X Y) : Prop :=
  ∃ u : Tower p X Y, f = p.val ^ n • Tower.q u

/-- An arrow with mild growth, rational in the sense of **coming
from a lattice map after clearing a common denominator**. -/
structure QMap (X Y : Grain B) where
  arch : X.arch ⟶ Y.arch
  fin (p : Nat.Primes) : QTw p X Y
  weigh : Mild arch
  rational :
    ∃ d : ℕ, 0 < d ∧ ∃ m : X.Map Y, d • arch = m.arch ∧
      ∀ p, ∃ u : Tower p X Y, (∀ n, u.val n = m.red p n) ∧ d • fin p = Tower.q u

end BSDSpec.Libra

end OAI.NumberTheory.BirchSwinnertonDyer
