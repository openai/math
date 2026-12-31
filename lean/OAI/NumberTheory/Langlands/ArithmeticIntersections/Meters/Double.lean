module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Drawer

/-!
# Flattening two layers of echoes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Measurements Drawer

variable (I K : Type) [Finite I] [Finite K]

abbrev Power (A : Lab finiteKit) : Lab finiteKit := Lab.ofFinite (I → A)
abbrev Double (A : Lab finiteKit) := Power I (Power K A)

namespace Belt

variable {D : Type} [Finite D] (B : Belt D)

/-- Slot view. -/
def duplex (A : Lab finiteKit) (s : ℕ) :
    (B.register (Double I K A)).flat s ≃
      ((d : D) → B.index s d × (I × K) → A) :=
  ((B.plot _).see s).trans {
    toFun := fun w d a => w d a.1 a.2.1 a.2.2
    invFun := fun w d i j k => w d (i,j,k)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }

end Belt

def Drawer.center (J : ℕ) (P : Spool) (A : Lab finiteKit) (s : ℕ) :
    ((phys J P).register (Double I K A)).flat s ≃ (P.index s × (I × K) → A) :=
  ((phys J P).duplex I K A s).trans {
    toFun := fun w => w none
    invFun := fun w => (fun | none => w | some _ => fun i => i.1.elim)
    left_inv := fun _ => funext (by rintro (_|_); rfl; exact funext fun i => i.1.elim)
    right_inv := fun _ => rfl
  }

def Drawer.outer (J : ℕ) (w : ℝ) (A : Lab finiteKit) (s : ℕ) :
    ((ordinary J w).register (Double I K A)).flat s ≃
      ((j : Fin J) → (ordinary J w).index s (some j) × (I × K) → A) :=
  ((ordinary J w).duplex I K A s).trans {
    toFun := fun w j => w (some j)
    invFun := fun w => (fun | none => fun i => i.1.elim | some j => w j)
    left_inv := fun _ => funext (by rintro (_|_); exact funext fun i => i.1.elim; rfl)
    right_inv := fun _ => rfl
  }

namespace Epoch

variable {p : ℕ} [Fact p.Prime] {N : Type} {r : Epoch p N}

lemma belt_double {D : Type} [Finite D] (B : Belt D) (A : Lab finiteKit)
    (x : D → r.Clip (fun _ => A)) (s) :
    belt B (Double I K A) (fun d => echo I (echo K (x d))) s =
      ⨆ d, ⨆ i, (x d s).pull (fun w => B.duplex I K A s w d i) := by
  simp only [belt_eq,iSup_prod]
  refine iSup_congr fun d => iSup_congr fun i => Eq.trans (pull_echo I (echo K (x d)) s _)
    (iSup_congr fun _ => pull_echo K (x d) s _)

lemma phys_double (J) (P : Spool) (A : Lab finiteKit)
    (x : r.Clip (fun _ => A)) (s) :
    belt (phys J P) (Double I K A) (fun _ => echo I (echo K x)) s =
      ⨆ i, (x s).pull (fun w => center I K J P A s w i) := by
  rw [belt_double]
  exact le_antisymm
    (iSup_le (by rintro (_|_); exact le_rfl; exact iSup_le fun i => i.1.elim))
    (le_iSup_of_le none le_rfl)

lemma ordinary_double (J) (w : ℝ) (A : Lab finiteKit)
    (x : Drawer J → r.Clip (fun _ => A)) (s) :
    belt (ordinary J w) (Double I K A) (fun d => echo I (echo K (x d))) s =
      ⨆ j, ⨆ i, (x (some j) s).pull (fun z => outer I K J w A s z j i) := by
  rw [belt_double]
  apply le_antisymm
  · apply iSup_le
    rintro (_|j)
    · exact iSup_le fun i => i.1.elim
    · exact le_iSup_of_le j le_rfl
  · exact iSup_le fun j => le_iSup_of_le (some j) le_rfl

end Epoch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
