module

public import OAI.NumberTheory.Langlands.Spigot
public import OAI.NumberTheory.Langlands.ActionA.ModuleAction
public import OAI.NumberTheory.Langlands.AbelLength

/-!
# Rotor theorem API

Hypotheses: right module action which scales a length on an abelian category.
A hot multiplier yields an approximately matching Hall rectangle, hence
dominates any competing multiplier in linear-pencil tests.

`[RotorKit]` provides `RotorTheorem` (`hall`, `dominates`, `pencil`) under these hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

/-- A block triangular arrow with off-diagonal block from the first to the second. -/
def bip.lower {C : Ac} {X X' Z Z' : C}
    (a : Mor X Z) (b : Mor X' Z') (c : Mor X Z') : Mor (bip X X') (bip Z Z') :=
  bip.desc (bip.lift a c) (b ≫ₐ bip.inr)

universe u v
variable {N : Ac.{u}} {C : Ac.{v}} [Tensor N]

namespace ActionA

variable (S : ActionA C N) {X Z : C} {Y E F : N}

/-- Insert a multiplier as the right input of `f`. -/
def insert (g : Mor E (Y ⊗ₒ F)) (f : Mor (S X Y) Z) :
    Mor (S X E) (S Z F) :=
  S.map (aid X) g ≫ₐ (S.assoc ..).inv ≫ₐ S.map f (aid F)

/-- A pencil with one block depending linearly on a multiplier. -/
def pencil {X' Z' : C} (g : Mor E (Y ⊗ₒ F))
    (a : Mor X Z) (b : Mor X' Z') (f : Mor (S X Y) Z') :=
  bip.lower (S.map a (aid E)) (S.map b (aid F)) (S.insert g f)

/-- Append a carried factor `E` to `f`, presenting it on the input side
*before* `Y`. -/
def carried (f : Mor (S X Y) Z) (E : N) : Mor (S (S X E) Y) (S Z E) :=
  (S.assoc ..).hom ≫ₐ S.insert (tBraid ..).hom f

variable [Abel C]

/-- Scaling action as needed for the rotor theorem. -/
structure RotorSpec (r : N → ℝ) (ℓ : Length C ℝ) : Prop where
  rank : Spigot.IsRank r
  coherent : S.Coherent
  right_exact : ∀ Y, (S.right Y).Exact
  len (X : C) (Y : N) : ℓ (S X Y) = ℓ X * r Y

/-- Hall rectangle on a possibly extended pencil. -/
def Hall (f : Mor (S X Y) Z) (U : Sb X) (V : Sb Z) : Prop :=
  f.push ((S.right Y).sub U) ≤ V

end ActionA

/-- Rotor conclusions for a fixed hot `v` with carrier of rank one. -/
structure RotorTheorem [Abel C] (S : ActionA C N) (r : N → ℝ)
    (ℓ : Length C ℝ) {Y : N} (v : Spigot Y) : Prop where
  hall {X Z : C} (f : Mor (S X Y) Z) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : N) (U : Sb (S X E)) (V : Sb (S Z E)), 0 < r E ∧
      S.Hall (S.carried f E) U V ∧
      ℓ (S X E) - ℓ.sb U + ℓ.sb V ≤ (ℓ.rk (S.insert v.val f) + ε) * r E
  dominates {X Z : C} (f : Mor (S X Y) Z)
      {E F : N} (g : Mor E (Y ⊗ₒ F)) (hE : r E = 1) (hF : r F = 1) :
    ℓ.rk (S.insert g f) ≤ ℓ.rk (S.insert v.val f)
  pencil {X X' Z Z' : C} (a : Mor X Z) (b : Mor X' Z') (f : Mor (S X Y) Z')
      {E F : N} (g : Mor E (Y ⊗ₒ F)) (hE : r E = 1) (hF : r F = 1) :
    ℓ.rk (S.pencil g a b f) ≤ ℓ.rk (S.pencil v.val a b f)

/-- Rotor theorem, uniformly over categories. -/
class RotorKit : Prop where
  rotor {N : Ac.{u}} {C : Ac.{v}} [Tensor N] [Abel C] {S : ActionA C N}
      {r : N → ℝ} {ℓ : Length C ℝ} (spec : S.RotorSpec r ℓ)
      {Y : N} {v : Spigot Y} (hv : v.Rotor r) :
    RotorTheorem S r ℓ v

end OAI.NumberTheory.Langlands
