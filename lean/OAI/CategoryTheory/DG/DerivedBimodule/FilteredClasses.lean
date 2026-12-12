import OAI.CategoryTheory.DG.DerivedBimodule.Layers
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
Refinements of filtrations pass to marked equivalence classes.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BigradedDG.Morita.Pointed

variable {A B C : BigradedDG.Morita.DGAlgebra}

def HasRefinement (x y : MarkedClass A B) (e : ℕ → ℕ → MarkedClass A B) : Prop :=
  DerivedBimodule.HasRefinement (X := alg A) (Y := alg B) x y e

lemma HasRefinement.prepend {x y : MarkedClass B C} {e} (w : MarkedClass.HasRefinement x y e)
    (p : MarkedClass A B) :
    MarkedClass.HasRefinement (p ⋈ₘ x) (p ⋈ₘ y) (fun n d => p ⋈ₘ e n d) :=
  DerivedBimodule.HasRefinement.prepend (X := alg A) (Y := alg B) (Z := alg C) w p

variable {P Q : BigradedDG.Morita.PointedBimodule A B () ()} {e : ℕ → ℕ → MarkedClass A B}

lemma HasRefinement.refinementData (w : MarkedClass.HasRefinement P.toPointedAlgebraHom
      Q.toPointedAlgebraHom e) :
    ∃ r : BigradedDG.Morita.PointedFiltration P Q, ∀ n d, (r.layer n d).zeroMark = e n d :=
  DerivedBimodule.HasRefinement.refinementData (X := alg A) (Y := alg B) w

def RelativeBound (x : MarkedClass A B) (n : ℤ) : Prop := x.rep.bimodule.ShiftsBound n

def LowerBound (x : MarkedClass A B) (n : ℤ) : Prop := x.rep.bimodule.VanishesBelow n

variable {n m : ℤ}

lemma relativeBound_iff : P.toPointedAlgebraHom.RelativeBound n ↔ P.bimodule.ShiftsBound n := by
  obtain ⟨e⟩ := eq_iff.mp P.toPointedAlgebraHom.rep_eq
  exact ⟨fun h => h.equiv e.map, fun h => h.equiv e.map.symm⟩

lemma lowerBound_iff : P.toPointedAlgebraHom.LowerBound n ↔ P.bimodule.VanishesBelow n := by
  obtain ⟨e⟩ := eq_iff.mp P.toPointedAlgebraHom.rep_eq
  exact ⟨fun h => h.equiv e.map, fun h => h.equiv e.map.symm⟩

lemma relativeBound_zero {M : BigradedDG.Morita.Bimodule A B} :
    M.zeroMark.RelativeBound n ↔ M.ShiftsBound n :=
  relativeBound_iff

lemma lowerBound_zero {M : BigradedDG.Morita.Bimodule A B} :
    M.zeroMark.LowerBound n ↔ M.VanishesBelow n :=
  lowerBound_iff

lemma RelativeBound.compose {x : MarkedClass A B} {y : MarkedClass B C} (h : x.RelativeBound n)
    (k : y.RelativeBound m) :
    (x ⋈ₘ y).RelativeBound (n+m) := by
  rw [← x.rep_eq, ← y.rep_eq, ← comp_eq, relativeBound_iff]
  exact BigradedDG.Morita.Bimodule.ShiftsBound.comp h k

lemma Corepresentable.relativeBound {x : MarkedClass A B} (h : x.Corepresentable) :
    x.RelativeBound 0 := by
  obtain ⟨p, rfl, c⟩ := h
  rw [relativeBound_iff]
  intro M s h
  rw [add_zero]
  have g : BigradedDG.Morita.ConeBound s (p.pairRight M) :=
    BigradedDG.Morita.ConeBound.of_bij (c.barPairing_bij ..)
  exact fun _ _ => g.vanishesBelow (h () ())

lemma RelativeBound.prepend {y : MarkedClass B C} (k : y.RelativeBound n) {x : MarkedClass A B}
    (h : x.Corepresentable) :
    (x ⋈ₘ y).RelativeBound n := by
  simpa only [zero_add] using h.relativeBound.compose k

end

end OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass
