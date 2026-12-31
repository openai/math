module

public import OAI.NumberTheory.Langlands.AG.Space.PointValues
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Algebraically closed geometric points in positive characteristic. -/

public section
namespace OAI.NumberTheory.Langlands.AG.Space
open CategoryTheory

variable (p : ℕ) [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] {X : Space k}

lemma pointAlgPerfect (x : X.Pt) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : ZeroCast K p) (_ : PerfectRing K p)
      (_ : IsAlgClosed K) (y : X (CommAlgCat.of k K)), point y ⊥ = x := by
  induction x with | _ A x t =>
    let B := residueAlg t
    let K := AlgebraicClosure B
    have := ZeroCast.algebra k K p
    have := ZeroCast.charP K p
    let g : B ⟶ CommAlgCat.of k K := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B K)
    exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      X.map (toResidue t ≫ g) x, by simp [point_map]⟩

end OAI.NumberTheory.Langlands.AG.Space
