module

public import OAI.NumberTheory.EffectiveVojta.Patch.PrincipalOpens
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Properness of the exceptional set

The complement of the proposed exceptional set is nonempty exactly when the
corresponding polynomial system is solvable over an algebraically closed field.
The choice of that extension field does not affect the criterion.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta.CutSolver

/-- Quantifier-free condition for a point (coordinates) outside a cut. -/
@[expose] def Off (k : Coeff) (q : EqPatch) (p : Poly)
    {F : Type} [Field F] (β : F) (xs : List F) : Prop :=
  k.eval β = 0 ∧ q.Holds β xs ∧ p.eval β xs ≠ 0

/-- Validity criterion for a cut. -/
@[expose] def Valid (k : Coeff) (q : EqPatch) (p : Poly) : Prop :=
  ∃ β : AlgebraicClosure ℚ, ∃ xs, Off k q p β xs

variable {X : Scheme.{0}} {K : Type} [Field K] [NumberField K] {π : X ⟶ Sp K}
  {P : Patch π} {α : K} {k : Coeff} {q : EqPatch}
  (hα : k.Represents α) (hq : q.Encodes α P) (p : Poly)

include hα hq

lemma off_iff {F : Type} [Field F] [CharZero F] (β : F) (xs : List F) :
    Off k q p β xs ↔
    ∃ (_ : Algebra K F) (x : X.pt F), algebraMap K F α = β ∧
      π.pt x = Sp.pt (algebraMap K F) ∧ P.coord x = xs ∧ x.support ∈ P.outside α p := by
  constructor
  · rintro ⟨hβ, he, hp⟩
    obtain ⟨i, rfl⟩ := hα.lift β hβ
    let := i.toAlgebra
    obtain ⟨x, h, hx, rfl⟩ := (hq.2 xs).mp he
    exact ⟨inferInstance, x, rfl, h, rfl, (P.mem_outside _ _ h).mpr ⟨hx, hp⟩⟩
  · rintro ⟨i, x, rfl, h, rfl, hm⟩
    obtain ⟨hx, hp⟩ := (P.mem_outside _ _ h).mp hm
    exact ⟨hα.eval_map _, (hq.2 _).mpr ⟨x, h, hx, rfl⟩, hp⟩

variable [LocallyOfFiniteType π]

lemma exists_off_iff (F : Type) [Field F] [CharZero F] [IsAlgClosed F] :
    (∃ β : F, ∃ xs, Off k q p β xs) ↔ (P.outside α p : Set X).Nonempty := by
  constructor
  · rintro ⟨β, xs, ho⟩
    obtain ⟨_, x, -, -, -, hx⟩ := (off_iff hα hq p _ _).mp ho
    exact ⟨x.support, hx⟩
  · intro h
    let := (IsAlgClosed.lift : K →ₐ[ℚ] F).toRingHom.toAlgebra
    obtain ⟨x, hx⟩ := π.exists_geom_of_locallyClosed (Sp.pt (algebraMap K F))
      h (P.outside α p).isOpen.isLocallyClosed
    exact ⟨_, _, (off_iff hα hq p _ _).mpr ⟨inferInstance, x.1, rfl, x.2, rfl, hx⟩⟩

lemma valid_iff : Valid k q p ↔ (P.outside α p : Set X).Nonempty :=
  exists_off_iff hα hq p _

end OAI.NumberTheory.EffectiveVojta.CutSolver
