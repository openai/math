module

public import OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates.PeriodTile
public import OAI.AlgebraicGeometry.ZilberPink.Period.LimitedSize

/-!
# A predicate stable under pairing

Generic input on the arithmetic side of the period argument.
It gives a criterion on native instruments, closed under pairing,
to feed to the geometric preparation argument.
On such an instrument the predicate applies also to internal versions,
and (on sufficiently good worlds) in every arity determined by a
standard natural.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates

open Period OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

abbrev Predicate := [M : World] → [Arith M] → InternalSystem → Prop

@[expose] def Stable (R : Predicate) : Prop :=
  ∀ᵂ M, ∀ (A B : InternalSystem) (k : ★ FI) (e : ★ (k ≃ (A.i ⊕ B.i))),
    ☆(A.X.Good) → ☆(B.X.Good) → LimitedSize A → LimitedSize B →
    R A → R B → R ☆(A.pair B k e)

@[expose] def Native (R : Predicate) : Qualification :=
  fun {i} X => ∀ᵂ M, R ☆(SystemData.mk i X)

abbrev Glue [M : World] (A B : InternalSystem) (k : ★ FI) := ★ (k ≃ (A.i ⊕ B.i))

theorem Stable.pairs {R : Predicate} (h : Stable R) : Pairs (Native R) := by
  unfold Stable at h
  unfold Pairs Native
  intro i j k X Y e hx hy rx ry
  eventually M =>
  obtain ⟨z,hz⟩ : ∃ z : Glue ☆(SystemData.mk i X) ☆(SystemData.mk j Y) ☆k, ☆(z = e) := by
    transfer
    exact ⟨e,rfl⟩
  have pair := ‡h ☆(SystemData.mk i X) ☆(SystemData.mk j Y) ☆k z
    (by transfer; exact hx) (by transfer; exact hy)
    (‡(limitedSize_fixed ⟨i,X⟩ hx)) (‡(limitedSize_fixed ⟨j,Y⟩ hy)) (‡rx) (‡ry)
  refine (congrArg (fun A => R A) ?_).mp pair
  transfer [hz]
  rw [hz]; rfl

end OAI.AlgebraicGeometry.ZilberPink.DegreeEstimates
