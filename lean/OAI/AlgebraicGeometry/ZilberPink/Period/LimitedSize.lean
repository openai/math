module

public import OAI.AlgebraicGeometry.ZilberPink.Period.Size
public import OAI.AlgebraicGeometry.ZilberPink.Period.InternalSystem
public import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Standard

/-!
# Simple resource bounds in nonstandard worlds
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Period

open OAI.NumberTheory.Transcendence
open Groups PeriodBounds MarkedSystems Matrix

open Nonstandard

@[expose] def LimitedSize [M : World] (A : InternalSystem) : Prop :=
  ∃ m : ★ ℕ, Standard m ∧ ☆(A.X.Size m)

theorem limitedSize_fixed (A : SystemData) (h : A.X.Good) : ∀ᵂ M, LimitedSize ☆A := by
  obtain ⟨m,hm⟩ := h.exists_size
  eventually M =>
  refine ⟨☆m, ‡(standard_fixed m), ?_⟩
  transfer; exact hm

theorem limitedSize_pair : ∀ᵂ M, ∀ {A B : InternalSystem}, LimitedSize A → LimitedSize B →
    ∀ (k : ★ FI) (e : ★ (k ≃ (A.i ⊕ B.i))), LimitedSize ☆(A.pair B k e) := by
  eventually M =>
  rintro A B ⟨m,hm,ha⟩ ⟨n,hn,hb⟩ k e
  refine ⟨_, (hm.add hn).add (hm.mul hn), ?_⟩
  transfer [ha, hb]
  exact ha.pair hb e

theorem LimitedSize.index : ∀ᵂ M, ∀ {A : InternalSystem}, LimitedSize A →
    Standard ☆(Fintype.card A.i) := by
  eventually M =>
  rintro A ⟨m,hm,ha⟩
  apply hm.of_le
  transfer [ha]
  exact ha.index

theorem LimitedSize.rank : ∀ᵂ M, ∀ {A : InternalSystem}, LimitedSize A →
    Standard ☆(Fintype.card A.X.n) := by
  eventually M =>
  rintro A ⟨m,hm,ha⟩
  apply hm.of_le
  transfer [ha]
  exact ha.rank

theorem LimitedSize.bud : ∀ᵂ M, ∀ {A : InternalSystem}, LimitedSize A →
    Standard ☆(A.X.bud) := by
  eventually M =>
  rintro A ⟨m,hm,ha⟩
  apply hm.of_le
  transfer [ha]
  exact ha.bud

theorem LimitedSize.finrank : ∀ᵂ M, ∀ {A : InternalSystem}, LimitedSize A →
    Standard ☆(Module.finrank ℚ A.X.H.E) := by
  eventually M =>
  rintro A ⟨m,hm,ha⟩
  apply hm.of_le
  transfer [ha]
  exact ha.finrank

end OAI.AlgebraicGeometry.ZilberPink.Period
