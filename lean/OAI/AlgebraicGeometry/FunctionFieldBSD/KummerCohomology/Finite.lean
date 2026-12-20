module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Tate
public import OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Coord
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness

/-!
# Finiteness of μ-cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Mu

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Function

structure FiniteCoh (ℓ : ℕ) (X : Scheme.{0}) : Prop where
  good : Good ℓ X
  level (n : ℕ) (i : ℤ) : Finite (H (ℓ^n) X i)

namespace FiniteCoh

variable {ℓ : ℕ} {X : Scheme.{0}}

section
variable (h : FiniteCoh ℓ X)
include h

lemma basic (i : ℤ) : Finite (H ℓ X i) := pow_one ℓ ▸ h.level 1 i

variable [Fact ℓ.Prime]

lemma finiteZ (i : ℤ) : Module.Finite ℤ_[ℓ] (HZ ℓ X i) :=
  finite_Z_of_level h.good (h.basic i)

lemma finiteQ (i : ℤ) : Module.Finite ℚ_[ℓ] (HQ ℓ X i) :=
  finite_Q_of_level h.good (h.basic i)

omit [Fact ℓ.Prime] in
lemma finiteBrTorsion : Finite (Modularity.TateModule.torsion (br X) ℓ) := by
  have := h.basic 2
  let f := fun x : H ℓ X 2 =>
    (⟨toBr ℓ X x, kill_toBr x⟩ : Modularity.TateModule.torsion (br X) ℓ)
  apply Finite.of_surjective f
  intro x
  obtain ⟨y,hy⟩ := (range_toBr h.good x.1).mp x.2
  exact ⟨y,Subtype.ext hy⟩

end

open OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces

variable {k : Type} [Field k] [IsAlgClosed k]

lemma of_et (s : X ⟶ Sp k) (h : (ℓ : k) ≠ 0) (e : EtaleRealization.IsFinite X ℓ) :
    FiniteCoh ℓ X where
  good := .of_field s h
  level n i := by
    obtain ⟨z⟩ := KummerRoot.nonempty_of_strict
      (show IsUnit ((ℓ^n : ℕ) : k) by rw [isUnit_iff_ne_zero, Nat.cast_pow]; exact pow_ne_zero n h)
    have := e.finite n i
    exact Finite.of_surjective _ (exp (z.sp.pull s) i).surjective

variable [EtaleRealization.Finiteness] [Fact ℓ.Prime]

lemma of_proper (s : X ⟶ Sp k) [IsProper s] (h : (ℓ : k) ≠ 0) : FiniteCoh ℓ X :=
  of_et s h (EtaleRealization.Finiteness.proper s h)

lemma of_smooth (s : X ⟶ Sp k) [IsSFT s] [Smooth s] (h : (ℓ : k) ≠ 0) : FiniteCoh ℓ X :=
  of_et s h (EtaleRealization.Finiteness.smooth s h)

end FiniteCoh

end OAI.AlgebraicGeometry.FunctionFieldBSD.Mu
