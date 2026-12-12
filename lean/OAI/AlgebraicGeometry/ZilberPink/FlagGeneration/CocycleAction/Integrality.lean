module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem

/-!
# Integrality of matrix coefficients
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction

open OAI.NumberTheory.Transcendence Set Filter _root_.Topology
open PeriodBounds MarkedSystems Matrix

variable {m n l R : Type} [Ring R]

def IntegralMatrix (S : Type) [CommRing S] [Algebra S R]
    (M : Matrix m n R) : Prop :=
  ∃ A : Matrix m n S, A.map (algebraMap S R) = M

variable {S : Type} [CommRing S] [Algebra S R]

namespace IntegralMatrix

lemma iff (A : Matrix m n R) :
    IntegralMatrix S A ↔ ∀ i j, A i j ∈ range (algebraMap S R) := by
  constructor
  · rintro ⟨B,rfl⟩ i j
    exact ⟨_,rfl⟩
  · intro h
    choose a ha using h
    exact ⟨of a, Matrix.ext ha⟩

lemma zero : IntegralMatrix S (0 : Matrix m n R) :=
  ⟨0, by simp⟩

lemma one [DecidableEq m] : IntegralMatrix S (1 : Matrix m m R) :=
  ⟨1, by simp⟩

lemma add {A B : Matrix m n R} (a : IntegralMatrix S A) (b : IntegralMatrix S B) :
    IntegralMatrix S (A + B) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a+b, by ext; simp⟩

lemma neg {A : Matrix m n R} (a : IntegralMatrix S A) : IntegralMatrix S (-A) := by
  obtain ⟨a,rfl⟩ := a
  exact ⟨-a, by ext; simp⟩

lemma sub {A B : Matrix m n R} (a : IntegralMatrix S A) (b : IntegralMatrix S B) :
    IntegralMatrix S (A - B) :=
  sub_eq_add_neg A B ▸ a.add b.neg

lemma mul [Fintype n] {A : Matrix m n R} {B : Matrix n l R} (a : IntegralMatrix S A) (b : IntegralMatrix S B) :
    IntegralMatrix S (A * B) := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  exact ⟨a*b, Matrix.ext ((algebraMap S R).map_matrix_mul a b)⟩

lemma dyad {A : Matrix m n ℚ} (a : IntegralMatrix ℤ A) :
    IntegralMatrix ℤ_[2] (A.map (algebraMap ℚ ℚ_[2])) := by
  obtain ⟨a,rfl⟩ := a
  exact ⟨a.map (algebraMap ℤ ℤ_[2]), by ext; simp⟩

lemma closed : IsClosed {M : Matrix m n ℚ_[2] | IntegralMatrix ℤ_[2] M} := by
  change IsClosed (range _)
  have : CompactSpace (Matrix m n ℤ_[2]) := inferInstanceAs (CompactSpace (m → n → ℤ_[2]))
  refine (isCompact_range ?_).isClosed
  exact continuous_matrix fun i j => continuous_subtype_val.comp (continuous_apply_apply i j)

lemma lift {G : Type*} [Group G] [Fintype m] [DecidableEq m]
    (inj : Function.Injective (algebraMap S R)) (ρ : G →* Matrix m m R)
    (h : ∀ g, IntegralMatrix S (ρ g)) :
    ∃ η : G →* GL m S, ∀ g, (η g).val.map (algebraMap S R) = ρ g := by
  choose f hf using h
  let φ : G →* Matrix m m S := {
    toFun := f
    map_one' := Matrix.map_injective inj (by simp [hf])
    map_mul' := fun g k => Matrix.map_injective inj (by
      dsimp only
      rw [hf,map_mul,←hf,←hf]
      exact (map_mul (algebraMap S R).mapMatrix _ _).symm) }
  exact ⟨φ.toHomUnits,hf⟩
