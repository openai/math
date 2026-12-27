module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open Filter

/-- Valid profiles for the literal model (place part only, descending to F). -/
def Pole.Valid (p : Pole) (F : Level) : Prop := p.IsPin ∧ p.AtLevel F

namespace Count

variable (σ : Scale) {I A : ℕ → Type}

/-- Lists of scalars bounded by a pole. -/
structure Bound (F : Level) (p : Pole) (x : ∀ n, I n → Qbar) : Prop where
  mem : ∀ᶠ n in σ.f, ∀ i, x n i ∈ F.toIntermediateField
  point (v : AbsPlace) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in σ.f, ∀ i, v.abs (x n i) ≤ σ.rad n (p (.inl v) + ε)
  outside : ∃ s : Finset (Place ℚ), ∀ᶠ n in σ.f, ∀ i (v : AbsPlace),
    v.base ∉ s → v.abs (x n i) ≤ 1

/-- Local ceiling bound on a list. -/
def LocalBound {K : Type} [Norm K] (h : ℝ) (x : ∀ n, I n → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in σ.f, ∀ i, ‖x n i‖ ≤ σ.rad n (h + ε)

variable {K : Type}

abbrev BB (F : Level) (p : Pole) (x : ∀ n, I n → A n → Qbar) : Prop :=
  Bound σ F p (fun n (i : I n × A n) => x n i.1 i.2)

abbrev ScalarBound (F : Level) (p : Pole) (x : ℕ → Qbar) : Prop :=
  Bound σ F p (fun n (_ : Unit) => x n)

abbrev MatBound (F : Level) (p : Pole) (M : ∀ n, Matrix (I n) (A n) Qbar) : Prop :=
  BB σ F p (fun n i j => M n i j)

abbrev LocalBB [Norm K] (h : ℝ) (x : ∀ n, I n → A n → K) : Prop :=
  LocalBound σ h (fun n (i : I n × A n) => x n i.1 i.2)

abbrev LocalMatBound [Norm K] (h : ℝ) (M : ∀ n, Matrix (I n) (A n) K) : Prop :=
  LocalBB σ h (fun n i j => M n i j)

abbrev Mat {σ : Scale} (c d : Coords σ) (k : Type := Qbar) :=
  ∀ n, Matrix (d n) (c n) k

abbrev Lists (i a : ℕ → Type) (k : Type := Qbar) := ∀ n, i n → a n → k

/-- Action of a sequence of matrices on lists. -/
def run {B : ℕ → Type} [Semiring K] [∀ n, Fintype (A n)]
    (M : ∀ n, Matrix (B n) (A n) K) (x : Lists I A K) : Lists I B K :=
  fun n i => (M n).mulVec (x n i)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
