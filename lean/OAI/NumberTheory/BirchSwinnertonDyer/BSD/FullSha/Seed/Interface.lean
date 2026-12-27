module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.House
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Place
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Surface.Height
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Level.Unram
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.StageBasic

/-!
# Common interface for the seed construction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

structure Avoids (X : Surface) (S : Finset Nat.Primes) : Prop where
  odd {q} : q ∉ S → 2 < q.val
  good {q} : q ∉ S → X.Good q
  inertia {q} : q ∉ S → ∀ u : Above q, u.inertia ≤ Gal X.K

variable {k : Knob}

structure Params (X : Surface) (S : Finset Nat.Primes)
    (s : Stage k) (p ℓ : Nat.Primes) : Prop extends Avoids X S where
  out_p : p ∉ S
  out_ℓ : ℓ ∉ S
  ne : p ≠ ℓ
  lo : s.P ≤ Real.log p
  hi : Real.log p ≤ 2*s.P

/-- A cocycle with everywhere exact algebraic centers at p, ℓ. -/
structure Atlas (X : Surface) (p ℓ : Nat.Primes) where
  c : Gal X.K → X.Pt
  cp : Above p → X.Pt
  cℓ : Above ℓ → X.Pt
  mul (σ τ) : c (σ * τ) = X.act σ (c τ) + c σ
  tors (σ) : ∃ n : ℕ, n ≠ 0 ∧ n • c σ = 0
  cp_eq (σ : Gal X.K) u : cp (σ.val • u) = X.act σ (cp u) + c σ
  cℓ_eq (σ : Gal X.K) u : cℓ (σ.val • u) = X.act σ (cℓ u) + c σ

variable {X : Surface} {p ℓ : Nat.Primes}

/-- Data on a small splitting field F for the twist. -/
structure Core (d : Atlas X p ℓ) (S : Finset Nat.Primes) (s : Stage k) (w N : ℕ) where
  E : Level
  F : Level
  KE : X.K ≤ E
  EF : E ≤ F
  tors {x} : (2^w * s.D : ℕ) • x = 0 → X.Over E.toIntermediateField x
  roots {x : Qbar} : x ^ N = 1 → x ∈ F.toIntermediateField
  over (σ) : X.Over F.toIntermediateField (d.c σ)
  trivial {σ} : σ.val ∈ Gal F → d.c σ = 0
  unram {q} : q ∉ S → q ≠ ℓ → ∀ u : Above q, u.inertia ≤ Gal F
  degree : Real.log (Module.finrank ℚ F) ≤ s.P ^ 110
  discr : F.logRootDisc ≤ s.P ^ 110
  period {a : ℤ} : a ≠ 0 → a.natAbs < 2^s.m →
    ∀ T : Set X.Pt, T.Finite → T.Nonempty →
      (∀ σ : Gal X.K, σ.val ∈ Gal E → ∀ x ∈ T, X.act σ x + a • d.c σ ∈ T) →
      Real.exp s.P ≤ T.ncard

def Toggle (d : Atlas X p ℓ) (s : Stage k) (C : ℕ) : Prop :=
  ∀ a : ℤ, a ≠ 0 → a.natAbs < 2^s.m →
  ∀ τ : X.Pt, τ ≠ 0 → s.D • τ = 0 →
  ∃ b : ℕ, 1 ≤ b ∧ b ≤ C ∧ ∃ y : X.Pt, X.ht y ≤ s.P ^ (0.6 - 0.1 / (X.g : ℝ)) ∧
    2 * s.P^(-0.4 : ℝ) ≤ (Above.μ p).real
      {u | X.Close u (p : ℝ)⁻¹ y ((b * a : ℤ) • d.cp u)} ∧
    2 * s.P^(-0.4 : ℝ) ≤ (Above.μ p).real
      {u | X.Close u (p : ℝ)⁻¹ y ((b * a : ℤ) • d.cp u + τ)}

/-- Success at an embedding. -/
def Hit (s : Stage k) (a : ℤ) (x : X.Pt) (u : AbsPlace) (r : ℝ) (z : X.Pt) : Prop :=
  ∃ γ : X.Pt, s.D • γ = 0 ∧ X.Close u r x (a • z + γ)

structure Often (d : Atlas X p ℓ) (s : Stage k) (a : ℤ) (x : X.Pt) : Prop where
  at_p : (Above.μ p).real {u | ¬ Hit s a x u (p : ℝ)⁻¹ (d.cp u)} ≤ s.P ^ (-1000 : ℝ)
  at_ℓ : (Above.μ ℓ).real {u | ¬ Hit s a x u ((ℓ : ℝ)^s.pow 1000)⁻¹ (d.cℓ u)}
      ≤ s.P ^ (-1000 : ℝ)

structure License (X : Surface) (S : Finset Nat.Primes) (p ℓ : Nat.Primes)
    (s : Stage k) (F : Level) (x : X.Pt) (B : ℕ) where
  J : IntermediateField ℚ Qbar
  FJ : F.toIntermediateField ≤ J
  finite : FiniteDimensional ℚ J
  degree : Module.finrank ℚ J ≤ Module.finrank ℚ F * s.pow B
  over : X.Over J (s.D • x)
  unram (u : Above p) : u.inertia ≤ J.fixingSubgroup
  square {q} : q ∉ S → q ≠ ℓ → ∀ u : Above q, ∀ σ ∈ u.inertia, σ^2 ∈ J.fixingSubgroup
  mark : ∃ r ∈ J, r ≠ 0 ∧ House (s.P ^ B) r ∧
    ∀ q ∉ S, q ≠ ℓ → ∀ u : Above q, ¬u.inertia ≤ J.fixingSubgroup → u.abs r < 1

def Ordinary (d : Atlas X p ℓ) (S : Finset Nat.Primes) (s : Stage k)
    (F : Level) (B : ℕ) : Prop :=
  ∀ a : ℤ, ∃ x : X.Pt, Often d s a x ∧ X.ht x ≤ s.P ^ B / (s.D : ℝ)^2 ∧
    Nonempty (License X S p ℓ s F x B)

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha
