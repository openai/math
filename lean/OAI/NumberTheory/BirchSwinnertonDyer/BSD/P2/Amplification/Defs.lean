module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Phase


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification

open Filter MeasureTheory
open scoped Topology

abbrev Good := Profile.Phase

/-- Time support inclusion. -/
def On (p : Profile) (s : Set ℝ) : Prop :=
  ∀ z, p z ≠ 0 → z.t ∈ s

/-- The period or its double occurs as an offset. -/
def Relevant (P : ℝ) (s t : Set ℝ) : Prop :=
  ∃ x ∈ s, ∃ y ∈ t, |x - y| = P ∨ |x - y| = 2 * P

/-- No two distinct points are identified modulo `P`. -/
def DeckFree (P : ℝ) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ n : ℤ, x - y = n * P → x = y

noncomputable def ξ (E : Profile → ℝ) (p : Profile) : ℝ :=
  E p - p.mu * p.nu

/-- Prime savings inputs. -/
structure Savings (F : Level) (primes : Set Nat.Primes) (E : Profile → ℝ) : Prop where
  mixed {J M N} {s t u : Set ℝ} (hJ : Good F J) (hM : Good F M) (hN : Good F N)
    (hs : On J s) (ht : On M t) (hu : On N u)
    (hst : Disjoint s t) (hsu : Disjoint s u) (htu : Disjoint t u)
    (hfree : ∀ l ∈ primes, Relevant (Real.log l) t u →
      DeckFree (Real.log l) (s ∪ t) ∧ DeckFree (Real.log l) (s ∪ u)) :
    E (J + M + N) + E J ≤ E (J + M) + E (J + N) + primePair F primes {1,2} M N
  extra {ι : Type} [Fintype ι] {J} {M : ι → Profile} {s} {t : ι → Set ℝ}
    (hJ : Good F J) (hM : ∀ i, Good F (M i))
    (hs : On J s) (ht : ∀ i, On (M i) (t i))
    (hst : ∀ i, Disjoint s (t i)) (htt : Pairwise (fun i j ↦ Disjoint (t i) (t j)))
    (hw : ∀ i, ∃ x, t i ⊆ Set.Icc x (x+1/2))
    {P} (hP : P ⊆ primes) (hd : ∀ l ∈ P, DeckFree (Real.log l) s) :
    let Y := ∑ i, M i
    E (J+Y) ≤ E J + primePair F P Set.univ J Y +
      primePair F P Set.univ Y Y / 2 + ∑ i, ξ E (M i)

/-- Inputs to recover energy from restriction and prime savings. -/
structure Bounds (F : Level) (primes : Set Nat.Primes) (E : Profile → ℝ) : Prop
    extends Savings F primes E where
  cofinite : primesᶜ.Finite
  nonneg {p} : Good F p → 0 ≤ E p
  scale {p} {c : ℝ} : Good F p → 0 ≤ c → E (c • p) = c ^ 2 * E p
  timeShift {p} (hp : Good F p) (t : ℝ) : E (p.U ⟨t,1⟩) = E p
  transpose {p} : Good F p → E p.transpose = E p
  lsc {p} {q : ℕ → Profile} (hp : Good F p) (hq : ∀ n, Good F (q n))
    (hs : ∃ R, ∀ n z, q n z ≠ 0 → |z.t| ≤ R)
    (ht : Tendsto (fun n ↦ ∫ z, |q n z - p z|) atTop (𝓝 0)) :
    ∀ r < E p, ∀ᶠ n in atTop, r ≤ E (q n)
  restrict {f g k} (hf : Good F f) (hg : Good F g) (hk : Good F k) :
    Integrable (fun z : TimeAxis ↦ k z * E (f + z.R • g.left z⁻¹)) ∧
    ∫ z : TimeAxis, k z * E (f + z.R • g.left z⁻¹) ≤
      k.mu * E f + k.nu * E g + 2 * Real.sqrt (E f * E g * E k)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Amplification
