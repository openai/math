module

public import OAI.NumberTheory.BSD.C02.Courier.Cart
public import OAI.NumberTheory.RankCircuits.Momentum.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits
open MeasureTheory Momentum
open scoped NumberField RealInnerProductSpace

variable {α ι K : Type} [Field K] [NumberField K] {p : Nat.Primes}

/-! ## Shells -/

/-- Two-sided shell. -/
def shell (p : Nat.Primes) (a : ℝ) : Set Plane :=
  {q | a < |q.fst| ∧ |q.fst| < p.val * a}

/-- A shell (possibly rotated). -/
def Shell (p : Nat.Primes) (S : Set Plane) : Prop :=
  ∃ (a : ℝ) (_ : 0 < a) (e : Plane ≃ₗᵢ[ℝ] Plane), S = e ⁻¹' shell p a

variable {a : ℝ} {S : Set Plane}

theorem Shell.of_shell (ha : 0 < a) : Shell p (shell p a) :=
  ⟨a, ha, .refl ℝ _, rfl⟩

theorem Shell.rotate (hS : Shell p S) (e : Plane ≃ₗᵢ[ℝ] Plane) : Shell p (e ⁻¹' S) := by
  obtain ⟨a, ha, e', rfl⟩ := hS
  exact ⟨a, ha, e.trans e', rfl⟩

theorem mem_shell {q : Plane} : q ∈ shell p a ↔ a < |q.fst| ∧ |q.fst| < p.val * a :=
  Iff.rfl

theorem measurableSet_shell : MeasurableSet (shell p a) := by
  have m : Measurable (fun q : Plane => |q.fst|) := by fun_prop
  exact (measurableSet_lt measurable_const m).inter (measurableSet_lt m measurable_const)

theorem Shell.measurableSet (hS : Shell p S) : MeasurableSet S := by
  obtain ⟨a, ha, e, rfl⟩ := hS
  exact measurableSet_shell.preimage e.continuous.measurable


/-! ## Boxes -/

/-- Through `k` digits on each basis coordinate. -/
def coords [Fintype ι] (p : Nat.Primes) (x : Plane) (b : Module.Basis ι ℤ (𝓞 K))
    (z : α → 𝓞 K) (k : ℕ) (u : Plane → ℝ) : Cart p α :=
  hold p x z + ∑ i, digit x (fun t => (b.repr (z t) i : Ainf p)) k u

/-- Symbol values lie in a translate of the indicated box. -/
def BoxFits (b : Module.Basis ι ℤ (𝓞 K)) (M : ℕ) (z : α → 𝓞 K) : Prop :=
  ∀ i, ∃ c : ℤ, ∀ t, b.repr (z t) i ∈ Set.Ico c (c + M)

/-- Alphabet giving each element of a translated box once. -/
structure BoxFull (b : Module.Basis ι ℤ (𝓞 K)) (M : ℕ) (z : α → 𝓞 K) : Prop where
  fits : BoxFits b M z
  inj : Function.Injective z
  card : Nat.card α = M ^ Nat.card ι

/-- The coefficient γ paired to copies. Here `d` is the degree. -/
def boxWeight (p : Nat.Primes) (d M m : ℕ) : ℝ :=
  d * Real.log M / Real.log p.val - m

/-! ## Patterns -/

/-- Syntax for nonempty families of branch-or-record messages for a single
symbol at a single branch. A `mark` includes a full record. -/
inductive Mail where
  | hold (x : Plane)
  | mark (x : Plane) (g : Plane → ℝ)
  | join (P Q : Mail)

namespace Mail

/-- Pattern to observations. -/
def cart [IsGalois ℚ K] (P : Mail) (v : FinEmb K p) (z : α → 𝓞 K) (m : ℕ) : Cart p α :=
  match P with
  | .hold x => C02.hold p x z
  | .mark x g => branch x v 0 z m g
  | .join Q R => cart Q v z m + cart R v z m

/-- Admissible profiles: positive part supported on S, and integrable. -/
def On (P : Mail) (S : Set Plane) : Prop :=
  match P with
  | .hold _ => True
  | .mark _ g => (∀ q ∉ S, g q ≤ 0) ∧ Integrable (fun q => (g q)⁺) (Λ Plane)
  | .join Q R => On Q S ∧ On R S

/-- First support, using only record positions. -/
def low (P : Mail) (q : Plane) : ℝ :=
  match P with
  | .hold x => ⟪x, q⟫
  | .mark x _ => ⟪x, q⟫
  | .join Q R => max (low Q q) (low R q)

/-- Second support, using record positions plus branch depths. -/
def high (P : Mail) (q : Plane) : ℝ :=
  match P with
  | .hold x => ⟪x, q⟫
  | .mark x g => ⟪x, q⟫ + (g q)⁺
  | .join Q R => max (high Q q) (high R q)

def bill (P : Mail) (S : Set Plane) (γ : ℝ) (m : ℕ) : ℝ :=
  ∫ q in S, γ * P.low q + m * P.high q ∂Λ Plane

def billAt (P : Mail) (x : Plane) (S : Set Plane) (γ : ℝ) (m : ℕ) : ℝ :=
  (P.join (.hold x)).bill S γ m

/-- Both supports of P lie between x and Q on S. -/
def Between (P : Mail) (x : Plane) (Q : Mail) (S : Set Plane) : Prop :=
  ∀ q ∈ S, P.low q ∈ Set.uIcc ⟪x, q⟫ (Q.low q) ∧
    P.high q ∈ Set.uIcc ⟪x, q⟫ (Q.high q)

end Mail
end OAI.NumberTheory.BSD.C02
