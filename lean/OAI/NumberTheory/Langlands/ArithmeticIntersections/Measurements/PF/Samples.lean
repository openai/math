module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Test
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Receiver
public import OAI.NumberTheory.Langlands.MeanBasic
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Sensor comparison: arithmetic samples

The aggregate price (`price`) is a sup over the samples, *without* completing or
passing to full-measure sets. Local averages (`av`) use means. The distinction is
important.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

/-- Sampling setup, with compatible embeddings. -/
structure Samples (N : Type) where
  sample : Nat.Primes → Type
  loc : ∀ p : Nat.Primes, sample p → LocalScene p N
  emb : ∀ p : Nat.Primes, sample p → (AlgClosure ℚ →+* QpBar p)
  mean : ∀ p, Mean (sample p)

variable {N L M I J W : Type}

/-- Replace by 0 if outside unit ball. -/
def letter {p : ℕ} [Fact p.Prime] (x : QpBar p) : unitBall (Cp p) :=
  if h : ‖x‖ ≤ 1 then ⟨algebraMap _ _ x, show ‖_‖ ≤ 1 from
    (norm_algebraMap' ..).trans_le h⟩ else 0

theorem val_letter {p : ℕ} [Fact p.Prime] {x : QpBar p} (h : ‖x‖ ≤ 1) :
    (letter x : Cp p) = algebraMap _ _ x := by rw [letter, dite_eq_left h]

/-- Test a family of readings, with records, all on the same alphabet.
Centered in an apartment; see also `Samples.vert`. -/
def sense [VerticalSystem] [Nontrivial N] {p : ℕ} [Fact p.Prime]
    (c : LocalScene p N) [Finite L]
    (a : Apt N) (y : I → L → QpBar p) (w : W → Plane) (f : I → Plane → ℝ) :
    State c.D.data L :=
  (⨆ j, c.D.record (a.site (w j)) id) ⊔
    (⨆ i, c.test a 0 (Reading.physical (letter ∘ y i)) (f i))

namespace Samples

variable (B : Samples N)

/-- One measurement probe per sample. Use `B.price x`, `B.pull f x`, etc. -/
abbrev Pack (L : Type) [Finite L] :=
  ∀ p x, Probe (B.loc p x).D.data L

variable [Finite L] [Finite M]

def pull (f : M → L) (x : B.Pack L) : B.Pack M :=
  fun p i => (x p i).pull f

def push (f : L → M) (x : B.Pack L) : B.Pack M :=
  fun p i => (x p i).push f

def vert (u : ℝ) (x : B.Pack L) : B.Pack L :=
  fun p i => (B.loc p i).D.vert u (x p i)

def shift (x : B.Pack L) (c : EReal) : B.Pack L :=
  fun p i => (x p i).shift c

def score (b : Book N) (f : L → M) (s : M → ℝ) : B.Pack L :=
  fun p i => (B.loc p i).D.score b f s

def record (b : Book N) (f : L → M) : B.Pack L :=
  B.score b f 0

/-- Splice, using the samples at p from pack p. -/
def mix (x : Nat.Primes → B.Pack L) : B.Pack L :=
  fun p => x p p

def Blend (w : Weight I) (x : B.Pack L) (y : I → B.Pack L) : Prop :=
  ∀ p i, (B.loc p i).D.Blend w (x p i) (fun j => y j p i)

def sensor [VerticalSystem] [Nontrivial N]
    (a : Apt N) (y : I → L → AlgClosure ℚ) (r : Receiver I J) (u : ℝ) (v : I → ℝ) :
    B.Pack L :=
  fun p i => (sense (B.loc p i) a (fun j l => B.emb p i (y j l))
    (fun z : r.w => u • (z : Plane)) (fun j q => u * r.f j q + v j)).val

/-- Generic price. -/
def price (x : B.Pack L) : EReal :=
  ⨆ p, ⨆ i, (x p i).price

theorem price_le {x : B.Pack L} {c : EReal} (h : ∀ p i, (x p i).price ≤ c) :
    B.price x ≤ c :=
  iSup_le fun p => iSup_le (h p)

theorem le_price (x : B.Pack L) (p i) : (x p i).price ≤ B.price x :=
  le_iSup₂_of_le p i le_rfl

/-- Upper mean. -/
abbrev upper (p) (f : B.sample p → EReal) : EReal :=
  ⨅ (g : B.sample p → ℝ) (_ : HasBound g) (_ : ∀ i, f i ≤ g i), (B.mean p g : EReal)

/-- Mean local price at a finite prime. -/
def av (p : Nat.Primes) (x : B.Pack L) : EReal :=
  B.upper p (fun i => (x p i).price)

end Samples
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
