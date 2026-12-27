module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Score.Derived

/-!
# Lengths — recovery statement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

namespace BSDSpec.Laurent.Score

open Impact BSD.P3.Replay

open Filter
variable {L : Lobby} {p : Nat.Primes}

/-! ## Pro comparison -/

variable (r : Loop L p) (i : ℤ)

/-- Reductions of cohomology. -/
structure Head extends Staff L p (ModCat ℤ_[p]) where
  π (T n) : r.H T i ⟶ obj T n
  reduces (T n) : Reduces n (π T n)
  step_π (T m n h x) : step T h (π T n x) = π T m x
  via_π {T T'} (f : Firm.Map T T') (n x) :
    via f n (π T n x) = π T' n (r.Hmap f i x)

/-- Torsion of cohomology. -/
structure Tail extends Staff L p (ModCat ℤ_[p]) where
  ι (T n) : obj T n ⟶ r.H T i
  inj (T n) : Function.Injective (ι T n)
  tors (T n x) : (∃ y, ι T n y = x) ↔ (p : ℤ_[p])^n • x = 0
  step_ι (T m n h x) :
    ι T m (step T h x) = (p : ℤ_[p])^(n-m) • ι T n x
  via_ι {T T'} (f : Firm.Map T T') (n x) :
    ι T' n (via f n x) = r.Hmap f i (ι T n x)

variable {i}

/-- Natural map of systems. -/
structure Move {C : Type*} [Category* C] (a b : Staff L p C) where
  map (T n) : a.obj T n ⟶ b.obj T n
  step (T m n h) : a.step T h ≫ map T m = map T n ≫ b.step T h
  via {T T'} (f : Firm.Map T T') (n) :
    a.via f n ≫ map T' n = map T n ≫ b.via f n


/-- Natural short exact sequence; first arrow a pro-isomorphism
(explicit interleaving criterion). -/
def Smooth {C : Type 1} [LargeCategory C] [Abelian C] (a b c : Staff L p C) : Prop :=
  ∃ (f : Move a b) (g : Move b c),
    (∀ T n, Ses (f.map T n) (g.map T n)) ∧
    ∀ T m, ∃ n, ∃ h : m ≤ n, ∃ u : b.obj T n ⟶ a.obj T m,
      f.map T n ≫ u = a.step T h ∧ u ≫ f.map T m = b.step T h

variable {P : Plaza} {B : Wire P} {A : Source L} (X : Expansion B A)

def wrote (B : Wire P) (u : Staff L p (ModCat ℤ_[p])) : Staff L p P.PIP where
  obj T n := (underlying _ ⋙ B.W).obj (u.obj T n)
  step T {_ _} h := (underlying _ ⋙ B.W).map (u.step T h)
  via f n := (underlying _ ⋙ B.W).map (u.via f n)

/-! ## Lengths -/

/-- Normalized length = k log p, witnessed by a finite wired form.
By warp and entropy calibration, k is read directly from entropy
(on a representative back downstairs). -/
def Digit (B : Wire P) (p : Nat.Primes) (Y : P.PIP) (k : ℕ) : Prop :=
  ∃ M : Ab, Finite M ∧ Nat.card M = p.val ^ k ∧ Nonempty (B.W.obj M ≅ Y)

abbrev cyc (p : Nat.Primes) (n : ℕ) :=
  ℤ_[p] ⧸ (ℤ_[p] ∙ ((p : ℤ_[p]) ^ n))

namespace Decoder

def slope (h : ℕ → ℕ) : ℕ := by
  classical
  exact if H : ∃ s, ∀ᶠ n in Filter.atTop, h (n+1) = h n + s then H.choose else 0


def drop (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * h (n+1) - (h n + h (n+2))

def rank (a b : ℕ → ℕ) (j : ℤ) : ℕ :=
  if j = 1 then slope a
  else if j = 2 then slope b
  else if j = 3 then slope b - slope a
  else 0

def mult (a b : ℕ → ℕ) (j : ℤ) (n : ℕ) : ℕ :=
  if j = 2 then drop a n
  else if j = 3 then drop b n - drop a n
  else 0

/-- Module structure from the two length sequences. -/
def read (T : Firm L p) (a b : ℕ → ℕ) : Prop :=
  ∀ i, (∀ᶠ n in atTop, mult a b i n = 0) ∧
    Nonempty (r.H T i ≃ₗ[ℤ_[p]]
      ((∀ n, Fin (mult a b i n) → cyc p n) × (Fin (rank a b i) → ℤ_[p])))

end Decoder

/-- Length recovery and pro comparison for all p in scope. -/
def Lengths (axes : ℕ) : Prop :=
  ∃ f : Transfers X, ∀ p ∈ L.S, ∃ (r : Loop L p) (s : Scale L p),
    (∀ i : ℤ, i < axes → ∃ (a : Head r i) (b : Tail r (i+1)),
      Smooth (wrote B a.toStaff) (middle f s i) (wrote B b.toStaff)) ∧
    ∀ T : Firm L p, ∃ k : ℤ → ℕ → ℕ,
      (∀ i : ℤ, i < axes → ∀ n, Digit B p (listen X s i T n) (k i n)) ∧
      (3 ≤ axes → Decoder.read r T (k 1) (k 2))

end BSDSpec.Laurent.Score

end OAI.NumberTheory.BirchSwinnertonDyer
