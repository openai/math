module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Hom
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C11.D
open HeckeWeil.AR ShaFiniteness

/-- Filter on positive integers: "highly divisible". -/
def deep : Filter ℕ+ := ⨅ m : ℕ+, Filter.principal {n | m ∣ n}

/-- The torsion subgroup killed by n. -/
def mu (T : Type) [AddCommGroup T] (n : ℕ+) : AddSubgroup T :=
  (nsmulAddMonoidHom (n : ℕ)).ker

/-- The sampling group at multiplier m. -/
abbrev grid (T : Type) [AddCommGroup T] (m : ℕ+) := mu T (m ^ 4)

/-- Properties of the group of sites, i.e., torsion points on M. -/
class Sites (T : Type) [AddCommGroup T] : Prop where
  tors (t : T) : ∃ n : ℕ+, (n : ℕ) • t = 0
  div (n : ℕ+) (t : T) : ∃ s, (n : ℕ) • s = t
  card (n : ℕ+) : Nat.card (mu T n) = (n : ℕ) ^ 2

instance (T : Type) [AddCommGroup T] [Sites T] (n : ℕ+) :
    Fintype (mu T n) :=
  letI : Finite (mu T n) := Nat.finite_of_card_ne_zero
    (by rw [Sites.card]; exact pow_ne_zero _ (ne_of_gt n.prop))
  Fintype.ofFinite _

variable {T : Type} {C : Stage} {V : C.Obj}

/-- Rows: a section object W with evaluations to a common object V. -/
structure Row (T : Type) {C : Stage} (V : C.Obj) where
  W : C.Obj
  eval : T → (W ⟶ₒ V)

namespace Row

/-- A row embedding along an argument change: tests reflect and preserve
on S and evaluations vanish outside S. -/
structure IsEmbedding (A B : Row T V) (ρ : T → T) (S : Set T)
    (f : A.W ⟶ₒ B.W) : Prop where
  inj : Function.Injective f
  onArg (t) (ht : t ∈ S) (Y : V.Cut) :
    f.comap ((B.eval t).comap Y) = (A.eval (ρ t)).comap Y
  offArg (t) (ht : t ∉ S) (x : A.W) :
    B.eval t (f x) = 0

variable [C.Full]

/-- Section cut satisfying constraints at all arguments.
Beware that a meet in the cut lattice need not be literal intersection. -/
def sec (A : Row T V) (U : T → V.Cut) : A.W.Cut :=
  ⨅ t, (A.eval t).comap (U t)

def image (A : Row T V) (U : T → V.Cut) (t : T) : V.Cut :=
  (A.eval t).map (A.sec U)

def thru (A : Row T V) (Y : V.Cut) : A.W.Cut :=
  A.sec fun _ => Y

open Classical in
/-- Finite test cut. -/
def test (A : Row T V) (J : Finset T) (Y : V.Cut) : A.W.Cut :=
  A.sec fun t => if t ∈ J then Y else ⊤

end Row

variable [AddCommGroup T]

/-- Twist lines are indexed by degree and point-sum of a torsion divisor.
This is pullback of such a line. -/
def twistPull (n : ℕ+) (H : ℤ × T) : ℤ × T :=
  (((n : ℕ) : ℤ)^2 * H.1, (n : ℕ) • H.2)

/-- Rows with twists. Pole insertion is exact. Translation compares
a row to another row with the twist degree unchanged. -/
structure Wing (T : Type) [AddCommGroup T] {C : Stage} (V : C.Obj) where
  row : ℤ × T → Row T V
  pole (H : ℤ × T) (t : T) :
    ∃ f : (row H).W ⟶ₒ (row (H + (1, t))).W,
      Row.IsEmbedding (row H) (row (H + (1, t))) id {t}ᶜ f ∧
        f.range = ((row (H + (1, t))).eval t).ker
  move (H : ℤ × T) (b : T) :
    ∃ K : ℤ × T, K.1 = H.1 ∧ ∃ f,
      Row.IsEmbedding (row H) (row K) (· + b) Set.univ f

variable [C.Full]

namespace Wing

/-- Rank of sections through the cut at all torsion arguments. -/
def tau (W : Wing T V) (H : ℤ × T) (Y : V.Cut) : ℝ :=
  len ((W.row H).thru Y)

/-- Finite test score. -/
def score (W : Wing T V) (H : ℤ × T) (J : Finset T) (Y : V.Cut) : ℝ :=
  len ((W.row H).test J Y) - H.1 * len Y

/-- Section degree, with value -∞ allowed. -/
def value (W : Wing T V) (Y : V.Cut) : WithBot ℝ :=
  ⨅ H : ℤ × T, ((W.tau H Y - H.1 * len Y : ℝ) : WithBot ℝ)

/-- RR condition on a cut Y whose support slopes lie in [lo, hi]. -/
structure Band (W : Wing T V) (Y : V.Cut) (lo hi d : ℝ) : Prop where
  vanish (H : ℤ × T) : (H.1 : ℝ) < -hi → W.tau H Y = 0
  high (H : ℤ × T) : -lo < (H.1 : ℝ) → W.tau H Y = d + H.1 * len Y

end Wing

/-- Scale-covariant band. -/
def IsBand {X : Type} [AddCommGroup X] (wing : X → Wing T V) (x : X)
    (Y : V.Cut) (lo hi d : ℝ) : Prop :=
  ∀ m : ℕ+, (wing ((m : ℕ) • x)).Band Y
    ((m : ℕ)^2 * lo) ((m : ℕ)^2 * hi) ((m : ℕ)^2 * d)

/-- Abstract geometry along all probes.

`cover` is the character splitting on constraints pulled back by [m].
`total` gives RR in the definite ranges on the full cut.
-/
structure Atlas (T : Type) [AddCommGroup T] [Sites T] (X : Type)
    [AddCommGroup X] {C : Stage} [C.Full] (V : C.Obj) where
  wing : X → Wing T V
  cover (x : X) (m : ℕ+) (H : ℤ × T) (U : T → V.Cut) :
    len (((wing ((m : ℕ) • x)).row (twistPull m H)).sec fun t => U ((m : ℕ) • t)) =
      ∑ p : mu T m, len (((wing x).row (H + (0, (p : T)))).sec U)
  total (x : X) : ∃ lo hi d : ℝ, IsBand wing x ⊤ lo hi d

end OAI.NumberTheory.BSD.C11.D
