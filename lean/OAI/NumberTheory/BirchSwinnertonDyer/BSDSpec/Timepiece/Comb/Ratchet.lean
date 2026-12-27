module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Verdict


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

open scoped Classical
open CategoryTheory

variable {p : Nat.Primes}

/-! ### Hypotheses -/

/-- Locally constant thickness on J. -/
structure Fur (E : Enamel p) extends LocallyConstant E.J ℝ where
  nonneg : ∀ σ, 0 ≤ toFun σ

namespace Fur

variable {E : Enamel p}

def value (m : Fur E) : E.J → ℝ := m.toFun

instance : CoeFun (Fur E) (fun _ => E.J → ℝ) := ⟨value⟩

/-- Partition a thickness into branches: their sum is the original,
and at any point at most one branch is active. -/
def Branches {I : Type} [Fintype I] (m : Fur E) (b : I → Fur E) : Prop :=
  ∀ τ, (∑ i, b i τ) = m τ ∧ ∀ i j, 0 < b i τ → 0 < b j τ → i = j

/-- The triangle condition with concatenation of labels. -/
def Covers (m m₁ m₂ : Fur E) : Prop :=
  ∀ σ τ, 0 < m₁ σ → 0 < m₂ τ → m₁ σ + m₂ τ ≤ m (σ * τ)

/-- Thickness d on H, zero outside. -/
def Spot (m : Fur E) (H : E.Level) (d : ℝ) : Prop :=
  ∀ τ, m τ = if τ ∈ H then d else 0

end Fur

variable {A : Type*} [Ring A]

/-- Thickness seams on all pairs. As in the MS, labels are oriented x→y
(think of a label as acting on scalars from y to x).

`move` is the right action on chart types. In the MS recovery theorem there's
just one orbit, with charts indexed by the Weil group. In that case `leaf` applies
even to any two different charts on the shared axis. We permit more orbits;
require that rule when related by a move. -/
structure Twist (E : Enamel p) [Calculus A] (G : Grid A) where
  inhabited : Nonempty G.Kind
  move : G.Kind → E.W → G.Kind
  move_one (k) : move k 1 = k
  move_mul (k g h) : move k (g * h) = move (move k g) h
  size (k g) : G.size (move k g) = (p : ℝ) ^ E.k g * G.size k
  cells (k g i n a) :
    (G.rail i (move k g)).high n ((p : ℝ) ^ E.k g * a) = (G.rail i k).high n a

  /-- Width. In the MS, Haar probability average.
  Only values for cosets are needed as hypotheses. -/
  width : Fur E → ℝ
  coset (m : Fur E) (H : E.Level) (τ : E.J) (d : ℝ) :
    (∀ σ, m (τ * σ) = if σ ∈ H then d else 0) →
    width m = d / H.toSubgroup.index

  slot : ∀ (P : G.Pair) (m), Slot P (width m)
  shrink (P) (m n : Fur E) :
    (∀ τ, m τ ≤ n τ) → (slot P m).Restricts (slot P n)
  reverse (P) (m n : Fur E) :
    (∀ τ, n τ = m τ⁻¹) → (slot P m).Flip (slot (P.along yx) n)

  relabel (P Q : G.Pair) (m n : Fur E) (g g' : E.W) :
    Q.axis = P.axis → Q.kind false = move (P.kind false) g →
    Q.kind true = move (P.kind true) g' → g⁻¹ * g' ∈ E.J →
    (∀ τ σ : E.J, (σ : E.W) = g⁻¹ * τ * g' → n σ = (p : ℝ) ^ E.k g * m τ) →
    (slot P m).Restricts (slot Q n) ∧ (slot Q n).Restricts (slot P m)

  leaf (P Q : G.Pair) (m n : Fur E) (g : E.W) :
    Q.axis false = P.axis true → Q.kind false = move (P.kind true) g →
    P.axis false ≠ Q.axis true → Leaf (slot P m) (slot Q n)
  triangle (F : G.Frame Tri) (m₁ m₂ m : Fur E) :
    m.Covers m₁ m₂ →
    Triangle (slot (F.along xy) m₁) (slot (F.along yz) m₂) (slot (F.along xz) m)
  split {I : Type} [Fintype I] (P) (m : Fur E) (b : I → Fur E) :
    m.Branches b → Nonempty (Split (slot P m) (fun i => slot P (b i)))

variable {C : Type*} [Category* C] [Abelian C] {X : C}

structure Tick (E : Enamel p) (l : C → ℝ) [Calculus (End X)] (G : Grid (End X))
    extends Twist E G where
  pigment (P : G.Pair) (H K) (ψ) (B) (w : E.Wild H K ψ B)
      (r : ℝ) (hr : 0 < r) (m : Fur E) (b : ZMod p → Fur E) :
    m.Spot H (r * H.toSubgroup.index) →
    (∀ i τ, b i τ = if ψ τ = i then m τ else 0) →
    ∃ U : Slot P r, U.write = (slot P m).write ∧
      ∃ D : Paint p U, (∀ i, (D.slot i).write = (slot P (b i)).write) ∧
        D.split.Cost (B * r) ∧ D.Strong l B

/-! ### Conclusions -/

/-- Closure under taking partial inverses between finite idempotent summands. Square
matrices suffice (pad rectangular ones by zeros). The idempotents are `x * y` and
`y * x`. -/
def Sealed (S : Subring A) : Prop :=
  ∀ ⦃n : Type⦄ [Fintype n] (x y : Matrix n n A), x * y * x = x → y * x * y = y →
    (∀ i j, x i j ∈ S) → (∀ i j, (x * y) i j ∈ S) → (∀ i j, (y * x) i j ∈ S) →
    ∀ i j, y i j ∈ S

def hull (S : Subring A) : Subring A :=
  sInf {T | S ≤ T ∧ Sealed T}

def Grid.Admits (G : Grid A) (P : Finset G.Axis) (x : A) : Prop :=
  ∀ s : Set G.Axis, s.Infinite → ∃ F : Finset G.Axis, ↑F ⊆ s ∧ x ∈ hull (G.reg (P ∪ F))

/-- An axis with a chart. -/
abbrev Grid.Chart (G : Grid A) := G.Axis × G.Kind

def side (b : Bool) : Unit ↪ Bool := ⟨fun _ => b, Function.injective_of_subsingleton _⟩

variable {E : Enamel p} {G : Grid A}

def Grid.Frame.atChart {I : Type} (F : G.Frame I) (i : I) : G.Chart := (F.axis i, F.kind i)

section

variable [Calculus A]

def Twist.turn (T : Twist E G) (i : G.Chart) (g : E.W) : G.Chart := (i.1, T.move i.2 g)

def Grid.highLine (G : Grid A) (i : G.Chart) (t : ℝ) : LM Unit A :=
  diagonal fun n => (G.rail i.1 i.2).high (n ()) t

/-- Raises filtration by b. -/
def Grid.Shift (G : Grid A) (i : G.Chart) (M : LM Unit A) (b : ℝ) : Prop :=
  ∀ t, G.highLine i (t + b) * (M * G.highLine i t) = M * G.highLine i t

namespace Twist

variable (T : Twist E G) (f : G.Chart → E.T →+* LM Unit A)

/-- Agreement of scalars on a slot. -/
def Agrees (P : G.Pair) (m : Fur E) (a b : E.T) : Prop :=
  (T.slot P m).rep * onAxes (side false) (f (P.atChart false) a) =
    (T.slot P m).rep * onAxes (side true) (f (P.atChart true) b)

/-- Recovered field actions.

`preserve` tests preservation of a seam kernel incident to the axis in question,
even when using different charts (related by a move). Written as commutation with
rewrite to the opposite leaf, since its band is automatically preserved by disjoint
supports. Test the first endpoint (reverse for the second). -/
structure Action : Prop where
  support (i : G.Chart) (a) (x y) : G.Admits {i.1} ((f i a).entry x y)
  preserve (P : G.Pair) (m) (g : E.W) (a) (u) :
    Commute (onAxes (side false) (f (T.turn (P.atChart false) g) a))
      ((T.slot P m).write true u)
  /-- On a nonzero scalar and its inverse these bounds give an exact shift. -/
  shift (i : G.Chart) (a) (b : ℝ) : ↑b ≤ E.v a → G.Shift i (f i a) b
  chart (i : G.Chart) (g : E.W) (a) : f (T.turn i g) a = f i (E.twist g a)
  horizontal (P : G.Pair) (H : E.Level) (m : Fur E) (a) :
    m.Spot H (depth p) → a ∈ E.layer H → T.Agrees f P m a a

/-- Recovery of local scalars. -/
structure Recovers : Prop where
  unique : ∃! f, T.Action f
  constants (f : _) (hf : T.Action f) (a : E.T) (k : ℕ) (pos : 0 < k)
      (ha : a ^ ((p : ℕ) ^ k) = a) :
    ∃ c, G.Admits ∅ c ∧ ∀ i, f i a = diagonal (fun _ => c)
  matching (f : _) (hf : T.Action f) (P : G.Pair) (m : Fur E) (n : ℤ) (a b : E.T) :
    (∀ τ, m τ ≤ depth p * (p : ℝ) ^ n) →
    (∃ x ∈ E.L, ((frobeniusEquiv E.T p) ^ n) x = b) →
    (∀ τ, 0 < m τ → E.gal τ • b = a) →
    T.Agrees f P m a b

/-- Base seams (constant thickness). -/
def IsBase (W : Weft G) : Prop :=
  ∀ (P : G.Pair) (r : ℝ) (m : Fur E), (∀ τ, m τ = r) →
    (W.slot P r).write = (T.slot P m).write

end Twist

end

/-- Thickness seams with the branch index bounds
give a seam system (at constant thickness) meeting primitive phase hypotheses,
hence (by Verdict) with phase splitting.
In case of concentration at the specified point, we recover local scalars. -/
def Ratchet (E : Enamel p) (l : C → ℝ) [Calculus (End X)] (G : Grid (End X)) : Prop :=
  ∀ T : Tick E l G, ∃ W : Weft G, T.IsBase W ∧ Nonempty (Tuning p W) ∧
    ∀ S : Spin l p X, Tuned W S → S.proj {phase p (depth p)} = 1 → T.Recovers

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
