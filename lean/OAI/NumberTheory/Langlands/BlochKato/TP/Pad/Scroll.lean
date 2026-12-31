module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.PadAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Mark

/-! # Script output on all axes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pad

open ED ED.Torsion

/-- A static fixed action with cost bound. -/
def Stamp {U : Type} [AddCommGroup U] [Lattice U]
    {R : Type} [CommRing R] (B : Budget R U) (E : Point) [Module E.R R]
    (c : U) (x : R) : Prop :=
  B.Static x ∧ (∀ z : E.M, z • x = x) ∧ x ∈ B.box c

variable {P V : Type} [AddCommGroup P] [Lattice P] [Module ℝ P]
  [Division] [TorsionData] [AddCommGroup V]

/-- Axioms for mark actors and translations. -/
structure Scroll (A : Chart P) {R : Type} [CommRing R]
    (B : Budget R (Cost P)) (E : Point) [Module E.R R] [Algebra K0 R]
    (h : V → ℝ) (m : ℕ → V → Mark R) : Prop where
  scalar (x : K0) : Stamp B E 0 (algebraMap K0 R x)
  eval (i v d f) : Stamp B E (poi i ((((d : ℚ) : ℝ) * h v) • A.H)) ((m i v).eval d f)
  regular (i v) : (m i v).Regular
  zero (i) : m i 0 = Mark.zero R
  sniff (i v w) {ι : Type} [Fintype ι] {d e f : ℚ} {a b c : ι → ED.Torsion.P → K0}
    (ha : ∀ j, a j ∈ unary d) (hb : ∀ j, b j ∈ unary e) (hc : ∀ j, c j ∈ unary f)
    (hm : ∀ s t, ∑ j, a j s * b j t * c j (s + t) = 0) :
      ∑ j, (m i v).eval d (a j) * (m i w).eval e (b j) * (m i (v + w)).eval f (c j) = 0
  pair (i v p) (hp : 0 ≤ p) (hw : 4 * h v < A.width p) :
    ∃ s t, s * (m i v).eval 2 (thetaFn ^ 2) + t * (m i v).eval 2 thetaX = 1 ∧
      Stamp B E (poi i (p - (2 * h v) • A.H)) s ∧ Stamp B E (poi i (p - (2 * h v) • A.H)) t
  motion (c : Cost P) (hc : ∀ i, A.gw i c = 0) :
    ∃ x y, x * y = 1 ∧ Stamp B E c x ∧ Stamp B E (-c) y

/-- All-axis model with mark actors. -/
structure World (A : Chart P) (w : Widths) (h : V → ℝ)
    extends Space (Cost P) where
  [alg : Algebra K0 R]
  m : ℕ → V → Mark R
  excellent : Excellent A w B E
  scroll : Scroll A B E h m

attribute [instance] World.alg
