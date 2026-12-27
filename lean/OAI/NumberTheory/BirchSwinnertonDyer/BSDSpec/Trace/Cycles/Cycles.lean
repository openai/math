module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# P7 numerical pole formula — cycle input

Semialgebraic singular cycles supported on projective subvarieties. Use
degree m = 2r for supports of complex dimension ≤ r. Their rational homology
classes can be read by elementary edge-displacement formulas in torus
coordinates.

We allow arbitrary `Patch` models; see comments for the intended choices.

* `Stencil`: formal cycle with vertices labeled in torus coordinates.
* `Stencil.periods`: the putative homology coordinates.
* `Patch.realizes`: such a cycle can actually be drawn in the given patch model
  (and, optionally, with support equations over the algebraics).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles

variable {n m N : ℕ}

abbrev Label (n : ℕ) := Fin n → ℚ

/-- An m-chain with a formal pairing witnessing boundary zero (ignored in
degree zero). Each simplex gets an overall patch label, and also a patch label
for each vertex, as if mapping to a real n-torus. -/
structure Stencil (n m : ℕ) where
  count : ℕ
  weight : Fin count → ℚ
  whole : Fin count → Label n
  vertex : Fin count → Fin (m + 1) → Label n
  twin : Fin count × Fin (m + 1) → Fin count × Fin (m + 1)
  invol : ∀ e, twin (twin e) = e
  opposite : m ≠ 0 → ∀ e : Fin count × Fin (m + 1),
    (-1)^e.2.val * weight e.1 +
      (-1)^(twin e).2.val * weight (twin e).1 = 0

/-- Representative in [-1/2, 1/2) mod 1. -/
def short (x : ℚ) := x - (⌊x + 1/2⌋ : ℤ)

/-- Pairing with an ordered product of degree-one classes indexed by torus coordinates:
use successive edge displacements. -/
def Stencil.periods (C : Stencil n m) (J : Fin m → Fin n) : ℚ :=
  ∑ s : Fin C.count, C.weight s * ∏ j : Fin m,
    short (C.vertex s j.succ (J j) - C.vertex s j.castSucc (J j))

abbrev Vec (N : ℕ) := Fin N → ℂ

abbrev algR (a : ℝ) := IsAlgebraic ℚ a

def algC (z : ℂ) := algR z.re ∧ algR z.im

/-- Polynomial function in given coordinates, with given allowed constants. -/
inductive Poly {X ι R : Type} [Add R] [Mul R] (coord : ι → X → R) (F : R → Prop)
    : (X → R) → Prop where
  | var (i) : Poly coord F (coord i)
  | const {c} : F c → Poly coord F (fun _ => c)
  | add {f g} : Poly coord F f → Poly coord F g → Poly coord F (fun x => f x + g x)
  | mul {f g} : Poly coord F f → Poly coord F g → Poly coord F (fun x => f x * g x)

/-- Semialgebraic set. -/
inductive Semi {X ι : Type} (coord : ι → X → ℝ) (F : ℝ → Prop)
    : (X → Prop) → Prop where
  | atom {f} : Poly coord F f → Semi coord F (fun x => f x < 0)
  | neg {p} : Semi coord F p → Semi coord F (fun x => ¬ p x)
  | meet {p q} : Semi coord F p → Semi coord F q → Semi coord F (fun x => p x ∧ q x)

def zCoord (i : Fin N) (z : Vec N) := z i
def realCoords (i : Fin N × Bool) (z : Vec N) :=
  if i.2 then (z i.1).re else (z i.1).im

/-- Intended: projective abelian variety over the algebraic numbers,
with patches labeled by approximate torus coordinates mod 1
(error < 1/16 in each coordinate). Use patches respecting projective
equivalence on its complex points; there let
`box` (for whole simplices) give an open cover,
`tag` (for vertices) label each point uniquely.

We don't require this: the formal input is simply equations and
semialgebraic sets of homogeneous coordinates. -/
structure Patch (n : ℕ) where
  N : ℕ
  count : ℕ
  eqn : Fin count → Vec N → ℂ
  equations_poly : ∀ i, Poly zCoord algC (eqn i)
  box : Label n → Vec N → Prop
  box_semi : ∀ L, Semi realCoords algR (box L)
  tag : Label n → Vec N → Prop
  tag_semi : ∀ L, Semi realCoords algR (tag L)

/-- Nonzero vector; equations vanish on the whole line
(so no homogeneity check needed). -/
def Patch.point (P : Patch n) (z : Vec P.N) : Prop :=
  z ≠ 0 ∧ ∀ i (c : ℂ), P.eqn i (fun j => c * z j) = 0

def simplex {k : ℕ} (t : Fin k → ℝ) : Prop :=
  (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1

def corner (i : Fin (m + 1)) (j : Fin (m + 1)) : ℝ := if j = i then 1 else 0

def face (i : Fin (m + 1)) (t : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i 0 t

abbrev Bary (m : ℕ) := Fin (m + 1) → ℝ

abbrev Graph (m N : ℕ) := Bary m × Vec N → Prop

def graphCoords (i : Fin (m + 1) ⊕ (Fin N × Bool)) (p : Bary m × Vec N) :=
  Sum.elim p.1 (fun j => realCoords j p.2) i

def near (ε x y : ℝ) : Prop := x < y + ε ∧ y < x + ε

/-- Graph of a continuous map on the simplex: coordinate ε,δ condition for
uniform continuity (includes uniqueness). -/
def valid (g : Graph m N) : Prop :=
  (∀ t, simplex t → ∃ z, g (t, z)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t u z w, simplex t → simplex u → (∀ i, near δ (t i) (u i)) →
      g (t, z) → g (u, w) →
      ∀ j, near ε (realCoords j z) (realCoords j w)

/-- Agreement on paired faces after projectivizing
(minors vanish; nonvanishing checked separately). -/
def glued (C : Stencil n m) (g : Fin C.count → Graph m N) : Prop :=
  ∀ e : Fin C.count × Fin (m + 1), ∀ t z w, simplex t →
    g e.1 (face e.2 t, z) →
    g (C.twin e).1 (face (C.twin e).2 t, w) →
    ∀ i j, z i * w j = z j * w i

namespace Patch

variable (P : Patch n) {k r : ℕ}

/-- Cut by additional equations. -/
def support (Y : Fin k → Vec P.N → ℂ) (z : Vec P.N) : Prop :=
  P.point z ∧ ∀ i (c : ℂ), Y i (fun j => c * z j) = 0

/-- Dimension ≤ r via r+1 linear forms avoiding simultaneous vanishing. -/
def dimLE (Y : Fin k → Vec P.N → ℂ) (r : ℕ) : Prop :=
  ∃ L : Fin (r + 1) → Vec P.N, ∀ z, P.support Y z →
    ∃ i, (∑ j, L i j * z j) ≠ 0

def drawn (C : Stencil n (2 * r)) (Y : Fin k → Vec P.N → ℂ)
    (g : Fin C.count → Graph (2 * r) P.N) : Prop :=
  P.dimLE Y r ∧
  (∀ s, valid (g s)) ∧
  glued C g ∧
  (∀ s t z, simplex t → g s (t, z) → P.support Y z ∧ P.box (C.whole s) z) ∧
  (∀ s i z, g s (corner i, z) → P.tag (C.vertex s i) z)

/-- There are support equations and actual semialgebraic simplices in that support,
realizing all labels and gluings. `overAlg = true` requires support over the
algebraics; simplex graphs still just semialgebraic over ℝ. -/
def realizes (overAlg : Bool) (r : ℕ) (C : Stencil n (2 * r)) : Prop :=
  ∃ (k : ℕ) (Y : Fin k → Vec P.N → ℂ)
    (g : Fin C.count → Graph (2 * r) P.N),
    (∀ i, Poly zCoord (fun c => overAlg = true → algC c) (Y i)) ∧
    (∀ s, Semi graphCoords (fun _ => True) (g s)) ∧
    P.drawn C Y g

end Patch
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Cycles
