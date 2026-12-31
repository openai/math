module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.MTest

/-!
# Marks and caps API

Bridge between the unary markers and points of the cap geometry. Summing three
marks with a torsion shift produces columns satisfying the tests `Wall.Rel`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

open Code

variable [Division] [TorsionData] {R : Type} [CommRing R] [Algebra K0 R]

structure Active (x : Mark R) : Prop where
  regular : x.Regular
  pair : ∃ s t : R, s * x.eval 2 (Edges.col false) + t * x.eval 2 (Edges.col true) = 1

def Sniff (x y z : Mark R) : Prop :=
  ∀ {ι : Type} [Fintype ι] {d e f : ℚ} {A B C : ι → P → K0},
    (∀ i, A i ∈ unary d) → (∀ i, B i ∈ unary e) → (∀ i, C i ∈ unary f) →
    (∀ s t, ∑ i, A i s * B i t * C i (s+t) = 0) →
    ∑ i, x.eval d (A i) * y.eval e (B i) * z.eval f (C i) = 0

variable [Phases] [Quartic] [Package]

def shift (a : P) (i : Vec) : P → K0 := Edges.shift4 a (fun p => coords p i)

def column (x : Mark R) (a : P) (i : Vec) : R := x.eval 4 (shift a i)

/-- Location of a mark. -/
def loc (x : Mark R) : Line R :=
  Classical.epsilon fun l => ∃ Q, Projects Q (column x 0) ∧ Caps Q l

class ActorLaws : Prop where
  coords_basis : ∃ b : Module.Basis Vec K0 (code 4 0), ∀ i, (b i).val = fun p => coords p i
  shift_mem (a i) : shift a i ∈ unary 4
  active_zero (R : Type) [CommRing R] [Algebra K0 R] : Active (Mark.zero R)
  loc_zero (R : Type) [CommRing R] [Algebra K0 R] : loc (Mark.zero R) = 0
  caps {R : Type} [CommRing R] [Algebra K0 R] {x : Mark R}
    (hx : Active x) (a Q) :
    Caps Q (loc x + tor R (red a)) ↔ Projects Q (column x a)
  add {R : Type} [CommRing R] [Algebra K0 R] {x y z : Mark R}
    (hx : Active x) (hy : Active y) (hz : Active z) (h : Sniff x y z) :
    loc z = loc x + loc y
  rel {R : Type} [CommRing R] [Algebra K0 R] (w : Wall R)
    (hx : Active w.x) (hy : Active w.y) (hz : Active w.z)
    {a : P} {Q} (h : Caps Q (loc w.x + loc w.y + loc w.z + tor R (red a)))
    (i j k) : w.Rel 4 (shift a i) (shift a j) (Q i k) (Q j k)
  pair {R : Type} [CommRing R] [Algebra K0 R]
    (x : Mark R) (h : x.Regular) (a : P) (D : AddSubgroup R) (s t : R)
    (row : s * x.eval 2 (Edges.col false) + t * x.eval 2 (Edges.col true) = 1)
    (cost : ∀ i j : ℕ, i+j = 5 → ∀ g ∈ unary 6, s^i * t^j * x.eval 6 g ∈ D) :
    ∃ r : Vec → R, (∀ i, r i ∈ D) ∧ column x a ⬝ᵥ r = 1

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap
