module
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk.Opens
public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Fine

/-!
# Driver kit: elliptic section evaluation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk

open ED Poles ArithmeticGeometry.Langlands.Script
open scoped Scalar

variable {C : Ac.{0}} [Abel C] {α P V : Type} [AddCommGroup P] [Lattice P]
  {b : Board C α P V} [Scalar C] [Division] [TorsionData] [Module ℝ P] [Poles P]
  {D : Desk b} [AddCommGroup V] [Module Torsion.P V]

/-- Angles of theta evaluation on one axis of a desk.
Unbounded rational width, with denominator guard on multiplicative
and trilinear laws. The evaluations of columns open the lens lines. -/
structure Evaluator (D : Desk b) (i : α) (h : V → ℝ) (n : ℕ) where
  eval : V → ℚ → (Torsion.P → K0) →ₗ[K0] D.R
  shift (v) (d : ℚ) (f) : D.Shift (axial i (strip (d * h v))) (eval v d f)
  fine (v) (d : ℚ) (f) : D.Fine (axial i (d * h v, 0)) (eval v d f)
  zero (d f) : eval 0 d f = algebraMap K0 _ (f 0)
  one (v) : eval v 0 1 = 1
  mul (v) {d e : ℚ} (hd : d.den ≤ n) (he : e.den ≤ n)
      {f g} (hf : f ∈ Torsion.unary d) (hg : g ∈ Torsion.unary e) :
    eval v (d + e) (f * g) = eval v d f * eval v e g
  sniff {ι : Type} [Fintype ι] (v w) {d e f : ℚ}
      (hd : d.den ≤ n) (he : e.den ≤ n) (hf : f.den ≤ n)
      {g h k : ι → Torsion.P → K0}
      (hg : ∀ j, g j ∈ Torsion.unary d) (hh : ∀ j, h j ∈ Torsion.unary e)
      (hk : ∀ j, k j ∈ Torsion.unary f)
      (hm : ∀ s t, ∑ j, g j s * h j t * k j (s + t) = 0) :
    ∑ j, eval v d (g j) * eval w e (h j) * eval (v + w) f (k j) = 0
  opens (l : Lens V) (hl : l.Valid) :
    D.Opens (b.line i l) (axial i (strip (l.cost h)))
      (fun t => eval l.v l.width (l.theta t))

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Desk
