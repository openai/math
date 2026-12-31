module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Loom.Beam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # P5 Bridge: defect calculus for the second anchor

A column pin reading, split in two pieces (event and complement), on the
low lattice after anchoring a row. Suppose the distinguished edge `z`
reads as one on one piece and zero on the other. This forces a Shannon
identity for `z` in any lattice term built from edges (more precisely any
generators with negligible loss under the column pin).

Raw estimates for one column. Tensions are losses on pairs of cuts to keep
track of substitutions. They only add on building a lattice term by meets
and joins; thus mismatches here will just come with expression-size factors.
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Loom

open NumberTheory.Langlands

structure Prism (L : Type*) [Lattice L] [Ranked L] where
  b : Bool → L → ℝ
  nonneg (i x) : 0 ≤ b i x
  mono (i) : Monotone (b i)
  supermod (i) : Supermodular (b i)
  cap (x) : b false x + b true x ≤ rk x

namespace Prism
variable {L : Type*} [Lattice L] [Ranked L] (p : Prism L)

/-- Pair deficit for piece i, using budget `rk −` reading on the opposite piece. -/
def bill (i : Bool) : L → L → ℝ :=
  tension (p.b i) (fun x => rk x - p.b (!i) x)

theorem submod (i) (x y u v) :
    p.bill i (x ⊔ u) (y ⊔ v) + p.bill i (x ⊓ u) (y ⊓ v) ≤ p.bill i x y + p.bill i u v :=
  tension_submod (p.mono i) (p.supermod i)
    (fun x y => by linarith only [rk_sup_add_rk_inf x y, p.supermod (!i) x y]) ..

private theorem read_le (i) (x) : p.b i x ≤ rk x - p.b (!i) x := by
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> linarith only [p.cap x]

private theorem lower (i) (x y) : rk x - p.b (!i) x ≤ p.b i y + p.bill i x y := by
  have h : p.b i (x ⊓ y) ≤ p.b i y := p.mono i inf_le_right
  unfold bill tension
  linarith only [h, p.read_le i y]

private theorem upper (i) (x y) : rk y - p.b (!i) y ≤ p.b i x + p.bill i x y := by
  have h : p.b i (x ⊓ y) ≤ p.b i x := p.mono i inf_le_left
  unfold bill tension
  linarith only [h, p.read_le i x]

theorem bill_nonneg (i) (x y) : 0 ≤ p.bill i x y := by
  linarith only [p.lower i x y, p.upper i x y, p.read_le i x, p.read_le i y]

variable [BoundedOrder L]

private theorem low (x z : L) :
    p.b true x - (p.b true ⊤ - p.b true z) ≤ rk (x ⊓ z) := by
  have h : p.b true (x ⊔ z) ≤ p.b true ⊤ := p.mono true le_top
  linarith only [h, p.supermod true x z, p.cap (x ⊓ z), p.nonneg false (x ⊓ z)]

omit [BoundedOrder L] in
private theorem high (x z : L) :
    rk (x ⊓ z) ≤ rk x - p.b false x + (rk z - p.b true z) := by
  have h : p.b false x + p.b true z ≤ rk (x ⊔ z) := le_trans
    (add_le_add (p.mono false le_sup_left) (p.mono true le_sup_right)) (p.cap _)
  linarith only [h, rk_sup_add_rk_inf x z]

/-- Raw Shannon estimate: substitute `x₀` for `x` on piece 0 and `x₁` on piece 1.
The error is the two substitution bills plus classification error at `z`. -/
theorem estimate (z x x₀ x₁ : L) :
    |rk x - (rk x₀ - rk (x₀ ⊓ z) + rk (x₁ ⊓ z))| ≤
      p.bill false x x₀ + p.bill true x x₁ + (rk z - p.b true z) + (p.b true ⊤ - p.b true z) := by
  rw [abs_sub_le_iff]
  constructor
  · linear_combination (norm := (apply le_of_eq; ring!)) p.cap x + p.high x₀ z + p.low x₁ z +
      p.lower false x x₀ + p.lower true x x₁
  · linear_combination (norm := (apply le_of_eq; ring!)) p.cap x + p.low x₀ z + p.high x₁ z +
      p.upper false x x₀ + p.upper true x x₁

omit [BoundedOrder L] in
theorem bill_self (i) (x) :
    p.bill i x x = 2 * (rk x - (p.b false x + p.b true x)) := by
  unfold bill tension
  rw [inf_idem]
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> ring

/-- Bills for substituting constants. -/
theorem bill_bot (z) :
    p.bill false z ⊥ ≤ (rk z - p.b true z) + rk (⊥ : L) := by
  simp only [bill, tension, Bool.not_false, inf_bot_eq]
  linarith only [p.nonneg true ⊥, p.nonneg false ⊥]

theorem bill_top (z) :
    p.bill true z ⊤ ≤
      (rk z - p.b true z) + (p.b true ⊤ - p.b true z) +
      (rk (⊤ : L) - (p.b false ⊤ + p.b true ⊤)) := by
  simp only [bill, tension, Bool.not_true, inf_top_eq]
  linarith only [p.nonneg false z]

end Prism

/-! ### Shannon estimate for terms -/

open Grid

variable {ι L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

namespace Beam

structure Shines (B : Beam L) (j : Seat) (p : Prism L) : Prop where
  top : rk (⊤ : L) - (p.b false ⊤ + p.b true ⊤) ≤ rate j.1
  mark (i k) :
    let x := B.mark i k
    rk x - (p.b false x + p.b true x) ≤ rate j.1
  purity : rk (B.bead j) - p.b true (B.bead j) ≤ rate j.1
  recall : p.b true ⊤ - p.b true (B.bead j) ≤ rate j.1

/-- The column pins after anchoring rows: loss is small on all remaining
edges and beads. The bead at that column reads almost like the event. -/
def Shimmers (B : Beam L) : Prop :=
  ∀ j, ∃ p, B.Shines j p

variable {B : Beam L} {j : Seat} {p : Prism L}

private theorem Shines.price (h : B.Shines j p)
    (s : Expr ι) (x y : ι → L) (b : Bool)
    (hyp : ∀ i,
      (∃ a k, x i = B.mark a k ∧ y i = x i) ∨
      (x i = B.bead j ∧ y i = if b then ⊤ else ⊥)) :
    p.bill b (s.eval x) (s.eval y) ≤ leaves s * (3 * rate j.1) := by
  have nn := rate_pos j.1
  refine term_bound _ (p.submod b) _ _ (fun _ => p.bill_nonneg ..) ?_ ?_ ?_ s
  · rw [p.bill_self]
    linarith only [h.top, nn]
  · rw [p.bill_self, rk_bot]
    linarith only [p.nonneg false ⊥, p.nonneg true ⊥, nn]
  · intro i
    rcases hyp i with ⟨a, k, hx, hy⟩|⟨hx, hy⟩
    · rw [hy, hx, p.bill_self]
      linarith only [h.mark a k, nn]
    · rw [hx, hy]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine (p.bill_bot _).trans ?_
        rw [rk_bot]
        linarith only [h.purity, nn]
      · simp only [↓reduceIte]
        exact (p.bill_top _).trans (by linarith only [h.purity, h.recall, h.top])

theorem Shimmers.expansion [DecidableEq ι] (hh : B.Shimmers)
    (s t : Expr ι) (x : ι → L) (i : ι)
    (hx : ∀ k, ∃ r c, x k = B.mark r c) (hi : x i = B.bead j) :
    let y (b : Bool) (k : ι) := if k = i then (if b then ⊤ else ⊥) else x k
    let w := s.eval x ⊓ t.eval x
    let w' (b : Bool) := s.eval (y b) ⊓ t.eval x
    |rk w - (rk (w' false) - rk (w' false ⊓ x i) + rk (w' true ⊓ x i))| ≤
      (2 + 6 * (leaves s + leaves t)) * rate j.1 := by
  obtain ⟨p, h⟩ := hh j
  intro y w w'
  have hb (b) :
      p.bill b w (w' b) ≤ (leaves s + leaves t) * (3 * rate j.1) := by
    rw [add_mul]
    unfold w w'
    refine (le_add_of_nonneg_left (p.bill_nonneg _ _ _)).trans <|
      (p.submod b ..).trans (add_le_add (h.price _ _ _ _ ?_) (h.price _ _ _ _ ?_))
    · intro k
      obtain ⟨r, c, he⟩ := hx k
      by_cases hk : k = i
      · subst k
        exact Or.inr ⟨hi, ite_eq_left rfl⟩
      · exact Or.inl ⟨r, c, he, ite_eq_right hk⟩
    · intro k
      obtain ⟨r, c, he⟩ := hx k
      exact Or.inl ⟨r, c, he, rfl⟩
  rw [hi]
  exact (p.estimate ..).trans (by linarith only [hb false, hb true, h.purity, h.recall])

end Beam
end OAI.ArithmeticGeometry.Langlands.Viaduct.Loom
