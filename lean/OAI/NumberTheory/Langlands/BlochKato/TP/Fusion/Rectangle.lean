module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fusion.Glue
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Fusion for pairs of unary cuts -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Fusion

variable {P L : Type*} [Lattice L] [AddCommGroup P] [Lattice P] [Module ℝ P]
variable {D : Length L} {X Y : P → L} {w : P →ₗ[ℝ] ℝ}
variable {r s k : ℝ}

theorem Cuts.near (h : Cuts D w X r k) (hk : 0 ≤ k)
    {a x} (ha : 0 ≤ a) (hx : 0 ≤ x) {ε : ℝ} (hε : 0 ≤ ε) (he : w x < w a + ε) :
    D.d (X a) ≤ D.d (X x) + ε * k := by
  rw [h.len ha, h.len hx, ← add_mul]
  refine mul_le_mul_of_nonneg_right (max_le ?_ (add_nonneg (le_max_right ..) hε)) hk
  apply le_trans _ (add_le_add_left (le_max_left _ _) _)
  linear_combination he.le

/-- A rectangle via its two axes' decrements. -/
structure Rectangle (D : Length L) (w : P →ₗ[ℝ] ℝ) (X Y : P → L) (r s k : ℝ) : Prop where
  nonneg : 0 ≤ k
  zero : X 0 = Y 0
  left : Cuts D w X r (max s 0 * k)
  right : Cuts D w Y s (max r 0 * k)
  length {x y} : 0 ≤ x → 0 ≤ y →
    D.d (X x ⊓ Y y) = max (r - w x) 0 * (max (s - w y) 0 * k)

variable [IsOrderedAddMonoid P] [PosSMulMono ℝ P]

/-- The triangular test predicate on a rectangle has the fusion property. -/
theorem Rectangle.pairFusion (h : Rectangle D w X Y r s k) (hw : Monotone w)
    {Z : L} (ok : D.ok Z) (hz : Z ≤ X 0) :
    PairFusion w (fun x y => Z ≤ X x ⊔ Y y) where
  left hy := h.left.fuses hw (h.right.ok hy)
    ((h.right.anti le_rfl hy).trans h.zero.ge) _ (fun _ hx => h.length hx hy) hz
  right {x} hx := by
    simp only [sup_comm (X x)]
    apply h.right.fuses hw (h.left.ok hx) ((h.left.anti le_rfl hx).trans h.zero.le)
      (max (r - w x) 0 * k) _ (hz.trans h.zero.le)
    intro y hy
    rw [inf_comm, h.length hx hy, mul_left_comm]
  limit {x y} hh := by
    obtain ⟨hx,hy⟩ : 0 ≤ x ∧ 0 ≤ y := by
      obtain ⟨_,_,a,b,c,d,_⟩ := hh 1 one_pos
      exact ⟨a.trans b, c.trans d⟩
    have x' := h.left.ok hx
    have y' := h.right.ok hy
    refine sup_eq_left.mp (D.eq (D.sup x' y') (D.sup (D.sup x' y') ok)
      le_sup_left ?_).symm
    let p := max s 0 * k
    let q := max r 0 * k
    have hp : 0 ≤ p := mul_nonneg (le_max_right ..) h.nonneg
    have hq : 0 ≤ q := mul_nonneg (le_max_right ..) h.nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    have hr : 0 < 1 + (p+q) := add_pos_of_pos_of_nonneg one_pos (add_nonneg hp hq)
    let t := ε / (1 + (p+q))
    have t0 : 0 < t := div_pos hε hr
    obtain ⟨a,b,a0,ax,b0,by',aw,bw,hab⟩ := hh t t0
    have a' := h.left.ok a0
    have b' := h.right.ok b0
    have xe := h.left.anti a0 ax
    have ye := h.right.anti b0 by'
    refine (D.mono (D.sup (D.sup x' y') ok) (D.sup a' b')
      (sup_le (sup_le_sup xe ye) hab)).trans ?_
    have eq : t * (1 + (p+q)) = ε := div_mul_cancel₀ _ hr.ne'
    have m := D.mono (D.inf x' y') (D.inf a' b') (inf_le_inf xe ye)
    linear_combination D.valuation a' b' - D.valuation x' y' + m +
      h.left.near hp a0 hx t0.le aw + h.right.near hq b0 hy t0.le bw + eq + t0.le

end OAI.NumberTheory.Langlands.BlochKato.TP.Fusion
