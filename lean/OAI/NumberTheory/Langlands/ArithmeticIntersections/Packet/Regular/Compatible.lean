module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Mirror
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Tiny

/-!
# Comparison compatibility

If a family of mirrors has negligible loss (almost full left
projection) and negligible toll on the seed predicates and zero,
this propagates to all generated predicates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open _root_.Filter Topology
open scoped Pointwise

variable {S : Space} {P : Palette S} {g : Sym} {s : Set Wire}
variable {α : Type} {l : Filter α} {M : α → Mirror P g s}

theorem Mirror.mass_nonneg (N : Mirror P g s) : 0 ≤ N.mass := N.B.rk_nonneg

structure Compatible (l : Filter α) (M : α → Mirror P g s) : Prop where
  loss_one : Tiny l (fun t => (M t).mass) (fun t => (M t).loss .one)
  lo_one : Tiny l (fun t => (M t).mass) (fun t => (M t).toll .one P.base.lo)
  seed {X} : P.seed X → Tiny l (fun t => (M t).mass) (fun t => (M t).toll .one X)

namespace Mirror

variable (N : Mirror P g s) {a b c : Shape} {X Y R : Cut S}

theorem toll_prod :
    N.toll (a ⋈ b) (X.prod Y) = N.toll a X + N.toll b Y := by
  unfold toll lift
  rw [block_join,N.pass.prod,defect_prod]

theorem toll_hi : N.toll a (P.arr a).hi = 0 := by
  rw [toll,lift_hi,defect, ← Ivl.smul_hi,N.right_hi,Cut.gap_of_le inf_le_right]

theorem toll_inf (x : Gen P a X) (y : Gen P a Y) :
    N.toll a (X ⊓ Y) ≤ N.toll a X + N.toll a Y := by
  rw [toll,lift,N.pass.inf x y]
  exact defect_inf ..

theorem toll_sup (x : Gen P a X) (y : Gen P a Y) :
    N.toll a (X ⊔ Y) ≤ N.loss a + (N.toll a X + N.toll a Y) := by
  rw [toll,lift,N.pass.sup x y]
  exact defect_sup _ _ (N.has_lift x.has) (N.has_lift y.has)

theorem toll_ident : N.toll (a ⋈ a) (P.arr a).ident ≤ N.toll a (P.arr a).lo := by
  rw [toll,lift,N.pass.ident,block_join,toll,lift_lo]
  exact defect_ident g ((N.block_le a).trans_eq (N.right_hi a).symm)

theorem toll_rev : N.toll (b ⋈ a) R.rev = N.toll (a ⋈ b) R := by
  unfold toll lift
  rw [N.pass.rev,block_join,block_join,←rev_prod,defect_rev]

theorem toll_dom (r : Gen P (a ⋈ b) R) :
    N.toll a R.dom ≤ N.loss a + N.loss b +
      (N.toll (a ⋈ b) R + N.toll a (P.arr a).lo) := by
  have rel : (N.lift _ R).Rel (N.left a) (N.left b) :=
    (N.left_join a b) ▸ N.has_lift r.has
  rw [toll,lift,N.pass.dom r,toll,toll,lift_lo]
  exact defect_dom _ _ _ rel

theorem toll_rotate (r : Gen P (a ⋈ b ⋈ c) R) :
    N.toll (b ⋈ c ⋈ a) (rot R) = N.toll (a ⋈ b ⋈ c) R := by
  unfold toll lift
  simp only [N.pass.rotate r,block_join]
  rw [←rot_prod,defect_rot]

theorem toll_lip (x : Gen P a X) (y : Gen P a Y) :
    N.toll a X ≤ N.toll a Y + dist X Y * N.mass := by
  have d := N.pass.dist_paint x y
  rw [Ivl.rk_smul] at d
  rw [mass, ← d]
  exact defect_lip ..

end Mirror

namespace Compatible

variable (h : Compatible l M)
include h

theorem loss (a) : Tiny l (fun t => (M t).mass) (fun t => (M t).loss a) := by
  induction a with
  | one => exact h.loss_one
  | join _ _ p q =>
    simpa only [Mirror.loss, Mirror.left_join, Mirror.block_join, shortfall_prod] using p.add q

theorem lo (a) : Tiny l (fun t => (M t).mass) (fun t => (M t).toll a (P.arr a).lo) := by
  induction a with
  | one => exact h.lo_one
  | join _ _ p q =>
    simpa only [arr_join, Ivl.prod_lo, Mirror.toll_prod] using p.add q

theorem gen {a X} (x : Gen P a X) :
    Tiny l (fun t => (M t).mass) (fun t => (M t).toll a X) := by
  induction x with
  | seed x => exact h.seed x
  | lo => exact h.lo _
  | hi =>
    simp only [Mirror.toll_hi]
    exact tiny_zero fun t => (M t).mass_nonneg
  | inf x y p q => exact (p.add q).mono fun t => (M t).toll_inf x y
  | sup x y p q => exact ((h.loss _).add (p.add q)).mono fun t => (M t).toll_sup x y
  | prod _ _ p q => simpa only [Mirror.toll_prod] using p.add q
  | ident a => exact (h.lo a).mono fun t => (M t).toll_ident
  | rev _ p => simpa only [Mirror.toll_rev] using p
  | @dom a b _ r p =>
    exact (((h.loss a).add (h.loss b)).add (p.add (h.lo a))).mono fun t => (M t).toll_dom r
  | rotate r p => simpa only [Mirror.toll_rotate _ r] using p
  | @limit a X u x hl p =>
    intro ε e
    obtain ⟨n,d⟩ : ∃ n, dist (u n) X < ε/2 :=
      (Metric.tendsto_nhds.mp hl _ (half_pos e)).exists
    filter_upwards [p n _ (half_pos e)] with t ht
    calc
      _ ≤ (M t).toll a (u n) + dist X (u n) * (M t).mass :=
        (M t).toll_lip (.limit x hl) (x n)
      _ ≤ ε/2 * (M t).mass + ε/2 * (M t).mass :=
        add_le_add ht (mul_le_mul_of_nonneg_right
          ((dist_comm ..).trans_le d.le) (M t).mass_nonneg)
      _ = _ := by rw [← add_mul,add_halves]

end Compatible
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
