module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.MirrorProduct
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Check
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.Check.CheckProduct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular.ErrorProduct

/-!
# Tensor comparisons on products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular

open Cut Pt

open scoped Pointwise

variable {S : Space} {P Q : Palette S} {g : Sym} {s t : Set Wire}

open _root_.Filter Topology

variable {α : Type} {l : Filter α} {M : α → Mirror P g s} {N : α → Mirror Q g t}
  (j : Joint g s t)

private theorem combine {x y : α → ℝ}
    (hx : Tiny l (fun i => (M i).mass) x)
    (hy : Tiny l (fun i => (N i).mass) y) :
    Tiny l (fun i => ((M i).product (N i) j).mass)
      (fun i => x i * (N i).cap + (M i).cap * y i) := by
  simp only [Mirror.mass_product]
  have e := (hx.mul_const Q.base.rk_nonneg (fun i => (M i).mass_nonneg)).mul_right
    (fun i => (N i).mass_nonneg)
  have f := (hy.mul_const P.base.rk_nonneg (fun i => (N i).mass_nonneg)).mul_left
    (fun i => (M i).mass_nonneg)
  exact (e.add f).mono fun i => le_of_eq (by dsimp only [Mirror.cap]; ring)

private theorem Compatible.toll_product (m : Compatible l M) (n : Compatible l N)
    {X Y} (x : Gen P .one X) (y : Gen Q .one Y) :
    Tiny l (fun i => ((M i).product (N i) j).mass)
      (fun i => ((M i).product (N i) j).toll .one (P.base.corect Q.base X Y)) :=
  (combine j (m.gen x) (n.gen y)).mono fun i => (M i).toll_product (N i) j x y

theorem Compatible.product (m : Compatible l M) (n : Compatible l N) :
    Compatible l (fun i => (M i).product (N i) j) where
  loss_one := (combine j m.loss_one n.loss_one).mono fun i => (M i).loss_product (N i) j
  lo_one := m.toll_product j n (.lo _) (.lo _)
  seed := by
    rintro Z (⟨X,x,rfl⟩|⟨Y,y,rfl⟩)
    · rw [← Ivl.corect_lo_right (P.has x)]
      exact m.toll_product j n (.seed x) (.lo _)
    · rw [← Ivl.corect_lo_left _ (Q.has y)]
      exact m.toll_product j n (.lo _) (.seed y)

theorem Run.product (m : Run l M) (n : Run l N) :
    Run l (fun i => (M i).product (N i) j) where
  toCompatible := m.toCompatible.product j n.toCompatible
  shrink := by simpa only [Mirror.mass_product,mul_zero] using m.shrink.mul n.shrink
  pos := by
    filter_upwards [m.pos,n.pos] with i a b
    rw [Mirror.mass_product]; exact mul_pos a b
  check := by
    obtain ⟨c,hc,h⟩ := m.check
    obtain ⟨d,hd,k⟩ := n.check
    refine ⟨_, mul_pos hc hd, ?_⟩
    filter_upwards [h,k] with i a b
    obtain ⟨A⟩ := a
    obtain ⟨B⟩ := b
    exact ⟨A.product j B hd.le⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Regular
