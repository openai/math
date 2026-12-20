module
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalTensor
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Lipschitz bounds for torsion variation

The charge has the usual length properties when restricted to a torsion
interval (on which generic fiber is constant). In particular, against
a fixed object B or any of its cuts, rectangle product is Lipschitz on
such an interval with constant at most the rank of any bundle covering B.
We use the signed gaps of the charge.
-/

set_option maxHeartbeats 60000

public section
namespace OAI.NumberTheory.BSD.RADCOM.Coh
open Sheet OAI.NumberTheory.HeckeWeil.AR

variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}
variable {f g : W.C.Arr}

variable {Z : W.C.Cut}

/-! ## Order bounds -/

theorem gap_nonneg (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) : 0 ≤ W.charge.gap U V := by
  rw [Charge.gap, sub_nonneg]
  apply W.charge_le inf_le_left u
  rw [W.η.cut_infT u v, inf_eq_left.mpr e]

theorem gap_le_gap_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : V ≤ Z) :
    W.charge.gap U Z ≤ W.charge.gap U V := by
  have h : U ⊓ V ≤ U ⊓ Z := inf_le_inf le_rfl l
  have eq : W.η.cut (U ⊓ V) = W.η.cut U := by rw [W.η.cut_infT u v, inf_eq_left.mpr e]
  exact sub_le_sub_left (W.charge_le h (inf_le_left.trans u)
    (le_antisymm (W.η.cut_mono h) ((W.η.cut_mono inf_le_left).trans_eq eq.symm))) _

theorem gap_le_gap_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (l : Z ≤ U) :
    W.charge.gap Z V ≤ W.charge.gap U V := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup]
  apply sub_le_sub_right
  apply W.charge_le (sup_le_sup_right l V) (sup_le u v)
  rw [W.η.cut_sup, W.η.cut_sup, sup_eq_right.mpr e,
    sup_eq_right.mpr ((W.η.cut_mono l).trans e)]

theorem gap_map_le (u : U ≤ f.src.full) (v : V ≤ f.src.full)
    (e : W.η.cut U ≤ W.η.cut V) :
    W.charge.gap (f.map U) (f.map V) ≤ W.charge.gap U V := by
  rw [W.charge.gap_map f u]
  exact W.gap_le_gap_right u v e ((Arr.map_le_iff_le_comap v).mp le_rfl)

theorem gap_triangle (u : U ≤ A.full) (v : V ≤ A.full) (z : Z ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut V ≤ W.η.cut Z) :
    W.charge.gap U Z ≤ W.charge.gap U V + W.charge.gap V Z := by
  calc
    _ ≤ W.charge.gap U (V ⊓ Z) :=
      W.gap_le_gap_right u (inf_le_left.trans v)
        (by rw [W.η.cut_infT v z, inf_eq_left.mpr d]; exact e) inf_le_right
    _ = W.charge.gap U V + W.charge.gap (U ⊓ V) Z := by
      unfold Charge.gap
      rw [sub_add_sub_cancel, inf_assoc]
    _ ≤ _ := add_le_add le_rfl (W.gap_le_gap_left v z d inf_le_right)

/-! ## Bundle cylinder -/

theorem gap_mul_full (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (U * B.full) (V * B.full) = W.charge.gap U V * W.r B := by
  rw [W.charge.gap_eq_sup, W.charge.gap_eq_sup, ← Cut.sup_mul_cut,
    W.charge_mul_full (sup_le u v) b, W.charge_mul_full v b, W.η.cut_sup,
    sup_eq_right.mpr e, add_sub_add_left_eq_sub, sub_mul]

theorem gap_mul_swap (u : U ≤ A.full) (v : V ≤ A.full)
    {P Q : W.C.Cut} (p : P ≤ B.full) (q : Q ≤ B.full) :
    W.charge.gap (U * P) (V * Q) = W.charge.gap (P * U) (Q * V) := by
  rw [← Ob.map_swap_mul u p, ← Ob.map_swap_mul v q,
    W.charge.gap_map _ (by wt), (A.mono_swap B).comap_map (by wt)]

theorem gap_full_mul (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle B) :
    W.charge.gap (B.full * U) (B.full * V) = W.r B * W.charge.gap U V := by
  rw [W.gap_mul_swap le_rfl le_rfl u v, W.gap_mul_full u v e b, mul_comm]

theorem eta_mul_le {P Q : W.C.Cut} (u : U ≤ A.full) (v : V ≤ A.full)
    (p : P ≤ B.full) (q : Q ≤ B.full)
    (e : W.η.cut U ≤ W.η.cut V) (d : W.η.cut P ≤ W.η.cut Q) :
    W.η.cut (U * P) ≤ W.η.cut (V * Q) := by
  have bound := W.η.cut_le_fullT (Cut.mul_le_full u p)
  apply ((W.η.iso_splitT A B).mono.map_le_map_iff (by wt)).mp
  rw [W.η.split_cutT u p, W.η.split_cutT v q]
  exact mul_le_mul' e d

theorem gap_mul_im (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (b : W.Bundle f.src) :
    W.charge.gap (U * f.im) (V * f.im) ≤ W.charge.gap U V * W.r f.src := by
  have le := W.eta_mul_le u v (le_refl f.src.full) le_rfl e le_rfl
  rw [← W.gap_mul_full u v e b, ← Arr.map_id_mul_full f u, ← Arr.map_id_mul_full f v]
  exact W.gap_map_le (by wt) (by wt) le

/-! ## Bounds with an arbitrary cover -/

variable {D : W.C.Ob} {p : W.C.Arr}
variable (hp : p :ₒ D ⟶ B) (d : W.Bundle D) (ep : p.Epi)
include hp d ep

theorem gap_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (U * Z) (V * Z) ≤ W.charge.gap U V * W.r D := by
  let f := p ⊚ D.incl (p.comap Z)
  have s : f.src = D.sub (p.comap Z) := by simp [f]
  have b : W.Bundle f.src := by rw [s]; exact d.sub _
  have im : f.im = Z := by
    unfold f
    rwₒ [ Arr.im_comp_incl hp.src, ep.map_comap]
  rw [← im]
  apply (W.gap_mul_im u v e b).trans
  rw [s]
  exact mul_le_mul_of_nonneg_left (W.r_mono (D.incl_on _) (by wt)) (W.gap_nonneg u v e)

theorem gap_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U ≤ W.η.cut V) (z : Z ≤ B.full) :
    W.charge.gap (Z * U) (Z * V) ≤ W.r D * W.charge.gap U V := by
  rw [W.gap_mul_swap z z u v, mul_comm]
  exact W.gap_mul_right hp d ep u v e z

theorem d1_mul_right (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (U * Z) (V * Z) ≤ W.charge.d1 U V * W.r D := by
  rw [Charge.d1, Charge.d1, add_mul]
  exact add_le_add (W.gap_mul_right hp d ep u v e.le z) (W.gap_mul_right hp d ep v u e.ge z)

theorem d1_mul_left (u : U ≤ A.full) (v : V ≤ A.full)
    (e : W.η.cut U = W.η.cut V) (z : Z ≤ B.full) :
    W.charge.d1 (Z * U) (Z * V) ≤ W.r D * W.charge.d1 U V := by
  rw [Charge.d1, Charge.d1, mul_add]
  exact add_le_add (W.gap_mul_left hp d ep u v e.le z) (W.gap_mul_left hp d ep v u e.ge z)

theorem charge_mul_right (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (U * Z) ≤ W.charge U * W.r D := by
  simpa only [Cut.bot_mul_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_right hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

theorem charge_mul_left (u : U ≤ A.full) (e : W.η.cut U = ⊥) (z : Z ≤ B.full) :
    W.charge (Z * U) ≤ W.r D * W.charge U := by
  simpa only [Cut.mul_bot_cut, Charge.gap, inf_bot_eq, W.charge.zero, sub_zero] using
    W.gap_mul_left hp d ep u bot_le (le_of_eq (e.trans W.η.cut_bot.symm)) z

end OAI.NumberTheory.BSD.RADCOM.Coh
