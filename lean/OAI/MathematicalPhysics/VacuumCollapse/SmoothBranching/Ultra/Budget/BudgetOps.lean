module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetPow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Arithmetic utilities on budget relations

A small API, extending `BudgetPow`. For convenience and speed situations
where the more general growth automation is not needed.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget

set_option autoImplicit false
public section

open scoped Grow

variable {b c : Budget} {w x y z : Hy ℝ}

lemma SameOrder.refl (x : Hy ℝ) : x ≐[b] x := ⟨.rfl, .rfl⟩

lemma SameOrder.rfl : x ≐[b] x := .refl _

lemma SameOrder.symm (h : x ≐[b] y) : y ≐[b] x := ⟨h.2, h.1⟩

lemma SameOrder.trans (h : x ≐[b] y) (g : y ≐[b] z) : x ≐[b] z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩

lemma SameOrder.of_ev_eq (e : Ev (x = y)) : x ≐[b] y :=
  ⟨.of_ev_eq e, .of_ev_eq (e.mono Eq.symm)⟩

lemma SameOrder.mono (h : x ≐[b] y) (le : b ≤ c) : x ≐[c] y :=
  ⟨h.1.mono le, h.2.mono le⟩

lemma StrictBound.antitone (h : x ≺[b] y) (le : c ≤ b) : x ≺[c] y :=
  fun g => h (g.mono le)

lemma Bound.trans_strict (h : x ≲[b] y) (g : y ≺[b] z) : x ≺[b] z :=
  fun p => g (p.trans h)

lemma StrictBound.trans_bound (h : x ≺[b] y) (g : y ≲[b] z) : x ≺[b] z :=
  fun p => h (g.trans p)

lemma StrictBound.trans (h : x ≺[b] y) (g : y ≺[b] z) : x ≺[b] z :=
  h.trans_bound g.bound

lemma SameOrder.mul (h : x ≐[b] y) (g : z ≐[b] w) : x * z ≐[b] y * w :=
  ⟨h.1.mul g.1, h.2.mul g.2⟩

lemma SameOrder.inv (h : x ≐[b] y) : x⁻¹ ≐[b] y⁻¹ := by ugrow [h]

lemma SameOrder.div (h : x ≐[b] y) (g : z ≐[b] w) : x / z ≐[b] y / w := by
  simpa only [div_eq_mul_inv] using h.mul g.inv

lemma SameOrder.abs_self (x : Hy ℝ) : |x| ≐[b] x :=
  ⟨.abs .rfl, .of_abs_le (.of_forall (abs_abs _).ge)⟩

lemma Bound.inv_rev (h : x ≲[b] y) (hx : Ev (x ≠ 0)) : y⁻¹ ≲[b] x⁻¹ := by ugrow [h,hx]

lemma Bound.div_same (h : x ≲[b] y) (g : z ≐[b] w) : x / z ≲[b] y / w := by
  simpa only [div_eq_mul_inv] using h.mul g.inv.1

lemma Bound.div_unscale (h : x / z ≲[b] y) (hz : Ev (z ≠ 0)) : x ≲[b] y * z :=
  .trans (.of_ev_eq (hz.mono fun hz => (div_mul_cancel₀ _ hz).symm)) (h.mul .rfl)

lemma Bound.div_scale (h : x ≲[b] y * z) : x / z ≲[b] y := by ugrow [h]

lemma Bound.div_one (h : x ≲[b] y) : x / y ≲[b] 1 :=
  Bound.div_scale (h.trans (.of_ev_eq (.of_forall (one_mul _).symm)))

lemma Bound.div_unit (h : x ≲[b] y) (g : 1 ≲[b] z) : x / z ≲[b] y :=
  Bound.div_scale <| (Bound.of_ev_eq (.of_forall (mul_one _).symm)).trans (h.mul g)

lemma Bound.cancel_right (h : x * z ≲[b] y * z) (hz : Ev (z ≠ 0)) : x ≲[b] y :=
  .trans (.of_ev_eq (hz.mono fun hz => (mul_div_cancel_right₀ _ hz).symm)) h.div_scale

lemma Bound.cancel_left (h : z * x ≲[b] z * y) (hz : Ev (z ≠ 0)) : x ≲[b] y :=
  Bound.cancel_right ((Bound.of_ev_eq (.of_forall (mul_comm ..))).trans
    (h.trans (.of_ev_eq (.of_forall (mul_comm ..))))) hz

lemma StrictBound.mul_bound (h : x ≺[b] y) (g : z ≲[b] w) (nw : Ev (w ≠ 0)) :
    x * z ≺[b] y * w :=
  fun p => h ((p.trans (.mul .rfl g)).cancel_right nw)

lemma StrictBound.mul (h : x ≺[b] y) (g : z ≺[b] w) : x * z ≺[b] y * w :=
  h.mul_bound g.bound g.nz

lemma StrictBound.div_scale (h : x ≺[b] y * z) : x / z ≺[b] y := by ugrow [h]

lemma StrictBound.add (h : x ≺[b] z) (g : y ≺[b] z) : x + y ≺[b] z := by
  rcases b.total x y with e|e
  · exact (e.add .rfl).trans_strict g
  · exact (Bound.add .rfl e).trans_strict h

lemma StrictBound.sub (h : x ≺[b] z) (g : y ≺[b] z) : x - y ≺[b] z := by
  rcases b.total x y with e|e
  · exact (e.sub .rfl).trans_strict g
  · exact (Bound.sub .rfl e).trans_strict h

lemma Bound.gap_trans (h : x - y ≲[b] w) (g : y - z ≲[b] w) : x - z ≲[b] w :=
  .trans (.of_ev_eq (.of_forall (sub_add_sub_cancel ..).symm)) (h.add g)

lemma Bound.gap_symm (h : x - y ≲[b] w) : y - x ≲[b] w :=
  .trans (.of_ev_eq (.of_forall (neg_sub ..).symm)) h.neg

lemma Bound.gap_self : x - x ≲[b] w :=
  .trans (.of_ev_eq (.of_forall (sub_self ..))) .zero

lemma Bound.equal_zero (h : x ≲[b] 0) : Ev (x = 0) := by ugrow [h]

variable {E : Hy (Type*)} [∀ [UIdx], SeminormedAddCommGroup E] {f g h : Family E}

lemma Bound.norm_of_le (h : Ev (‖f‖ ≤ x)) (hx : x ≲[b] y) : ‖f‖ ≲[b] y :=
  .trans (.of_le (.of_forall (norm_nonneg _)) h) hx

lemma Bound.norm_ev_eq (h : Ev (f = g)) : ‖f‖ ≲[b] ‖g‖ :=
  .of_ev_eq (h.mono (congrArg _))

lemma Bound.norm_zero_bound : ‖(0 : E)‖ ≲[b] x :=
  .trans (.of_ev_eq (.of_forall norm_zero)) .zero

lemma Bound.norm_gap_self : ‖f - f‖ ≲[b] x :=
  .trans (.norm_ev_eq (.of_forall (sub_self _))) .norm_zero_bound

lemma Bound.norm_add (p : ‖f‖ ≲[b] x) (q : ‖g‖ ≲[b] x) : ‖f + g‖ ≲[b] x :=
  .norm_of_le (.of_forall (norm_add_le ..)) (p.add q)

lemma Bound.norm_sub (p : ‖f‖ ≲[b] x) (q : ‖g‖ ≲[b] x) : ‖f - g‖ ≲[b] x :=
  .norm_of_le (.of_forall (norm_sub_le ..)) (p.add q)

lemma Bound.norm_gap_trans (p : ‖f - g‖ ≲[b] x) (q : ‖g - h‖ ≲[b] x) :
    ‖f - h‖ ≲[b] x :=
  .trans (.norm_ev_eq (.of_forall (sub_add_sub_cancel ..).symm)) (p.norm_add q)

lemma Bound.norm_gap_symm (p : ‖f - g‖ ≲[b] x) : ‖g - f‖ ≲[b] x :=
  .trans (.of_ev_eq (.of_forall (norm_sub_rev ..))) p

lemma StrictBound.norm_add (p : ‖f‖ ≺[b] x) (q : ‖g‖ ≺[b] x) : ‖f + g‖ ≺[b] x :=
  (Bound.norm_of_le (.of_forall (norm_add_le ..)) .rfl).trans_strict (p.add q)

lemma StrictBound.norm_gap_symm (p : ‖f - g‖ ≺[b] x) : ‖g - f‖ ≺[b] x :=
  Bound.trans_strict (Bound.norm_gap_symm .rfl) p

lemma StrictBound.norm_gap_trans (p : ‖f - g‖ ≺[b] x) (q : ‖g - h‖ ≺[b] x) :
    ‖f - h‖ ≺[b] x :=
  Bound.trans_strict (.norm_ev_eq (.of_forall (sub_add_sub_cancel ..).symm)) (p.norm_add q)

lemma SameOrder.norm_of_close (p : ‖f - g‖ ≺[c] ‖g‖) : ‖f‖ ≐[b] ‖g‖ := by
  have pc : ‖f - g‖ ≺[base] ‖g‖ := p.antitone (base_le _)
  refine SameOrder.mono ⟨?_, ?_⟩ (base_le _)
  · exact .trans (.norm_ev_eq (.of_forall (sub_add_cancel ..).symm))
      (pc.bound.norm_add .rfl)
  · by_contra e
    have el : ‖g‖ ≺[base] ‖g‖ :=
      Bound.trans_strict (.norm_ev_eq (.of_forall (sub_add_cancel ..).symm))
        (pc.norm_gap_symm.norm_add e)
    exact el .rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget
