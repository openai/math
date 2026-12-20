module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Sorted
import OAI.NumberTheory.BSD.RADCOM.Pressure.PinLimit
import OAI.NumberTheory.BSD.RADCOM.Pressure.Optimizer

/-!
# Hard restrictions by endpoint penalties

`tendsto_clamped`: as soft penalties on both endpoints of a regular
interval tend to infinity, pressure converges to pressure restricted
to that interval (in a relative-law system). Indeed supermodularity
bounds the excess by the sum of the two endpoint excesses (pinning
each endpoint alone). The latter vanish by pin recovery.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Set Filter
open scoped Topology

variable {L ι : Type*} [ValLat L] [Fintype ι] {D : Deg L ℝ}
  {a b x : L} {p : Pens ι L} {R t : ℝ}

lemma clampedObj_diag (D : Deg L ℝ) (p : Pens ι L) (t : ℝ) (a : L) (R : ℝ) (x : L) :
    D.clampedObj p t a a R x = D.pObj p t x - R * d1 x a := by
  rw [clampedObj_eq, add_comm, ← d1_eq]

lemma clampedObj_mem (D : Deg L ℝ) (p : Pens ι L) (t R : ℝ) (hx : x ∈ Icc a b) :
    D.clampedObj p t a b R x = D.pObj p t x := by
  rw [clampedObj_eq, gap_of_le hx.1, gap_of_le hx.2, zero_add, mul_zero, sub_zero]

lemma clamped_diag_pin (D : Deg L ℝ) (p : Pens ι L) (t : ℝ) (a : L) (R : ℝ) :
    D.clamped p t a a R = -((D.penalize p).shift t).pinCost a R R := by
  rw [clamped, pinCost, neg_sub, P_shift, ← P_append]
  have h : D.P ((p.push R a).push R a) (t + R) =
      D.P (p.append (.single (R + R) a)) (t + R) := by
    refine D.P_loss_congr fun _ _ => ?_
    simp [add_mul, add_assoc]
  rw [h, add_comm t]

variable [OrderBot L] [LenZero L]

namespace Feasible
variable (h : D.Feasible) {c : ℝ}
include h

lemma clamped_le_iff :
    D.clamped p t a b R ≤ c ↔ ∀ x, D.Reg x → D.clampedObj p t a b R x ≤ c := by
  simp only [clamped, clampedObj, sub_le_iff_le_add, h.P_le_iff]

lemma clampedObj_le (p : Pens ι L) (t : ℝ) (a b : L) (R : ℝ) (hx : D.Reg x) :
    D.clampedObj p t a b R x ≤ D.clamped p t a b R :=
  h.clamped_le_iff.mp le_rfl x hx

lemma lt_clamped_iff :
    c < D.clamped p t a b R ↔ ∃ x, D.Reg x ∧ c < D.clampedObj p t a b R x := by
  simp [← not_le, h.clamped_le_iff]

lemma antitone_clamped (p : Pens ι L) (t : ℝ) (a b : L) : Antitone (D.clamped p t a b) := by
  intro r s hrs
  refine h.clamped_le_iff.mpr fun x hx => ?_
  refine le_trans ?_ (h.clampedObj_le p t a b r hx)
  rw [clampedObj_eq, clampedObj_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right hrs
    (add_nonneg (gap_nonneg ..) (gap_nonneg ..))) _

lemma restrict_le_clamped (ne : ∃ x, D.Reg x ∧ x ∈ Icc a b)
    (p : Pens ι L) (t R : ℝ) :
    (D.restrict (· ∈ Icc a b)).P p t ≤ D.clamped p t a b R := by
  refine (h.P_restrict_le_iff ne).mpr fun x hx hx' => ?_
  rw [← clampedObj_mem D p t R hx']
  exact h.clampedObj_le p t a b R hx

end Feasible

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

omit [OrderBot L] [LenZero L] in
lemma supermod_pObj (t : ℝ) {x y : L} (hx : D.Reg x) (hy : D.Reg y) :
    D.pObj p t x + D.pObj p t y ≤ D.pObj p t (x ⊓ y) + D.pObj p t (x ⊔ y) := by
  simp only [pObj]
  linarith only [h.supermod hx hy, hp.loss_submod x y, congrArg (t * ·) (len_val x y)]

/-- Clamping loss per competitor, controlled by pinning at the endpoints. -/
lemma clampedObj_bound (ha : D.Reg a) (hb : D.Reg b) (hab : a ≤ b) (t R : ℝ)
    (hx : D.Reg x) :
    D.clampedObj p t a b R x ≤
      D.pObj p t ((a ⊔ x) ⊓ b) +
        (D.clamped p t a a R - D.pObj p t a) +
        (D.clamped p t b b R - D.pObj p t b) := by
  have lower := h.clampedObj_le p t a a R (h.inf ha hx)
  have upper := h.clampedObj_le p t b b R (h.sup hx hb)
  rw [clampedObj_diag, d1_of_le inf_le_left, ← gap_eq] at lower
  have hd : len (x ⊔ b) - len b = gap x b := by rw [gap_eq]; linarith only [len_val x b]
  rw [clampedObj_diag, d1_of_ge le_sup_right, hd] at upper
  have hu := h.supermod_pObj hp t (h.sup ha hx) hb
  rw [sup_assoc, sup_eq_right.mpr (hab.trans le_sup_right)] at hu
  rw [clampedObj_eq]
  linear_combination h.supermod_pObj hp t ha hx + hu + lower + upper

lemma clamped_bound (ha : D.Reg a) (hb : D.Reg b) (hab : a ≤ b) (t R : ℝ) :
    D.clamped p t a b R ≤
      (D.restrict (· ∈ Icc a b)).P p t +
        (D.clamped p t a a R - D.pObj p t a) +
        (D.clamped p t b b R - D.pObj p t b) := by
  refine h.clamped_le_iff.mpr fun _ hx => ?_
  refine (h.clampedObj_bound hp ha hb hab t R hx).trans ?_
  exact add_le_add (add_le_add (h.pObj_le_P_restrict p t (h.inf (h.sup ha hx) hb)
    ⟨le_inf le_sup_left hab, inf_le_right⟩) le_rfl) le_rfl

end Sortable

open scoped DistRank
variable [PseudoMetricSpace L] [DistRank L]

lemma RelativeLaw.tendsto_clamped_diag (h : D.RelativeLaw) (ha : D.Reg a)
    (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a a) atTop (𝓝 (D.pObj p t a)) := by
  have he : ((D.penalize p).shift t).deg a = D.pObj p t a := by
    simp only [Deg.shift, Deg.plus, deg_penalize, pObj]
    ring
  rw [funext (D.clamped_diag_pin p t a)]
  simpa only [neg_neg, he] using
    (((h.penalize hp).shift t).tendsto_pinCost_diag (x := a) ha).neg

/-- Limit under hardening. -/
lemma RelativeLaw.tendsto_clamped (h : D.RelativeLaw) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (h.restrict_le_clamped ⟨a, ha, le_rfl, hab⟩ p t)
    (h.clamped_bound hp ha hb hab t)
  have he {x} (hx : D.Reg x) :
      Tendsto (fun R => D.clamped p t x x R - D.pObj p t x) atTop (𝓝 0) := by
    simpa using (h.tendsto_clamped_diag hx hp t).sub_const (D.pObj p t x)
  simpa only [add_zero] using
    ((he ha).const_add ((D.restrict (· ∈ Icc a b)).P p t)).add (he hb)

lemma Weak.tendsto_clamped (h : D.Weak) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

lemma Good.tendsto_clamped (h : D.Good) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

lemma ClosedLaw.tendsto_clamped (h : D.ClosedLaw) (ha : D.Reg a) (hb : D.Reg b)
    (hab : a ≤ b) (hp : p.Nonneg) (t : ℝ) :
    Tendsto (D.clamped p t a b) atTop (𝓝 ((D.restrict (· ∈ Icc a b)).P p t)) :=
  h.relativeLaw.tendsto_clamped ha hb hab hp t

end OAI.NumberTheory.BSD.RADCOM.Deg
