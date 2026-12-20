module
import Mathlib.Topology.Algebra.Group.Order
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Attainment
import Mathlib.Analysis.Calculus.Deriv.Comp

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open OAI.NumberTheory.HeckeWeil.AR Filter Set
open scoped Topology DistRank

variable {L ι : Type*} [Fintype ι] {D : Deg L ℝ}

section
variable [Lattice L] [OrderBot L] [TopologicalSpace L]

lemma Weak.sortable (h : D.Weak) : D.Sortable where
  toFeasible := h.feasible
  sup := h.sup
  inf := h.inf
  supermod := h.supermod

lemma Weak.relativeLaw (h : D.Weak) : D.RelativeLaw :=
  ⟨h.sortable, h.usc⟩

end

variable [ValLat L] {p : Pens ι L} {x y : L} {s t : ℝ}

@[simp] lemma PHi_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PHi .empty t = D.hi (-t) := by simp [PHi]

@[simp] lemma PLo_empty (D : Deg L ℝ) [Nonempty L] (t : ℝ) :
    D.PLo .empty t = D.lo (-t) := by simp [PLo]

@[simp] lemma POpt_empty (D : Deg L ℝ) (t : ℝ) :
    D.POpt .empty t = D.Opt (-t) := by ext; simp [popt_iff_opt]

lemma POpt.toOpt (hx : D.POpt p t x) : (D.penalize p).Opt (-t) x :=
  (popt_iff_opt ..).mp hx

lemma POpt.reg (hx : D.POpt p t x) : D.Reg x := hx.1

lemma POpt.eq (hx : D.POpt p t x) : D.pObj p t x = D.P p t := hx.2

lemma Sortable.penalize (h : D.Sortable) (hp : p.Nonneg) :
    (D.penalize p).Sortable :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

section
variable [TopologicalSpace L] [ContinuousInf L] [ContinuousLen L]

lemma ClosedLaw.penalize (h : D.ClosedLaw) (hp : p.Nonneg) :
    (D.penalize p).ClosedLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (by fun_prop) ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

lemma RelativeLaw.penalize (h : D.RelativeLaw) (hp : p.Nonneg) :
    (D.penalize p).RelativeLaw :=
  h.plus (fun x => -p.loss x)
    (fun x y => by linear_combination hp.loss_submod x y)
    (by fun_prop) ⟨0, fun x _ => neg_nonpos.mpr (hp.loss_nonneg x)⟩

end

variable [OrderBot L] [LenZero L]

lemma Feasible.pObj_le_of_popt (h : D.Feasible) (hx : D.POpt p t x) (hy : D.Reg y) :
    D.pObj p t y ≤ D.pObj p t x :=
  (h.popt_iff.mp hx).2 _ hy

lemma Feasible.tangent_pObj (h : D.Feasible) (hx : D.Reg x) (p : Pens ι L) (s t : ℝ) :
    D.pObj p s x + (t-s) * len x ≤ D.P p t := by
  apply le_trans _ (h.pObj_le_P p t hx)
  exact le_of_eq (by unfold pObj; ring)

lemma Feasible.tangent_popt (h : D.Feasible) (hx : D.POpt p s x) (t : ℝ) :
    D.P p s + (t-s) * len x ≤ D.P p t :=
  hx.eq ▸ h.tangent_pObj hx.reg p s t

namespace Sortable
variable (h : D.Sortable) (hp : p.Nonneg)
include h hp

lemma d1_le_P (hx : D.Reg x) (hy : D.Reg y) (t a : ℝ) :
    a * d1 x y ≤ D.P p (t+a) + D.P p (t-a) - (D.pObj p t x + D.pObj p t y) := by
  rw [add_comm (D.P ..), P, P, pObj_eq_score, pObj_eq_score,
    show -(t-a) = -t+a by ring, show -(t+a) = -t-a by ring]
  exact (h.penalize hp).d1_le hx hy (-t) a

lemma stable_P (hd : DifferentiableAt ℝ (D.P p) t) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ⦃x y⦄, D.Reg x → D.Reg y →
      D.P p t - D.pObj p t x ≤ δ → D.P p t - D.pObj p t y ≤ δ → d1 x y < ε := by
  simp only [P, pObj_eq_score]
  exact (h.penalize hp).stable (differentiableAt_comp_neg.mp hd) hε

lemma popt_unique [Strict L] (hd : DifferentiableAt ℝ (D.P p) t)
    (hx : D.POpt p t x) (hy : D.POpt p t y) : x = y :=
  (h.penalize hp).opt_unique (differentiableAt_comp_neg.mp hd) hx.toOpt hy.toOpt

/-- Perturbation inequality for objectives with Lipschitz difference. -/
lemma P_le_of_mod {κ : Type*} [Fintype κ] {q : Pens κ L} {a : ℝ}
    (hx : D.Reg x)
    (lip : ∀ y, D.Reg y →
      D.pObj q s y - D.pObj p t y ≤ D.pObj q s x - D.pObj p t x + a * d1 x y) :
    D.P q s - D.pObj q s x ≤ D.P p (t+a) + D.P p (t-a) - 2 * D.pObj p t x := by
  rw [sub_le_iff_le_add, h.P_le_iff]
  intro y hy
  linear_combination lip y hy + h.d1_le_P hp hx hy t a

lemma P_append_approx {κ : Type*} [Fintype κ] {q : Pens κ L}
    (hx : D.POpt p t x) (hq : q.Nonneg) :
    |D.P (p.append q) t - (D.P p t - q.loss x)| ≤
      D.P p (t+q.mass) + D.P p (t-q.mass) - 2 * D.P p t := by
  rw [← hx.eq, ← pObj_append,
    abs_of_nonneg (sub_nonneg.mpr (h.pObj_le_P _ _ hx.reg))]
  refine h.P_le_of_mod hp hx.reg fun y _ => ?_
  rw [pObj_append, pObj_append]
  linear_combination (hq.loss_sub_le x y).trans
    (mul_le_mul_of_nonneg_left (gap_le_d1 ..) hq.mass_nonneg)

lemma P_push_approx (hx : D.POpt p t x) {w : ℝ} (hw : 0 ≤ w) (z : L) :
    |D.P (p.push w z) t - (D.P p t - w * gap x z)| ≤
      D.P p (t+w) + D.P p (t-w) - 2 * D.P p t := by
  simpa only [Pens.push, Pens.loss_single, Pens.mass_single] using
    h.P_append_approx hp hx ((Pens.single_nonneg w z).mpr hw)

/-- Small penalty derivative, uniform in the target cut. -/
lemma P_push_small (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ z,
      |D.P (p.push w z) t - (D.P p t - w * gap x z)| < ε * w := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_second_diff hd).eventually (gt_mem_nhds hε)] with w hw he z
  replace hw : 0 < w := hw
  exact lt_of_le_of_lt (h.P_push_approx hp hx hw.le z) ((div_lt_iff₀ hw).mp he)

lemma P_push_deriv (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) (z : L) :
    Tendsto (fun w => (D.P p t - D.P (p.push w z) t) / w) (𝓝[>] (0 : ℝ)) (𝓝 (gap x z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [self_mem_nhdsWithin, h.P_push_small hp hd hx hε] with w hw he
  replace hw : 0 < w := hw
  rw [Real.dist_eq, abs_sub_comm, sub_div' hw.ne', abs_div, abs_of_pos hw, div_lt_iff₀ hw]
  rw [show gap x z * w - (D.P p t - D.P (p.push w z) t) =
      D.P (p.push w z) t - (D.P p t - w * gap x z) by ring]
  exact he z

end Sortable

variable [MetricSpace L] [DistRank L] [IicComplete L]
variable {ι' : Type*} {l : Filter ι'} {z : ι' → ℝ} {w : ι' → L}

private lemma reflect_deriv {f : ℝ → ℝ} {v t : ℝ} {s s' : Set ℝ}
    (h : HasDerivWithinAt f (-v) s' (-t)) (hm : MapsTo Neg.neg s s') :
    HasDerivWithinAt (fun x => f (-x)) v s t := by
  simpa only [neg_mul_neg, mul_one] using!
    h.comp t (hasDerivAt_id' t).neg.hasDerivWithinAt hm

namespace ClosedLaw
variable (h : D.ClosedLaw) (hp : p.Nonneg)
include h hp

lemma PHi_opt (t : ℝ) : D.POpt p t (D.PHi p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).hi_opt _)

lemma PHi_reg (t : ℝ) : D.Reg (D.PHi p t) :=
  (h.PHi_opt hp t).reg

lemma le_PHi (hx : D.POpt p t x) : x ≤ D.PHi p t :=
  (h.penalize hp).le_hi hx.toOpt

lemma monotone_PHi : Monotone (D.PHi p) :=
  fun _ _ le => (h.penalize hp).antitone_hi (neg_le_neg le)

lemma popt_right (tz : Tendsto z l (𝓝[>] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PHi p t)) :=
  (h.penalize hp).opt_left (tendsto_neg_nhdsGT.comp tz) (hw.mono fun _ hi => hi.toOpt)

lemma hasDerivWithinAt_P_right (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PHi p t)) (Ioi t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_left (-t)) fun y hy => neg_lt_neg (show t < y from hy)

lemma PLo_opt (t : ℝ) : D.POpt p t (D.PLo p t) :=
  (popt_iff_opt ..).mpr ((h.penalize hp).lo_opt _)

lemma PLo_reg (t : ℝ) : D.Reg (D.PLo p t) :=
  (h.PLo_opt hp t).reg

lemma PLo_le (hx : D.POpt p t x) : D.PLo p t ≤ x :=
  (h.penalize hp).lo_le hx.toOpt

lemma monotone_PLo : Monotone (D.PLo p) :=
  fun _ _ le => (h.penalize hp).antitone_lo (neg_le_neg le)

lemma popt_left (tz : Tendsto z l (𝓝[<] t)) (hw : ∀ᶠ i in l, D.POpt p (z i) (w i)) :
    Tendsto w l (𝓝 (D.PLo p t)) :=
  (h.penalize hp).opt_right (tendsto_neg_nhdsLT.comp tz) (hw.mono fun _ lo => lo.toOpt)

lemma hasDerivWithinAt_P_left (t : ℝ) :
    HasDerivWithinAt (D.P p) (len (D.PLo p t)) (Iio t) t :=
  reflect_deriv ((h.penalize hp).hasDerivWithinAt_H_right (-t)) fun y hy => neg_lt_neg (show y < t from hy)

lemma PLo_le_PHi (t : ℝ) : D.PLo p t ≤ D.PHi p t := h.PLo_le hp (h.PHi_opt hp t)

lemma differentiableAt_P_iff :
    DifferentiableAt ℝ (D.P p) t ↔ D.PHi p t = D.PLo p t :=
  differentiableAt_comp_neg.trans (h.penalize hp).differentiableAt_H_iff

lemma hasDerivAt_P (hd : DifferentiableAt ℝ (D.P p) t) (hx : D.POpt p t x) :
    HasDerivAt (D.P p) (len x) t := by
  rw [← hasDerivWithinAt_univ]
  refine reflect_deriv (s' := univ) ?_ (mapsTo_univ ..)
  exact ((h.penalize hp).hasDerivAt_H (differentiableAt_comp_neg.mp hd) hx.toOpt).hasDerivWithinAt

lemma near_popt (hd : DifferentiableAt ℝ (D.P p) t)
    (hw : ∀ᶠ i in l, D.Reg (w i))
    (ht : Tendsto (fun i => D.pObj p t (w i)) l (𝓝 (D.P p t))) :
    Tendsto w l (𝓝 (D.PHi p t)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := h.stable_P hp hd hε
  filter_upwards [hw, ht.eventually (lt_mem_nhds (sub_lt_self _ hδ))] with i hi ho
  rw [DistRank.eq]
  exact near hi (h.PHi_reg hp t) (sub_le_comm.mp ho.le) (by rw [(h.PHi_opt hp t).eq]; simpa using hδ.le)

/-- Closure argument for proving a property of both extremal optimizers. -/
lemma popt_mem (c : Set L) (hc : IsClosed c)
    (hd : ∀ t, DifferentiableAt ℝ (D.P p) t → D.PHi p t ∈ c)
    (t : ℝ) : D.PHi p t ∈ c ∧ D.PLo p t ∈ c := by
  have d := dense_diff (h.convexOn_P p)
  constructor
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_right hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show t < u from hu)
    exact hu' hx (hd x dx)
  · refine hc.mem_of_frequently_of_tendsto (f := D.PHi p) ?_
      (h.popt_left hp tendsto_id (Eventually.of_forall fun x => h.PHi_opt hp x))
    intro n
    obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp n
    obtain ⟨x, dx, hx⟩ := d.exists_between (show u < t from hu)
    exact hu' hx (hd x dx)

end ClosedLaw
end OAI.NumberTheory.BSD.RADCOM.Deg
