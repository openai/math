module

public import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Rays
import OAI.MathematicalPhysics.NewtonianGravity.One.SD.Hits
import OAI.MathematicalPhysics.NewtonianGravity.Cluster
import OAI.MathematicalPhysics.NewtonianGravity.Geometry

/-!
# The impulse and lever arm (Paper I SD)

Completing the dynamics proof. We have hits on adjacent edges i,j,
the second one a stop. We study through time U, a little after the
hit on i.

* We estimate accelerations by the field from i alone; this uses
  our charge parameter as well as distance control from the previous
  angular momentum analysis.
* We estimate the impulse as in the paper, freezing angular momentum
  to express the field (approximately) as a derivative using the
  direction vector. For integrating errors, again we use the charge
  parameter. There is no need for precise total variation of direction.
* We freeze the lever arm on j at a suitable constant multiple
  of the unit direction, and thus can use the same primitive
  to estimate change of angular momentum on j.
* The resulting prediction contradicts the gap from our certificate.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One.SD

open Set Ul

section
variable [World]

@[ultra] def G (x : E) := std grav x

lemma G_eq (x : E) : G x = ((un x)^3)⁻¹ • x := by transfer; rfl

lemma un_G (x : E) : un (G x) = ((un x)^2)⁻¹ := by
  transfer
  exact norm_grav _

lemma G_neg (x : E) : G (-x) = -G x := by
  transfer; exact grav_neg _

variable [Scale]

lemma G_diff {x y : E} (hy : 1 ≺ un y) (hxy : un (x - y) ≼ 1) :
    un (G x - G y) ≼ ((un y)^3)⁻¹ := by
  let r := min (un x) (un y)
  have hr : 0 < r := by utrop [hy, hxy]
  have h : un (G x - G y) ≤ 4 * un (x - y) / r^3 := by
    unfold r at hr ⊢
    transfer [hr]
    intro hr
    exact norm_grav_sub_le hr (min_le_left ..) (min_le_right ..)
  utrop [h, hxy, hy]

lemma cost_sum {ι : Type} {s : Finset ι} {f : ι → E} {w B : K}
    (h : ∀ i ∈ s, w * un (f i) ≼ B) :
    w * un (∑ i ∈ s, f i) ≼ B := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; trop
  | @insert i s hn ih =>
    rw [Finset.sum_insert hn]
    trop [ih fun j hj => h j (Finset.mem_insert_of_mem hj), h i (Finset.mem_insert_self ..)]

namespace Stage

variable [Stage] {t : K} {a b : Vertex}

/-! ## Site accelerations -/

def acc (a) (t : K) :=
  s.upos a (m.ua (arc.q t))

lemma ddy_eq (k : Edge) (t) : ddy k t = acc k.dst t - acc k.src t := rfl

open Classical in
/-- Subtract off a model field from one site. -/
lemma field_sub (hab : a ≠ b) (t) (z : E) :
    std (s.wt a) • (acc a t - std (s.wt b) • z) =
      ∑ u ∈ s.part a, ∑ v ∈ (s.part a)ᶜ,
        std (m u * m v) • (G ((arc.q t).at v - (arc.q t).at u) -
          if v ∈ s.part b then z else 0) := by
  have filt : (s.part a)ᶜ.filter (· ∈ s.part b) = s.part b := by
    ext x
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun xb =>
      Finset.mem_compl.mpr (Finset.disjoint_left.mp (s.disj hab.symm) xb))
  unfold acc
  transfer
  simp only [smul_sub, Finset.sum_sub_distrib]
  apply congrArg₂ (· - ·)
  · exact s.hm.smul_center_accel _ _
  simp only [smul_ite, smul_zero, ← Finset.sum_filter, filt]
  change m.weight (s.part a) • m.weight (s.part b) • (_ : V 3) = _
  rw [smul_smul, Mass.weight, Mass.weight, Finset.sum_mul, Finset.sum_smul]
  simp only [Finset.mul_sum, Finset.sum_smul]

namespace Scenario

variable [Scenario]

abbrev J := Icc τ U

lemma mem (ht : t ∈ J) : t ∈ I := earlier_event U_mem ht

lemma early (ht : t ∈ J) : t ≼ (R i).r :=
  (Scale.g.of_le (pos (mem ht)).le ht.2).trans U_le

lemma width_dist_i (ht : t ∈ J) : width t ≼ un (y i t) :=
  width_dist (mem ht) fast

lemma flip (t) : side i.dst i.src t = -y i t := s.uedge_swap ..

omit [Scenario] in
lemma coef_bound (b : Vertex) : coef s b ≼ 1 := by utrop <coef>

lemma Δ_le : Δ ≺ κ := by utrop <Δ, κ> [wide i, noise_κ]

lemma field_cost (ht : t ∈ J) : width t * un (G (y i t)) ≼ κ := by
  trop [un_G (y i t), width_dist_i ht, distance ht]

lemma off_acc (ht : t ∈ J) (h₁ : a ≠ i.src) (h₂ : a ≠ i.dst) :
    width t * un (acc a t) ≼ Δ := by
  obtain ⟨b, ne, force⟩ := (clear (mem ht)).acc a
  have other : ¬ Ends i a b := fun h => h.elim (fun h => h₁ h.1) (fun h => h₂ h.1)
  utrop <acc, side> [force, cheap ht ne other, noise_Δ]

/-- On the two endpoints of i, the point field suffices with error Δ. -/
lemma on_acc (ht : t ∈ J) (pair : Ends i a b) :
    width t * un (acc a t - std (s.wt b) • G (side a b t)) ≼ Δ := by
  classical
  apply (show ∀ x : E, width t * un (std (s.wt a) • x) ≼ Δ → width t * un x ≼ Δ by
    have h : 0 < std (s.wt a) := by transfer; exact s.wt_pos _
    intro x p; trop [p, h])
  have shape : a ≠ b ∧ un (side a b t) = un (y i t) := by
    rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨i.ne, rfl⟩
    · exact ⟨i.ne.symm, by rw [flip, un_neg]⟩
  rw [field_sub shape.1]
  refine cost_sum fun u hu => cost_sum fun v hv => ?_
  split_ifs with hb
  · have close : un ((arc.q t).at v - (arc.q t).at u - side a b t) ≼ 1 := by
      vtrop <side, Sites.uedge> [binary (mem ht), s.particle_close (arc.q t) hu,
        s.particle_close (arc.q t) hb]
    trop [G_diff (by rw [shape.2]; exact y_large (mem ht) i) close, shape.2, distance ht,
      width_dist_i ht, κ_sq]
  · rw [sub_zero]
    obtain ⟨k, hk⟩ := s.cover v
    have ne : a ≠ k := fun h => (Finset.mem_compl.mp hv) (h ▸ hk)
    have other : ¬ Ends i a k := by
      intro he
      apply hb
      rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases he with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> cases e <;> exact hk
    have sep := (clear (mem ht)).lower hu hk ne
    rw [← neg_sub ((arc.q t).at v), un_neg] at sep
    utrop <side> [sep, (clear (mem ht)).edge_pos ne, cheap ht ne other,
      un_G ((arc.q t).at v - (arc.q t).at u), noise_Δ]

lemma src_acc (ht : t ∈ J) : width t * un (acc i.src t + coef s i.dst • G (y i t)) ≼ Δ := by
  rw [coef, neg_smul, ← sub_eq_add_neg]
  exact on_acc ht (.inl ⟨rfl, rfl⟩)

lemma dst_acc (ht : t ∈ J) : width t * un (acc i.dst t - coef s i.src • G (y i t)) ≼ Δ := by
  have h := on_acc ht (.inr ⟨rfl, rfl⟩)
  rw [flip, G_neg, smul_neg, ← neg_smul] at h
  exact h

lemma cost_acc (ht : t ∈ J) (k) : width t * un (ddy k t) ≼ κ := by
  have at_site (a) : width t * un (acc a t) ≼ κ := by
    by_cases h : a = i.src
    · rw [h]
      trop [src_acc ht, field_cost ht, Δ_le, coef_bound i.dst]
    by_cases e : a = i.dst
    · rw [e]
      trop [dst_acc ht, field_cost ht, Δ_le, coef_bound i.src]
    exact (off_acc ht h e).trans Δ_le.le
  rw [ddy_eq]
  trop [at_site k.src, at_site k.dst]

lemma acc_j : ∃ b, ∀ t ∈ J, width t * un (ddy j t - coef s b • G (y i t)) ≼ Δ := by
  rcases adj with ⟨he, hn⟩ | ⟨hn, he⟩
  · refine ⟨i.dst, fun t ht => ?_⟩
    rw [ddy_eq, ← he]
    vtrop [src_acc ht, off_acc (a := j.dst) ht nofun hn.symm]
  · refine ⟨i.src, fun t ht => ?_⟩
    rw [ddy_eq, ← he]
    vtrop [dst_acc ht, off_acc ht hn.symm nofun]

/-! ## The ends of the pass -/

/-- Error scale for geometry. -/
def η := (R i).w + κ

/-- Predicted longitudinal component. -/
def z (k) (t : K) := (R k).r + t * (R k).l

def ν (t : K) := dir (y i t)

lemma inbound : (R i).l < 0 ∧ (R i).l ≍* 1 := hit.inbound fast

open scoped Gauge in
lemma z_first : 0 < z i τ ∧ (R i).r ≼ z i τ := by
  have small : τ * un (R i).v ≺₀ (R i).r :=
    (start.early i).trans_le (start.length i).2
  utrop <z, Ray.l> [small, radius_pos i, n_unit i]

lemma z_last : z i U < 0 ∧ (R i).r ≼ z i U := by
  have small : z i t₀ ≺ t₀ := hit.through
  have eq : z i U = z i t₀ + (U - t₀) * (R i).l := by unfold z; uvector
  trop [small, eq, inbound, U_gap, sub_nonneg.mpr before, t₀_radius]

omit [Scenario] in
lemma noise_lever (k) : 1 ≼ (R k).r * noise := by
  utrop <e> [base.1, radius k, start.pos]

omit [Scenario] [Stage] in
lemma dir_est {x n : E} (hx : 0 < un x) (hn : un n = 1) {a : K} (ha : 0 < a) :
    un (dir x - n) ≼ un (x - a • n) / a := by
  have h : |un x - a| ≤ un (x - a • n) := by
    have eq : un (a • n) = a := by rw [un_smul, abs_of_pos ha, hn, mul_one]
    nth_rw 1 [← eq]
    transfer
    exact abs_norm_sub_norm_le ..
  vtrop [h, ha, un_dir hx, smul_dir x] via [a • (dir x - n), (un x - a) • dir x]

lemma η_cost : η * κ ≼ Δ := by
  utrop <η, κ> [κ_sq, base.1, noise_Δ]

lemma drift (ht : t ∈ J) (k) : un (dy k t - (R k).v) ≼ κ := by
  obtain ⟨u, hu, h⟩ := charge (dy k) first (mem ht) ht.1
  have early : u ∈ J := ⟨hu.1, hu.2.trans ht.2⟩
  exact (h _ (deriv_dy (mem early) k)).trans (cost_acc early k)

/-- Through the pass we track predicted longitudinal positions on both edges,
with absolute error on the scale of the first edge times η. -/
lemma longitudinal (ht : t ∈ J) {k} (hk : k = i ∨ k = j) :
    un (y k t - z k t • (R k).n) ≼ (R i).r * η := by
  have wk : (R k).w ≼ η := by
    rcases hk with rfl | rfl <;> utrop <η> [κ_pos, (R i).w_nonneg, wj_le]
  obtain ⟨u, hu, h⟩ := linear_error (mem ht) k.src k.dst
  change un (y k t - y k τ - (t - τ) • (R k).v) ≼ t * un (dy k u - (R k).v) at h
  have err := initial k
  rw [← (R k).smul_n] at err
  rw [z, add_smul, mul_smul]
  vtrop <η, Ray.p> [h, drift (t := u) ⟨hu.1, hu.2.trans ht.2⟩ k, err, early ht,
    (R k).un_p (radius_pos k), wk, (R i).w_nonneg, κ_pos, noise_lever i, noise_κ] via [t • (R k).p]

lemma direction : un ((ν U - ν τ) + (2 : K) • (R i).n) ≼ η := by
  have hx {t} (h : t ∈ I) : 0 < un (y i t) := positive.trans_le (y_lower h i)
  have neg : un (-(R i).n) = 1 := by rw [un_neg, n_unit]
  have end_dir := dir_est (hx U_mem) neg (neg_pos.mpr z_last.1)
  rw [neg_smul_neg] at end_dir
  rw [two_smul]
  vtrop <ν> [dir_est (hx first) (n_unit i) z_first.1, end_dir, z_first, z_last,
    longitudinal (left_mem_Icc.mpr U_mem.1) (.inl rfl),
    longitudinal (right_mem_Icc.mpr U_mem.1) (.inl rfl)]

/-! ## Freezing the impulse -/

lemma direction_deriv (ht : t ∈ J) :
    UDeriv ν ((R i).r • (ℓ i t ×ₚ G (y i t))) t := by
  have dy := deriv_y (mem ht) i
  have pos := positive.trans_le (y_lower (mem ht) i)
  refine (((dy.un (un_pos_iff.mp pos)).inv pos.ne').smul dy).congr ?_
  rw [ℓ, G_eq]
  uvector [triple (y i t) (Stage.dy i t) (y i t), inn_self (y i t), pos, radius_pos i]

lemma orthog (t) : inn (G (y i t)) (ℓ i t) = 0 := by
  rw [ℓ, G_eq]
  uvector [inn_cross (y i t) (dy i t)]

/-- Approximate primitive for the field. -/
def primitive (t : K) :=
  ((R i).r * (R i).w^2)⁻¹ • (ν t ×ₚ (R i).J)

def slope (t : K) :=
  ((R i).w^2)⁻¹ • ((ℓ i t ×ₚ G (y i t)) ×ₚ (R i).J)

lemma primitive_deriv (ht : t ∈ J) : UDeriv primitive (slope t) t := by
  refine (((direction_deriv ht).uwedge (UDeriv.const (R i).J)).const_smul _).congr ?_
  unfold slope
  rw [mul_inv]
  uvector [radius_pos i]

lemma slope_cost (ht : t ∈ J) :
    width t * un (slope t - G (y i t)) ≼ Δ := by
  -- Expand triple product and exploit orthogonality.
  have eq : slope t - G (y i t) =
      ((R i).w^2)⁻¹ •
        (inn (ℓ i t - (R i).J) (R i).J • G (y i t)
          + inn (G (y i t)) (ℓ i t - (R i).J) • ℓ i t) := by
    rw [slope, triple]
    have n : inn (R i).J (R i).J = (R i).w^2 := inn_self _
    uvector [n, orthog t, wpos]
  have error : κ * noise / (R i).w ≼ Δ := by
    utrop <κ, Δ, e> [start.pos]
  rw [eq]
  trop [freeze ht, (R i).un_J, wide i, field_cost ht, error]

lemma primitive_kick :
    un (primitive U - primitive τ - (R i).kick) ≼ Δ := by
  -- Main term from change in direction ≈ -2 n.
  have eq : primitive U - primitive τ - (R i).kick =
      ((R i).r * (R i).w^2)⁻¹ •
        (((ν U - ν τ) + (2 : K) • (R i).n) ×ₚ (R i).J) := by
    rw [primitive, primitive, Ray.kick, div_eq_mul_inv]
    uvector [(R i).cross_J (radius_pos i)]
  rw [eq]
  utrop <κ, e> [direction, (R i).un_J, radius i, start.pos, η_cost]

/-! ## Freezing the lever arm and making the prediction -/

/-- Normalized position on j. -/
def p (t) := (R j).r⁻¹ • y j t

def lever := (R i).lever (R j)

def ratio := (R i).ratio (R j)

def arm := lever • (R j).n

lemma p_bound (ht : t ∈ J) : un (p t) ≼ 1 := by
  utrop <p> [y_upper (mem ht) j, early ht, radius_le]

lemma ratio_bound : ratio ≼ 1 := by
  utrop <ratio, Ray.ratio, Ray.l> [inbound, n_unit j, v_bound j]

lemma arm_bound : un arm ≼ 1 := by
  utrop <arm, lever, Ray.lever, ratio> [ratio_bound, n_unit j, radius_le]

lemma lever_eq (t) : (R j).r * lever = z j t - ratio * z i t := by
  unfold lever Ray.lever ratio Ray.ratio z
  uvector [inbound.1, radius_pos j]

/-- Time enters both longitudinal components in the same ratio.
Eliminating it gives exactly the lever prediction when `z i t` vanishes.
The cost due to nonzero `z i t` is like a first moment error in the impulse. -/
lemma arm_cost (ht : t ∈ J) :
    un (p t - arm) * (width t * un (G (y i t))) ≼ Δ := by
  have eq : (R j).r • (p t - arm) =
      y j t - z j t • (R j).n + (ratio * z i t) • (R j).n := by
    unfold p arm
    uvector [lever_eq t, radius_pos j]
  have moment : un (y i t) * (width t * un (G (y i t))) ≼ 1 := by
    trop [width_dist_i ht, un_G (y i t)]
  trop [congrArg un eq, moment, field_cost ht, longitudinal ht (.inl rfl), longitudinal ht (.inr rfl),
    ratio_bound, n_unit i, n_unit j, radius_le, η_cost, noise_lever j, noise_Δ]

lemma deriv_ℓ (ht : t ∈ J) : UDeriv (ℓ j) (p t ×ₚ ddy j t) t := by
  have mt := mem ht
  refine (((deriv_y mt j).uwedge (deriv_dy mt j)).const_smul _).congr ?_
  unfold p
  uvector [@wedge_swap 3]

lemma predict {c : K} (hc : c ≼ 1)
    (model : ∀ t ∈ J, width t * un (ddy j t - c • G (y i t)) ≼ Δ) :
    un (ℓ j U - ℓ j τ - c • (arm ×ₚ (R i).kick)) ≼ Δ := by
  obtain ⟨t, ht, mv⟩ := charge (fun t => ℓ j t - c • (arm ×ₚ primitive t)) first U_mem U_mem.1
  have deriv : UDeriv (fun t => arm ×ₚ primitive t) (arm ×ₚ slope t) t :=
    ((UDeriv.const _).uwedge (primitive_deriv ht)).congr (by uvector)
  have eq : p t ×ₚ ddy j t - c • (arm ×ₚ slope t) =
      p t ×ₚ (ddy j t - c • G (y i t))
      + c • ((p t - arm) ×ₚ G (y i t) - arm ×ₚ (slope t - G (y i t))) := by
    uvector
  specialize mv _ ((deriv_ℓ ht).sub (deriv.const_smul c))
  rw [eq] at mv
  have step : ℓ j U - ℓ j τ - c • (arm ×ₚ (R i).kick) =
      (ℓ j U - c • (arm ×ₚ primitive U) - (ℓ j τ - c • (arm ×ₚ primitive τ))) +
      c • (arm ×ₚ (primitive U - primitive τ - (R i).kick)) := by uvector
  rw [step]
  trop [mv, model t ht, p_bound ht, hc, arm_cost ht, arm_bound, slope_cost ht, primitive_kick]

lemma impossible : False := by
  obtain ⟨b, model⟩ := acc_j
  have pred := predict (coef_bound b) model
  apply (gap b).not_ge
  have eq : (R i).Z (R j) (coef s b) =
      un ((R j).J + coef s b • (arm ×ₚ (R i).kick)) := by
    unfold Ray.Z Ray.J arm lever
    congr 1
    uvector
  -- Both endpoint angular momenta are known: the second almost
  -- zero from the putative stop, the first from launch data.
  rw [eq]
  vtrop [pred, quiet_end, ℓ_initial j, base.1, noise_Δ]

end Scenario

lemma finish : s.Margin d (arc.q T) (· < ·) := by
  rcases alternative with h | ⟨⟨bad⟩⟩
  · exact h
  · exact Scenario.impossible.elim

end Stage

/-! ## Free flight with width tests -/

open Scale
variable {ι : Type} [Fintype ι] {m : Mass ι} {s : Sites m Bool} {a b τ : K}

lemma safe (arc : UArc m 3) (energy : arc.energy ≺ 1)
    (ha : τ ∈ arc.I) (hb : b ∈ arc.I)
    (start : Launch g L s (arc.q τ) (arc.v τ) τ (b - τ))
    (tests : Tests (ray s (arc.q τ) (arc.v τ)) τ⁻¹ (coef s)) :
    Safe g s (arc.q τ) (arc.v τ) (arc.q b) := by
  have width (i) : (ray s (arc.q τ) (arc.v τ) i).w ≼ 1 := by
    refine Gauge.LE.trans (Ray.w_le _ ?_) (start.velocity i)
    trop [start.radius i, start.pos, (ray s (arc.q τ) (arc.v τ) i).r_nonneg]
  obtain ⟨d, certified⟩ := tests.certificate width
  have small : d ≺ τ := by trop [certified.wide default, width default, start.pos]
  have initial : s.Margin d (arc.q τ) (· ≤ ·) :=
    ⟨by trop [start.binary, certified.pos, certified.large],
     fun i j hn => by trop [start.side i j hn, small]⟩
  have sub : Icc τ b ⊆ arc.I := Icc_subset_Icc ha.1 hb.2
  obtain ⟨T, hT, within, close⟩ := (s.fence arc sub d).stop (sub_nonneg.mp start.nonneg) initial
  let : Stage := {
    ι, m, s, arc, energy, τ, T, d, start, small, certified, within
    H := b - τ
    order := hT.1
    duration := sub_le_sub_right hT.2 τ
    valid := (Icc_subset_Icc le_rfl hT.2).trans sub }
  rw [← close Stage.finish]
  exact Stage.safe

/-- Dynamics from a tested launch. -/
public theorem dynamics (arc : UArc m 3) (energy : arc.energy ≺ 1)
    (ha : a ∈ arc.I) (hb : b ∈ arc.I)
    (start : Launch g L s (arc.q a) (arc.v a) τ (b - a))
    (tests : Tests (ray s (arc.q a) (arc.v a)) τ⁻¹ (coef s)) :
    Safe g s (arc.q a) (arc.v a) (arc.q b) := by
  -- Shift to start the clock at τ.
  let c := a - τ
  let t := τ + (b - a)
  have begin_eq : c + τ = a := sub_add_cancel _ _
  have end_eq : c + t = b := by unfold c t; uvector
  have dur : t - τ = b - a := add_sub_cancel_left _ _
  have shifted := safe (τ := τ) (b := t) (s := s) (arc.shift c) energy
  simp only [UArc.mem_shift, UArc.shift_q, UArc.shift_v, begin_eq, end_eq, dur] at shifted
  exact shifted ha hb start tests

end
end OAI.MathematicalPhysics.NewtonianGravity.One.SD
