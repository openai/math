module
public import OAI.NumberTheory.BSD.RADCOM.C02.Moment.Desk

public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Moment.Desk

open Filter
open scoped Topology

variable {X Y : Plate} {D : Desk X Y}
variable {x x' a : X} {y y' : Y} {J J' K K' : ℝ}

lemma exp_q_div (h : 0 < D.R x y J) (hJ : 0 < J) :
    Real.exp (D.q x y J / J) = D.R x y J := by
  rw [q, mul_div_cancel_left₀ _ hJ.ne', Real.exp_log h]

lemma q_le_T (h : 0 < D.R x y J) (hJ : 0 < J) :
    D.q x y J ≤ D.T x y J :=
  mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h) hJ.le

lemma Align.R_eq (p : D.Align x y) (hJ : 0 < J) : D.R x y J = 1 := by
  rw [R, p.eq_one hJ, ENNReal.toReal_one]

lemma Align.T_eq (p : D.Align x y) (hJ : 0 < J) : D.T x y J = 0 := by
  rw [T, p.R_eq hJ, sub_self, mul_zero]

private lemma exp_tangent (u v : ℝ) : Real.exp v * (u - v + 1) ≤ Real.exp u :=
  (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq <| by
    rw [← Real.exp_add, add_sub_cancel]

private lemma exp_tangent_scaled {u v : ℝ} (hJ : 0 ≤ J) (h : J ≤ J') (huv : J' * v ≤ J * u) :
    J' * (Real.exp v - 1) ≤ J * (Real.exp u - 1) := by
  have h₂ := exp_tangent 0 v
  rw [Real.exp_zero] at h₂
  linear_combination
    mul_le_mul_of_nonneg_left (exp_tangent u v) hJ +
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h) +
    mul_le_mul_of_nonneg_left huv (Real.exp_pos v).le

lemma Good.control (hx : D.Good x) : ∀ᶠ k in atTop, D.Control k x := by
  obtain ⟨a,b,l,p⟩ := hx.lower
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (D.R x Y.o (1/2)),
      eventually_ge_atTop (D.R X.o b (1/2))] with k h₁ h₂ h₃
  exact ⟨h₁, hx.fair, h₂, a, b, l, p, h₃⟩

lemma Good.up (hx : D.Good x) (hx' : D.Fair x') (h : x ≤ x') : D.Good x' := by
  obtain ⟨a,b,l,p⟩ := hx.lower
  exact ⟨hx', a, b, l.trans h, p⟩

lemma Align.control (p : D.Align x y) (hK : 1 ≤ K)
    (hx : D.R x Y.o (1/2) ≤ K) (hy : D.R X.o y (1/2) ≤ K) : D.Control K x :=
  ⟨hK, p.left, hx, x, y, le_rfl, p, hy⟩

lemma Control.pos (hx : D.Control K x) : 0 < K := lt_of_lt_of_le zero_lt_one hx.one

lemma Control.mono (hx : D.Control K x) (h : K ≤ K') : D.Control K' x := by
  obtain ⟨a,b,l,p,bound⟩ := hx.lower
  exact ⟨hx.one.trans h, hx.fair, hx.le.trans h, a, b, l, p, bound.trans h⟩

variable [D.Laws]

lemma Fair.anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J') {t : ℝ}
    (ht : D.R x y J ≤ Real.exp (t / J)) : D.R x y J' ≤ Real.exp (t / J') :=
  ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le <|
    Laws.anti hJ h <| (ENNReal.le_ofReal_iff_toReal_le (hx.finite hy hJ)
      (Real.exp_pos _).le).mpr ht

lemma Fair.pos (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J')
    (hp : 0 < D.R x y J') : 0 < D.R x y J := by
  by_contra! hn
  have hu := hx.anti hy hJ h (t := D.q x y J' - 1) (hn.trans (Real.exp_pos _).le)
  rw [← exp_q_div hp (hJ.trans_le h), Real.exp_le_exp,
    div_le_div_iff_of_pos_right (hJ.trans_le h)] at hu
  exact (sub_lt_self _ zero_lt_one).not_ge hu

lemma Fair.q_anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J')
    (hp : 0 < D.R x y J') : D.q x y J' ≤ D.q x y J := by
  have hu := hx.anti hy hJ h (exp_q_div (hx.pos hy hJ h hp) hJ).ge
  rw [← exp_q_div hp (hJ.trans_le h), Real.exp_le_exp,
    div_le_div_iff_of_pos_right (hJ.trans_le h)] at hu
  exact hu

lemma Fair.T_anti (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) (h : J ≤ J') :
    D.T x y J' ≤ D.T x y J := by
  unfold T
  rcases (R_nonneg D x y J').eq_or_lt with he|hp
  · rw [← he]
    exact (mul_le_mul_of_nonpos_right h (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub (D.R_nonneg ..) le_rfl) hJ.le)
  rw [← Real.exp_log hp, ← Real.exp_log (hx.pos hy hJ h hp)]
  exact exp_tangent_scaled hJ.le h (hx.q_anti hy hJ h hp)

lemma Fair.sup (hx : D.Fair x) (hx' : D.Fair x') : D.Fair (x ⊔ x') :=
  fun _ hJ => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hx hJ, hx' hJ⟩)
    (Laws.sub_left hJ ..)

lemma Good.sup_fair (hx : D.Good x) (hx' : D.Fair x') : D.Good (x ⊔ x') :=
  hx.up (hx.fair.sup hx') le_sup_left

lemma Good.sup (hx : D.Good x) (hx' : D.Good x') : D.Good (x ⊔ x') :=
  hx.sup_fair hx'.fair

lemma Fair.lift (hx : D.Fair x) (t : ℝ) : D.Fair (X.lift x t) := by
  intro J hJ
  rw [Laws.lift_left hJ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hx hJ)

lemma Align.lift (p : D.Align x y) (t : ℝ) : D.Align (X.lift x t) (Y.lift y (-t)) := by
  refine ⟨p.left.lift _, p.right.lift _, fun _ hJ => ?_⟩
  rw [Laws.lift_left hJ, Laws.lift_right hJ, p.eq_one hJ, mul_one,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

lemma Good.lift (hx : D.Good x) (t : ℝ) : D.Good (X.lift x t) := by
  obtain ⟨a,b,h,p⟩ := hx.lower
  exact ⟨hx.fair.lift _, _, _, X.mono_lift t h, p.lift t⟩

lemma R_lift_left (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x y t) :
    D.R (X.lift x t) y J = Real.exp (t / J) * D.R x y J := by
  rw [R, Laws.lift_left hJ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rfl

lemma R_lift_right (D : Desk X Y) [D.Laws] (hJ : 0 < J) (x y t) :
    D.R x (Y.lift y t) J = Real.exp (t / J) * D.R x y J :=
  D.rev.R_lift_left hJ y x t

lemma Fair.R_mono (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') : D.R x y J ≤ D.R x' y' J :=
  ENNReal.toReal_mono (hx'.finite hy' hJ) (Laws.mono hJ hx hy)

lemma Fair.T_mono (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') : D.T x y J ≤ D.T x' y' J :=
  mul_le_mul_of_nonneg_left (sub_le_sub (hx'.R_mono hy' hJ hx hy) le_rfl) hJ.le

lemma Fair.half (hx : D.Fair x) (hy : D.rev.Fair y) (hJ : 0 < J) :
    D.R x y J ≤ max (D.R x Y.o (J/2)) (D.R X.o y (J/2)) :=
  (le_max_iff.mp (Laws.half (D := D) hJ x y)).elim
    (fun h => le_max_of_le_left (ENNReal.toReal_mono (hx (half_pos hJ)) h))
    (fun h => le_max_of_le_right (ENNReal.toReal_mono (hy (half_pos hJ)) h))

lemma Fair.sub_left (hx : D.Fair x) (hx' : D.Fair x') (hy : D.rev.Fair y) (hJ : 0 < J) :
    D.R (x ⊔ x') y J ≤ D.R x y J + D.R x' y J := by
  unfold R
  rw [← ENNReal.toReal_add (hx.finite hy hJ) (hx'.finite hy hJ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hx.finite hy hJ, hx'.finite hy hJ⟩)
    (Laws.sub_left hJ ..)

lemma Fair.sub_right (hx : D.Fair x) (hy : D.rev.Fair y) (hy' : D.rev.Fair y') (hJ : 0 < J) :
    D.R x (y ⊔ y') J ≤ D.R x y J + D.R x y' J :=
  hy.sub_left hy' hx hJ

private lemma toReal_add_le {a b c d : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) (h : a + b ≤ c + d) :
    a.toReal + b.toReal ≤ c.toReal + d.toReal := by
  rw [← ENNReal.toReal_add ha hb, ← ENNReal.toReal_add hc hd]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hc,hd⟩) h

lemma Fair.dim (hx' : D.Fair x') (ha : D.Fair a) (hy : D.rev.Fair y) (hJ : 0 < J)
    (hx : x ≤ x') :
    D.R (x' ⊔ a) y J - D.R x' y J ≤ D.R (x ⊔ a) y J - D.R x y J :=
  sub_le_sub_iff.mpr <| toReal_add_le
    ((hx'.sup ha).finite hy hJ) ((hx'.down hx).finite hy hJ)
    (((hx'.down hx).sup ha).finite hy hJ) (hx'.finite hy hJ)
    (Laws.dim_left hJ hx ..)

lemma Fair.super (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') :
    D.R x y' J + D.R x' y J ≤ D.R x y J + D.R x' y' J :=
  toReal_add_le ((hx'.down hx).finite hy' hJ) (hx'.finite (hy'.down hy) hJ)
    ((hx'.down hx).finite (hy'.down hy) hJ) (hx'.finite hy' hJ)
    (Laws.super hJ hx hy)

lemma Fair.cross (hx' : D.Fair x') (hy' : D.rev.Fair y') (hJ : 0 < J)
    (hx : x ≤ x') (hy : y ≤ y') :
    D.R x' y J - D.R x y J ≤ D.R x' y' J - D.R x y' J := by
  linear_combination hx'.super hy' hJ hx hy

lemma control_o (D : Desk X Y) [D.Laws] (hK : 1 ≤ K) : D.Control K X.o :=
  D.align_o.control hK
    ((D.align_o.R_eq (by norm_num)).trans_le hK)
    ((D.align_o.R_eq (by norm_num)).trans_le hK)

lemma Control.sup (hx : D.Control K x) (hx' : D.Control K' x') :
    D.Control (K + K') (x ⊔ x') := by
  obtain ⟨a,b,l,p,h⟩ := hx.lower
  have hK := le_add_of_nonneg_right (a := K) hx'.pos.le
  exact ⟨hx.one.trans hK, hx.fair.sup hx'.fair,
    (hx.fair.sub_left hx'.fair D.rev.fair_o (by norm_num)).trans (add_le_add hx.le hx'.le),
    a, b, le_sup_of_le_left l, p, h.trans hK⟩

lemma Control.le_one (hx : D.Control K x) (hy : D.rev.Control K y) :
    D.R x y 1 ≤ K :=
  (hx.fair.half hy.fair zero_lt_one).trans (max_le hx.le hy.le)

lemma Control.pair (hx : D.Control K x) :
    ∃ x₀ y, x₀ ≤ x ∧ D.Align x₀ y ∧ D.Control K x₀ ∧ D.rev.Control K y := by
  obtain ⟨x₀,y,l,p,h⟩ := hx.lower
  have h₀ := (hx.fair.R_mono D.rev.fair_o (by norm_num : (0:ℝ) < 1/2) l le_rfl).trans hx.le
  exact ⟨x₀,y,l,p,p.control hx.one h₀ h,p.rev.control hx.one h h₀⟩

end OAI.NumberTheory.BSD.RADCOM.Moment.Desk

namespace OAI.NumberTheory.BSD.RADCOM.Moment

/-- The path adjoining a shifted token. -/
@[expose] def Plate.path (X : Plate) (x a : X) (t : ℝ) : X :=
  x ⊔ X.lift a (-t)

lemma Plate.le_path (X : Plate) (x a : X) (t : ℝ) : x ≤ X.path x a t := le_sup_left

lemma Plate.path_zero (X : Plate) (x a : X) : X.path x a 0 = x ⊔ a := by
  rw [path, neg_zero, X.lift_zero]

lemma Plate.path_anti (X : Plate) (x a : X) : Antitone (X.path x a) :=
  fun _ _ h => sup_le_sup le_rfl (X.lift_mono _ (neg_le_neg h))

lemma Plate.path_shift (X : Plate) (x a : X) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    X.path x a t ≤ X.lift (X.path x a (t+h)) h := by
  rw [path, path, X.lift_sup, X.lift_lift, neg_add_rev, add_comm (-h),
    add_assoc, neg_add_cancel, add_zero]
  exact sup_le_sup ((X.lift_zero x).symm.trans_le (X.lift_mono x hh)) le_rfl

namespace Desk

variable {X Y : Plate} {D : Desk X Y} [D.Laws] {x x' a : X} {y : Y} {K t J : ℝ}

lemma Fair.path (hx : D.Fair x) (ha : D.Fair a) (t : ℝ) : D.Fair (X.path x a t) :=
  hx.sup (ha.lift _)

lemma Good.path (hx : D.Good x) (ha : D.Good a) (t : ℝ) : D.Good (X.path x a t) :=
  hx.sup (ha.lift _)

lemma Fair.sub_path (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (hJ : 0 < J) (t : ℝ) :
    D.R (X.path x a t) y J ≤ D.R x y J + Real.exp (-t / J) * D.R a y J := by
  rw [← R_lift_left _ hJ]
  exact hx.sub_left (ha.lift _) hy hJ

lemma Fair.path_one (hx : D.Fair x) (ha : D.Fair a) (hy : D.rev.Fair y)
    (t : ℝ) (hk : D.R a y 1 ≤ K) :
    D.R (X.path x a t) y 1 ≤ D.R x y 1 + K * Real.exp (-t) := by
  refine (hx.sub_path ha hy zero_lt_one t).trans ?_
  rw [div_one, mul_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le)

private lemma control_dbl_path (hx : D.Control K x) (ha : D.Control K a)
    {z : Y} (hz : D.rev.Control K z) (hy : D.rev.Control K y)
    (p : D.Align x z) (ht : 0 ≤ t) :
    D.T (X.path x a t) (Y.path z y t) 1 ≤ 3*K * Real.exp (-t) := by
  let b := Y.path z y t
  have hxz : D.R x z 1 = 1 := p.R_eq zero_lt_one
  have hb (a : X) (ha : D.Control K a) :
      D.R a b 1 ≤ D.R a z 1 + K * Real.exp (-t) :=
    hz.fair.path_one hy.fair ha.fair t (ha.le_one hy)
  have hb' : D.R a b 1 ≤ K+K :=
    (hb a ha).trans (add_le_add (ha.le_one hz) (mul_le_of_le_one_right hx.pos.le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))))
  have h := hx.fair.path_one ha.fair (hz.fair.path hy.fair t) t hb'
  change D.T _ b 1 ≤ _
  change D.R _ b 1 ≤ _ at h
  rw [T, one_mul]
  linear_combination h + hb x hx + hxz

/-- A uniform tail estimate at first order. -/
lemma Control.path_bound (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (ht : 0 ≤ t) (hJ : 2 ≤ J) :
    D.T (X.path x a t) y J - D.T x y J ≤ 3*K * Real.exp (-t/2) := by
  obtain ⟨c,z,l,p,hc,hz⟩ := hx.pair
  have hJ₁ : 1 ≤ J := one_le_two.trans hJ
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ₁
  apply le_of_mul_le_mul_left _ (Real.exp_pos (-t/J))
  calc
    _ = J * (D.R (X.path x a t) (Y.lift y (-t)) J - D.R x (Y.lift y (-t)) J) := by
      rw [R_lift_right _ hJ₀, R_lift_right _ hJ₀, T, T]
      ring
    _ ≤ J * (D.R (X.path c a t) (Y.path z y t) J - D.R c (Y.path z y t) J) := by
      apply mul_le_mul_of_nonneg_left _ hJ₀.le
      exact (hx.fair.dim (ha.fair.lift (-t)) (hy.fair.lift _) hJ₀ l).trans
        ((hc.fair.path ha.fair t).cross (hz.fair.path hy.fair t) hJ₀
          (X.le_path ..) le_sup_right)
    _ ≤ D.T (X.path c a t) (Y.path z y t) J :=
      mul_le_mul_of_nonneg_left (sub_le_sub le_rfl ((p.R_eq hJ₀).ge.trans
        (hc.fair.R_mono (hz.fair.path hy.fair t) hJ₀ le_rfl (Y.le_path ..)))) hJ₀.le
    _ ≤ 3*K * Real.exp (-t) :=
      ((hc.fair.path ha.fair t).T_anti (hz.fair.path hy.fair t) zero_lt_one hJ₁).trans
        (control_dbl_path hc ha hz hy p ht)
    _ ≤ Real.exp (-t/J) * (3*K * Real.exp (-t/2)) := by
      rw [mul_left_comm, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hx.pos.le)
      rw [Real.exp_le_exp, ← sub_le_iff_le_add, le_div_iff₀ hJ₀]
      linear_combination mul_nonneg ht (sub_nonneg.mpr hJ) / 2

lemma Control.T_sub (hx : D.Control K x) (ha : D.Control K a)
    (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    D.T a y J - D.T x y J ≤ 3*K := by
  have h := hx.path_bound ha hy le_rfl hJ
  rw [X.path_zero, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  exact (sub_le_sub ((hx.fair.sup ha.fair).T_mono hy.fair
    (zero_lt_two.trans_le hJ) le_sup_right le_rfl) le_rfl).trans h

lemma Control.abs_T_le (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 2 ≤ J) :
    |D.T x y J| ≤ 6*K := by
  have h₁ := D.control_o hx.one
  have h₂ := D.rev.control_o hx.one
  have hlo := hy.T_sub h₂ h₁ hJ
  have hhi := h₂.T_sub hy h₁ hJ
  rw [rev_T, rev_T] at hlo hhi
  have hz := D.align_o.T_eq (zero_lt_two.trans_le hJ)
  apply abs_le.mpr
  constructor
  · linear_combination hx.T_sub h₁ hy hJ + hlo - hz
  · linear_combination h₁.T_sub hx hy hJ + hhi + hz

lemma Control.lo (hx : D.Control K x) (hy : D.rev.Control K y) (hJ : 0 < J) :
    -(6*K) ≤ D.T x y J :=
  (abs_le.mp (hx.abs_T_le hy (le_max_left 2 J))).1.trans
    (hx.fair.T_anti hy.fair hJ (le_max_right ..))

open Filter
open scoped Topology

lemma Good.exists_lim (hx : D.Good x) (hy : D.rev.Good y) :
    ∃ l, Tendsto (D.T x y) atTop (𝓝 l) := by
  obtain ⟨K,hxK,hyK⟩ := (hx.control.and hy.control).exists
  let f : Set.Ioi (0:ℝ) → ℝ := fun J => D.T x y J
  have hb : BddBelow (Set.range f) := ⟨_, by rintro _ ⟨J,rfl⟩; exact hxK.lo hyK J.2⟩
  refine ⟨iInf f, tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩⟩
  · exact (eventually_gt_atTop 0).mono fun J hJ => h.trans_le (ciInf_le hb ⟨J,hJ⟩)
  · obtain ⟨J,hJ⟩ := exists_lt_of_ciInf_lt h
    exact (eventually_ge_atTop J.val).mono fun _ hj =>
      (hx.fair.T_anti hy.fair J.2 hj).trans_lt hJ

lemma Good.T_v (hx : D.Good x) : Tendsto (D.T x Y.o) atTop (𝓝 (D.v x)) := by
  obtain ⟨l,h⟩ := hx.exists_lim D.rev.good_o
  rw [v,h.limUnder_eq]
  exact h

lemma Good.R_lim (hx : D.Good x) (hy : D.rev.Good y) :
    Tendsto (D.R x y) atTop (𝓝 1) := by
  obtain ⟨_,h⟩ := hx.exists_lim hy
  rw [← zero_add (1:ℝ)]
  exact ((h.div_atTop tendsto_id).add_const 1).congr'
    ((eventually_gt_atTop 0).mono fun J hJ => by
      rw [T, id_eq, mul_div_cancel_left₀ _ hJ.ne', sub_add_cancel])

lemma Good.R_pos (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    0 < D.R x y J := by
  obtain ⟨_,h₁,h₂⟩ := ((eventually_ge_atTop J).and
    ((hx.R_lim hy).eventually (lt_mem_nhds zero_lt_one))).exists
  exact hx.fair.pos hy.fair hJ h₁ h₂

lemma Good.q_anti (hx : D.Good x) (hy : D.rev.Good y) {J'} (hJ : 0 < J) (h : J ≤ J') :
    D.q x y J' ≤ D.q x y J :=
  hx.fair.q_anti hy.fair hJ h (hx.R_pos hy (hJ.trans_le h))

lemma Good.q_le_T (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    D.q x y J ≤ D.T x y J :=
  Desk.q_le_T (hx.R_pos hy hJ) hJ

lemma Good.exp_q (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) :
    Real.exp (D.q x y J / J) = D.R x y J :=
  Desk.exp_q_div (hx.R_pos hy hJ) hJ

lemma Good.q_of_lim (hx : D.Good x) (hy : D.rev.Good y)
    {l} (h : Tendsto (D.T x y) atTop (𝓝 l)) :
    Tendsto (D.q x y) atTop (𝓝 l) := by
  have h₁ := h.div (hx.R_lim hy) one_ne_zero
  rw [div_one] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h ?_
    ((eventually_gt_atTop 0).mono fun _ => hx.q_le_T hy)
  filter_upwards [eventually_gt_atTop 0] with J hJ
  have hp := hx.R_pos hy hJ
  change D.T x y J / _ ≤ _
  rw [T, mul_div_assoc, sub_div, div_self hp.ne', one_div]
  exact mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hp) hJ.le

lemma Good.q_v (hx : D.Good x) : Tendsto (D.q x Y.o) atTop (𝓝 (D.v x)) :=
  hx.q_of_lim D.rev.good_o hx.T_v

lemma v_o (D : Desk X Y) [D.Laws] : D.v X.o = 0 :=
  tendsto_nhds_unique D.good_o.T_v
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun _ h => (D.align_o.T_eq h).symm))

lemma Good.v_mono (hx : D.Good x) (hx' : D.Good x') (h : x ≤ x') :
    D.v x ≤ D.v x' :=
  le_of_tendsto_of_tendsto hx.T_v hx'.T_v
    ((eventually_gt_atTop 0).mono fun _ hJ => hx'.fair.T_mono D.rev.fair_o hJ h le_rfl)

lemma Good.q_lift (hx : D.Good x) (hy : D.rev.Good y) (hJ : 0 < J) (t : ℝ) :
    D.q (X.lift x t) y J = D.q x y J + t := by
  rw [q, R_lift_left _ hJ, Real.log_mul (Real.exp_pos _).ne' (hx.R_pos hy hJ).ne', Real.log_exp,
    mul_add, mul_div_cancel₀ _ hJ.ne', q, add_comm]

lemma Good.v_lift (hx : D.Good x) (t : ℝ) : D.v (X.lift x t) = D.v x + t :=
  tendsto_nhds_unique (hx.lift t).q_v
    ((hx.q_v.add_const t).congr'
      ((eventually_gt_atTop 0).mono fun _ h => (hx.q_lift D.rev.good_o h t).symm))

end Desk
end OAI.NumberTheory.BSD.RADCOM.Moment
