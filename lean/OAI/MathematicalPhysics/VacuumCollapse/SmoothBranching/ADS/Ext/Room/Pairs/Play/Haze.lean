module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play.Pocket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
Pocket geometry and its stability under price-sized moves.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open Ultra ZoomCalc Cal Polaris
open scoped Matrix

local infix:50 " ≤ₛ " => LEstd
variable [Zoom] {P : Pier} {r : Rates} {g : Layer} {V : Vega P}

structure Sky (V : Vega P) (r : Rates) (g : Layer) : Prop where
  cloud : Climate P r g
  sun : V.Good g r.w r.model

namespace Sky

variable (H : Sky V r g)

include H

lemma w_pos : 0 < r.w := H.cloud.pos

lemma wider : r.w ≤ P.T := by
  linarith only [H.cloud.wide, H.w_pos]

lemma T_pos : 0 < P.T := H.w_pos.trans_le H.wider

lemma gain_pos : 0 < r.gain := by
  linarith only [H.cloud.medium, H.T_pos]

lemma extra_pos : 0 < r.extra := by
  linarith only [H.cloud.large, H.gain_pos]

lemma s_pos : 0 < P.s := H.cloud.spin.1

lemma s_tiny : High 0 P.s := H.cloud.spin.2

private lemma smallp : ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 100 ∧ P.p = K.real p := by
  obtain ⟨p, pos, le, -, e, -⟩ := H.cloud.grain
  exact ⟨p, pos, le.trans (by norm_num), e⟩

private lemma smallep : ∃ p : ℝ, 0 < p ∧ p ≤ 1 / 100 ∧ P.ep = K.real p := by
  obtain ⟨p, pos, le, -, -, e⟩ := H.cloud.grain
  refine ⟨_, mul_pos (Real.sqrt_pos.mpr pos) pos, ?_, e⟩
  have hp := le.trans (show _ ≤ 1 / 100 by norm_num)
  apply (mul_le_of_le_one_left pos.le ?_).trans hp
  exact Real.sqrt_le_one.mpr (hp.trans (by norm_num))

omit H in
private lemma tiny_limits {x : K} :
    (∃ p : ℝ, 0 < p ∧ p ≤ 1 / 100 ∧ x = K.real p) →
    0 < x ∧ x ≤ 1 / 100 ∧ ExactPrice 0 x := by
  rintro ⟨_, pos, le, rfl⟩
  exact ⟨by simpa using K.real_strictMono pos,
    by simpa [map_ofNat] using K.real_strictMono.monotone le, .real pos.ne'⟩

lemma p_pos : 0 < P.p := (tiny_limits H.smallp).1

lemma p_le : P.p ≤ 1 / 100 := (tiny_limits H.smallp).2.1

lemma p_exact : ExactPrice 0 P.p := (tiny_limits H.smallp).2.2

lemma ep_pos : 0 < P.ep := (tiny_limits H.smallep).1

lemma ep_le : P.ep ≤ 1 / 100 := (tiny_limits H.smallep).2.1

lemma ep_exact : ExactPrice 0 P.ep := (tiny_limits H.smallep).2.2

lemma Q_one : 1 ≤ V.Q := by
  apply le_of_mul_le_mul_right ?_ H.ep_pos
  exact ((one_mul P.ep).le.trans H.ep_le).trans ((by norm_num : (1 / 100 : K) ≤ 2000).trans H.sun.Q_min)

lemma Q_pos : 0 < V.Q := one_pos.trans_le H.Q_one

lemma Q_exact : ExactPrice 0 V.Q := by zprice +sign [H.Q_one, H.sun.Q_price]

lemma solve_radius : 0.27 * P.p ≤ K.real Two.radius := by
  obtain ⟨p, pos, -, le, e, -⟩ := H.cloud.grain
  apply le_trans _ (K.real_strictMono.monotone (le.trans (by linarith only [Two.radius_pos])))
  rw [← e]
  exact mul_le_of_le_one_left H.p_pos.le (by norm_num)

end Sky

/-! ## The order guards -/

lemma tiny {x k : K} (hx : High 0 x) (hk : Low 0 k) (pos : 0 < k) : |x| < k :=
  (hx.abs_lt hk).trans_eq (abs_of_pos pos)

lemma tiny_one {x : K} (hx : High 0 x) : |x| < 1 := tiny hx (by zprice []) one_pos

lemma std_le {x y : K} (h : x ≤ y) : x ≤ₛ y := by
  rintro ⟨_, hp, hle⟩
  exact not_lt_of_ge (hle.trans (sub_nonpos.mpr h)) (by simpa using K.real_strictMono hp)

lemma std_relax {x y : K} (h : x ≤ₛ y) {c : ℝ} (pos : 0 < c) :
    x < K.real c + y :=
  sub_lt_iff_lt_add.mp (lt_of_not_ge fun h' => h ⟨_, pos, h'⟩)

lemma std_nudge {x y x' y' : K} (h : x ≤ₛ y)
    (a : High 0 (x' - x)) (b : High 0 (y' - y)) : x' ≤ₛ y' := by
  rintro ⟨c, hc, hle⟩
  have d := half_pos hc
  have u := std_relax h d
  have v := (abs_lt.mp (tiny (a.sub b) (ExactPrice.real d.ne').low (by simpa using K.real_strictMono d))).2
  rw [map_div₀, map_ofNat] at u v
  linarith only [u, v, hle]

lemma std_nudge_abs {x y k : K} (h : |x| ≤ₛ k) (a : High 0 (y - x)) : |y| ≤ₛ k :=
  std_nudge h (a.of_abs_le (abs_abs_sub_abs_le_abs_sub _ _)) (by rw [sub_self]; exact .zero)

/-! ## Pier boxes -/

variable {a t : ℝ} {x y : KV 4} {b : Bool}

lemma box_mono (e : a ≤ t) : P.box t x ⊆ P.box a x :=
  fun _ h => ⟨h.1.mono e, h.2.mono e⟩

lemma box_symm (e : y ∈ P.box t x) : x ∈ P.box t y :=
  ⟨e.1.sub_symm, e.2.sub_symm⟩

variable [AxK.Theory]

lemma high_sr (e : High t (y - x)) : High t (AxK.srad y - AxK.srad x) :=
  let ⟨_, h, hp⟩ := e
  (AxK.price_srad_sub hp).high h

lemma high_cyl (e : High t (y - x)) : High t (AxK.cylrad y - AxK.cylrad x) :=
  let ⟨_, h, hp⟩ := e
  (AxK.price_cylrad_sub hp).high h

lemma near_box (P : Pier) (t : ℝ) (x : KV 4) : NearZ x (P.box t x) := by
  obtain ⟨p, hp⟩ := exists_price P.s⁻¹
  refine ⟨max t (t - p), fun y hy => ⟨(hy : High _ _).mono (le_max_left ..), ?_⟩⟩
  rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right, div_eq_mul_inv]
  exact (((high_sr hy).mono (le_max_right ..)).mul_price hp).mono (sub_add_cancel ..).ge

namespace Sky
variable (H : Sky V r g)

include H

omit [AxK.Theory] in
lemma sr_realize (x : KV 4) : 3 + P.s * P.R x = AxK.srad x := by
  rw [Pier.R, mul_div_cancel₀ _ H.s_pos.ne', add_sub_cancel]

omit [AxK.Theory] in
lemma actual {R : K} (h : Price 0 R) : 5 / 2 < 3 + P.s * R ∧ 3 + P.s * R < 4 := by
  have e : High 0 (P.s * R) := by simpa only [add_zero] using H.s_tiny.mul_price h
  have q := tiny (k := 1 / 2) e (by zprice []) (by norm_num)
  constructor <;> linarith only [(abs_lt.mp q).1, (abs_lt.mp q).2]

omit [AxK.Theory] in
lemma round (hx : x ∈ band P) : 5 / 2 < AxK.srad x ∧ AxK.srad x < 4 := by
  have e := std_relax hx.1 (show (0 : ℝ) < 1 from one_pos)
  rw [map_one] at e
  have d : Price 0 (P.R x - rp) := by zprice +sign [e, H.ep_exact]
  rw [← H.sr_realize]
  apply H.actual
  unfold rp at d
  zprice [d]

omit [AxK.Theory] in
lemma sr_exact (hx : x ∈ band P) : ExactPrice 0 (AxK.srad x) := by
  zprice +sign [H.round hx]

lemma pole (hx : x ∈ band P) : 2 ≤ |x 3| := by
  obtain ⟨lo, hi⟩ := H.round hx
  have sr : 0 < AxK.srad x := lt_trans (by norm_num) lo
  have e := std_relax hx.2 (c := 1 / 100) (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at e
  have d : AxK.cylrad x ≤ 1 := calc
    _ ≤ (1 / 4) * AxK.srad x := (div_le_iff₀ sr).mp
      (le_trans e.le (by linarith only [H.p_le]))
    _ ≤ 1 := by linarith only [hi]
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  have v : (AxK.cylrad x) ^ 2 ≤ 1 := pow_le_one₀ (AxK.cylrad_nonneg _) d
  have w : (5 / 2) ^ 2 ≤ (AxK.srad x) ^ 2 := pow_le_pow_left₀ (by norm_num) lo.le 2
  linarith only [AxK.srad_sq' x, v, w]

lemma orient (hx : x ∈ cap P b) : 2 ≤ isom b x 3 := by
  rw [← abs_of_nonneg hx.2]
  cases b
  · exact H.pole hx.1
  · change 2 ≤ |-(x 3)|
    rw [abs_neg]
    exact H.pole hx.1

lemma unique {c} (hx : x ∈ cap P b) (hy : x ∈ cap P c) : b = c := by
  suffices q : x ∈ cap P false → x ∈ cap P true → False by
    cases b <;> cases c
    · rfl
    · exact (q hx hy).elim
    · exact (q hy hx).elim
    · rfl
  intro h h'
  have a : 2 ≤ x 3 := H.orient h
  have d : 2 ≤ -(x 3) := H.orient h'
  linarith only [a, d]

lemma cyl_price (hx : x ∈ band P) : Price 0 (AxK.cylrad x) :=
  (H.sr_exact hx).price.of_le (AxK.cylrad_nonneg _) (AxK.cylrad_le _)

lemma u_high (hx : x ∈ band P) (hy : High 0 (y - x)) : High 0 (u y - u x) := by
  unfold u
  have sr : AxK.srad y ≠ 0 := by zprice [H.sr_exact hx, high_sr hy]
  have eq : AxK.cylrad y / AxK.srad y - AxK.cylrad x / AxK.srad x =
      ((AxK.cylrad y - AxK.cylrad x) -
        (AxK.srad y - AxK.srad x) * AxK.cylrad x / AxK.srad x) / AxK.srad y := by
    field_simp [(H.sr_exact hx).low.ne_zero]
    ring
  rw [eq]
  zprice [H.sr_exact hx, H.cyl_price hx, high_sr hy, high_cyl hy]

lemma near_band (hx : x ∈ band P) (hy : y ∈ P.box 0 x) : y ∈ band P :=
  ⟨std_nudge_abs hx.1 (by rw [sub_sub_sub_cancel_right]; exact hy.2),
   std_nudge hx.2 (H.u_high hx hy.1) (by rw [sub_self]; exact .zero)⟩

lemma near_tip (hx : x ∈ tip P) (hy : y ∈ P.box 0 x) : y ∈ tip P :=
  ⟨H.near_band hx.1 hy, std_nudge hx.2 (by rw [sub_self]; exact .zero) (H.u_high hx.1 hy.1)⟩

lemma near_cap (hx : x ∈ cap P b) (hy : y ∈ P.box 0 x) : y ∈ cap P b := by
  refine ⟨H.near_band hx.1 hy, ?_⟩
  have e : High 0 (isom b y 3 - isom b x 3) := by
    cases b
    · exact hy.1.apply 3
    · change High 0 (-(y 3) - -(x 3))
      rw [neg_sub_neg]
      exact hy.1.sub_symm.apply 3
  linarith only [H.orient hx, (abs_lt.mp (tiny_one e)).1]

omit [AxK.Theory] in
lemma widen (ht : t = r.w ∨ t = P.T) : r.w ≤ t ∧ t ≤ P.T := by
  rcases ht with rfl | rfl
  · exact ⟨le_rfl, H.wider⟩
  · exact ⟨H.wider, le_rfl⟩

lemma near_win (ht : t = r.w ∨ t = P.T)
    (hx : x ∈ V.win b) (hy : y ∈ P.box t x) : y ∈ V.win b :=
  have h0 : 0 ≤ t := H.w_pos.le.trans (H.widen ht).1
  ⟨H.near_cap hx.1 (box_mono h0 hy),
    std_nudge_abs hx.2 (((H.sun.stable ht hx.1 hy).apply 2).mono h0)⟩

lemma safe : Safe V where
  unique hx hy := H.unique hx hy
  tip hx hy := H.near_tip hx (box_mono H.T_pos.le hy)
  win hx hy := H.near_win (.inr rfl) hx hy
  orient hx := H.pole hx.1

end Sky

end

theorem safeTheory [AxK.Theory] : SafeTheory where
  safe climate good := (Sky.mk climate good).safe

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Room.Pairs.Play.safeTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Pairs.Play
