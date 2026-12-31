module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Axis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedSpace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.ExteriorEllAFTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.DrawsAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedNatural
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KerrK.ExteriorEllKerrKAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSSTools

/-!
# Stationary operators and their models

Relate the bulk operators in Schwarzschild inversion across the price
field / real model divide. Gauge calculations in the price field give
the operator on the left; it is modeled by the reduced differential
operator on the right even without requiring the real representative
of the metric to be vacuum exactly.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

/-!
# Reading annular estimates

Real models of price-field data and their measured sizes. Given the
through-order bounds at all price-field points one obtains through-order
bounds on the raw data out to any radius with polynomial growth (in
inverse zoom). With a separate crude estimate at larger radii we derive
global weighted Hölder control, trading arbitrarily small losses in
decay exponent and price.
-/

section

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Ext.Ell.Engine Ultra
open scoped Topology

variable [Zoom]

/-! ## Thin estimates -/

variable {a b : Hy ℝ} {p q : ℝ}

theorem step_join (h : a ≲[thin] stepR p) (h' : b ≲[thin] stepR q) :
    a*b ≲[thin] stepR (p+q) := by
  simp only [stepR_add]
  exact h.mul h'

theorem step_mul_iff (ha : a ≐[thin] stepR p) :
    a*b ≲[thin] stepR q ↔ b ≲[thin] stepR (q-p) := by
  constructor <;> intro h <;> eprice [ha, h]

theorem step_pow (ha : a ≐[thin] stepR p) (h : Ev (0 < a)) (q : ℝ) :
    (a^q) ≐[thin] stepR (p*q) := by
  eprice [ha, h]

theorem move_weight (ha : a ≐[thin] stepR (-p)) (h : Ev (0 < a)) (d : ℝ) :
    (a^d)*b ≲[thin] stepR q ↔ b ≲[thin] stepR (q+d*p) := by
  rw [step_mul_iff (step_pow ha h d)]
  ring_nf

theorem move_test (h : a ≲[thin] stepR p * b) (hb : Ev (0 ≤ b)) (l : q < p) :
    Ev (a ≤ stepR q * b) := by
  eprice [h, hb, l]

theorem step_ev (h : a ≲[thin] stepR p) (l : q < p) : Ev (a ≤ stepR q) :=
  (thin_lt h l).mono fun h => le_trans (le_abs_self _) h.le

/-! ## Interpolated Hölder cost -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {w α : ℝ}

private theorem small_increment {r d L : Hy ℝ}
    (ha : Goodα α) (hr : Ev (0 < r))
    (hd : Ev (0 ≤ d)) (hs : Ev (d ≤ stepR w * r))
    (hl : Ev (0 ≤ L)) (h : Ev (L ≤ stepR (q-w) * d / r)) :
    L ≲[thin] stepR (q-α*w) * (d/r)^α := by
  eprice [hr, hd, hs, hl, h, ha.1, ha.2]

private theorem large_increment {r d : Hy ℝ}
    (ha : Goodα α) (hr : Ev (0 < r)) (hs : Ev (stepR w * r ≤ d)) :
    stepR q ≲[thin] stepR (q-α*w) * (d/r)^α := by
  eprice [hr, hs, ha.1]

/-- Control on increments via endpoint values and first derivatives
on a small ball. Applied weight `c` is frozen on the ball. -/
theorem holder {f : Hy (E → F)} {r c : Hy ℝ} {x y : Hy E}
    (ha : Goodα α) (hr : Ev (0 < r)) (hc : Ev (0 < c))
    (hx : c * ‖f x‖ ≲[thin] stepR q) (hy : c * ‖f y‖ ≲[thin] stepR q)
    (h : ∀ z : Hy E, Ev (dist z x ≤ stepR (w+1) * r) →
      Ev (DifferentiableAt ℝ f z) ∧ c*r * ‖fderiv ℝ f z‖ ≲[thin] stepR (q-w)) :
    c * ‖f y - f x‖ ≲[thin] stepR (q - α*(w+1)) * (dist y x/r)^α := by
  have hl : Ev (0 ≤ c * ‖f y - f x‖) := hc.mono fun s => by positivity
  have H : Ev (stepR (w+1)*r ≤ dist y x ∨ dist y x ≤ stepR (w+1)*r) :=
    .of_forall (le_total ..)
  rcases ev_or.mp H with hs|hs
  · have hu : Ev (c * ‖f y - f x‖ ≤ c * ‖f y‖ + c * ‖f x‖) :=
      hc.mono fun hc => (mul_le_mul_of_nonneg_left (norm_sub_le ..) hc.le).trans_eq (mul_add ..)
    refine Budget.Bound.trans ?_ (large_increment (q:=q) ha hr hs)
    eprice [hu, hl, hy, hx]
  · refine small_increment ha hr (.of_forall dist_nonneg) hs hl ?_
    have hall : Ev (∀ z ∈ Metric.closedBall x (stepR (w+1)*r),
        DifferentiableAt ℝ f z ∧ c*r * ‖fderiv ℝ f z‖ ≤ stepR (q-(w+1))) :=
      ev_forall.mpr fun z => ev_imp.mpr fun hz =>
        (h z hz).1.and (step_ev (h z hz).2 (by linarith))
    filter_upwards [hall, hc, hr, hs] with _ ha hc hr hs
    rw [dist_eq_norm_sub]
    have g := (convex_closedBall x (stepR (w+1)*r)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (ha z hz).1) (fun z hz => (le_div_iff₀' (mul_pos hc hr)).mpr (ha z hz).2)
      (Metric.mem_closedBall_self (mul_nonneg (stepR_pos _).le hr.le)) hs
    exact (mul_le_mul_of_nonneg_left g hc.le).trans_eq (by field_simp)

/-! ## Geometry of the measured region -/

local notation "ρ" => Ax.srad
variable {x y : Hy (V 4)}

/-- Raw version of `extAF`, also for points too far to read. -/
def Deck (w : ℝ) (x : Hy (V 4)) : Prop :=
  Ev (3 ≤ ρ x) ∨ ρ x - 3 ≺[thin] stepR w

theorem Deck.two (h : Deck w x) (hw : 0 ≤ w) : Ev (2 < ρ x) := by
  rcases h with h|h
  · exact h.mono fun h => lt_of_lt_of_le (by norm_num) h
  · have : Ev (|ρ x - 3| < 1) := by eprice [h, hw]
    exact this.mono fun h => by linarith [(abs_lt.mp h).1]

theorem Deck.pos (h : Deck w x) (hw : 0 ≤ w) : Ev (0 < ρ x) :=
  (h.two hw).mono fun h => lt_trans (by norm_num) h

theorem Deck.ext [AxK.Theory] (h : Deck w x) {v} (hx : Reads v x) : v ∈ extAF w := by
  have r := model_srad (Set.mem_univ v) hx
  rcases h with h|h
  · exact .inl ((Reads.ofNat 3).le r h)
  · exact .inr ((r.sub (.ofNat 3)).high_iff.mpr h)

omit [Zoom] in
theorem lipschitz (x y : V 4) : |ρ y - ρ x| ≤ 2 * dist y x := by
  rw [dist_eq_norm_sub]
  refine (abs_rad_sub_rad_le ..).trans ((rad_le _).trans ?_)
  exact mul_le_mul (by norm_num [Real.sqrt_le_iff]) (norm_sp_le (y-x)) (norm_nonneg _) (by norm_num)

omit [Zoom] in
theorem side (h : Ev (dist y x ≤ ρ x / 64)) : ρ x ≐ ρ y := by
  have hl : Ev (|ρ y - ρ x| ≤ 2 * dist y x) := .of_forall (lipschitz ..)
  have : Ev (0 ≤ ρ x ∧ ρ y ≤ 2 * ρ x ∧ ρ x ≤ 2 * ρ y) := by
    filter_upwards [h, hl] with _ h g
    rw [abs_le] at g
    constructor
    · linarith [dist_nonneg (x:=y) (y:=x)]
    constructor <;> linarith
  rw [ev_and, ev_and] at this
  obtain ⟨h₁, h₂, h₃⟩ := this
  eprice [h₁, h₂, h₃]

theorem tiny (hw : 0 ≤ w) : Ev (stepR (w+1) ≤ 1/64) := by eprice [hw]

theorem deck_near (hw : 0 ≤ w) (hx : Ev (3 ≤ ρ x))
    (hy : Ev (dist y x ≤ stepR (w+1)*ρ x)) :
    (ρ x ≐ ρ y) ∧ Deck w y := by
  have hc := side <| show Ev (dist y x ≤ ρ x / 64) from by
    filter_upwards [hx, hy, tiny hw] with _ hx hy t
    nlinarith
  refine ⟨hc, ?_⟩
  by_cases h : Ev (3 ≤ ρ y)
  · exact .inl h
  right
  have hm : Ev (0 ≤ ρ y) := .of_forall (rad_nonneg _)
  have hl : Ev (|ρ y - ρ x| ≤ 2 * dist y x) := .of_forall (lipschitz ..)
  have hz : Ev (|ρ y - 3| ≤ |ρ y - ρ x|) := by
    filter_upwards [hx, ev_not.mpr h] with _ hx h
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  eprice [hc, hy, h, hm, hl, hz]

/-! ## Measured derivatives -/

def weight (j : ℕ) (d : ℝ) (g : V 4 → E) (x : V 4) : ℝ :=
  ρ x ^ (d+j) * ‖iteratedFDeriv ℝ j g x‖

omit [Zoom] in
theorem weight_zero (d) (g : V 4 → E) (x) :
    weight 0 d g x = ρ x ^ d * ‖g x‖ := by simp [weight]
omit [Zoom] in
theorem weight_one (d) (g : V 4 → E) (x) :
    weight 1 d g x = ρ x ^ (d+1) * ‖fderiv ℝ g x‖ := by simp [weight]

def Rate (j : ℕ) (d q : ℝ) (g : Hy (V 4 → E)) (x : Hy (V 4)) : Prop :=
  Ev (ContDiffAt ℝ j g x) ∧ weight j d g x ≲[thin] stepR q

variable {j : ℕ} {d d' : ℝ} {g : Hy (V 4 → E)}

theorem Rate.mono (h : Rate j d q g x) (hqp : p ≤ q) : Rate j d p g x :=
  ⟨h.1, h.2.trans (stepR_thin_iff.mpr hqp)⟩

theorem Rate.relax (h : Rate j d q g x) (hw : Ev (2 < ρ x)) (hd : d' ≤ d) :
    Rate j d' q g x := by
  refine ⟨h.1, ?_⟩
  have := h.2
  unfold weight at *
  eprice [this, hw, hd]

theorem Rate.far (h : Rate j d q g x) (hw : Ev (2 < ρ x)) (hf : ¬ Moderate (ρ x)) (hd : d' < d)
    (p : ℝ) : Rate j d' p g x := by
  refine ⟨h.1, ?_⟩
  have := h.2
  unfold Moderate at hf
  unfold weight at *
  eprice [this, hw, hf, hd]

def Still (g : Hy (V 4 → E)) : Prop := Ev (∀ z, Ax.StationaryAt g z)

theorem Rate.unshift (t : Hy ℝ) (h : Rate j d q g (Ax.shiftT t x)) (ht : Still g) :
    Rate j d q g x := by
  have a : Ev (ContDiffAt ℝ j g x ∧ weight j d g x = weight j d g (Ax.shiftT t x)) := by
    filter_upwards [h.1, ht] with _ hc hs
    have e : (fun y => g (y + t • Ax.dt)) = g :=
      funext fun y => by rw [← Ax.shiftT_eq_add_smul]; exact hs y _
    unfold weight
    rw [Ax.srad_shiftT, Ax.shiftT_eq_add_smul, ← iteratedFDeriv_comp_add_right, e]
    rw [Ax.shiftT_eq_add_smul] at hc
    exact ⟨e ▸ hc.comp x (contDiffAt_id.add contDiffAt_const), rfl⟩
  obtain ⟨hd, he⟩ := ev_and.mp a
  exact ⟨hd, by eprice [he, h.2]⟩

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E] {f : KV 4 → A}

def Veil (w : ℝ) (f : KV 4 → A) (g : Hy (V 4 → E)) : Prop :=
  ∀ x ∈ extAF w, DrawsAt f g x

variable [TransferTheory] [AxK.Theory] [AFTheory]

theorem Veil.rate
    (v : Veil w f g) (hw : 0 ≤ w) (hb : BoundAF w j d q f) (ht : Still g)
    (hx : Deck w x) (hm : Moderate (ρ x)) :
    Rate j d q g x := by
  refine Rate.unshift (-(x 0)) ?_ ht
  let y : Hy (V 4) := Ax.shiftT (-(x 0)) x
  have hy : Deck w y := hx
  have h : Ev (‖y‖ ≤ ρ x) :=
    by
      filter_upwards with _
      simpa [y, Ax.shiftT, norm_tx] using norm_le_rad (sp x)
  have m : Moderate ‖y‖ := ((wide.of_bound (.of_le (.of_forall (norm_nonneg _)) h)).trans hm)
  obtain ⟨z, hz⟩ := (exists_reading_iff (A := KV 4)).mpr m
  have he := hy.ext hz
  obtain ⟨s, _, hr⟩ := exists_cost hw he
  have hs := (model_srad (Set.mem_univ _) hz).exactPrice_iff.mp hr
  obtain ⟨_, hn, ha, hb'⟩ := v z he
  exact ⟨(hb' hn.mem hz j).1,
    (move_weight hs (hy.pos hw) _).mpr
      ((ha.price_iter_iff hb' hn hz).mpr (hb z he s hr j le_rfl))⟩

end

/-! ## Global right hand side estimate -/

/-- Crude condition out past all price scales. -/
def Away (g : Hy (V 4 → E)) : Prop :=
  ∃ q : ℝ, ∀ x : Hy (V 4), ¬ Moderate (ρ x) → Ev (2 < ρ x) →
    ∀ j ≤ 1, Rate j 2.8 q g x

def Rates (w p q : ℝ) (g : Hy (V 4 → E)) : Prop :=
  ∀ x : Hy (V 4), Deck w x →
    Rate 0 (p+2) q g x ∧ Rate 1 (p+2) (q-w) g x

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E] {f : KV 4 → A}
  [TransferTheory] [AxK.Theory] [AFTheory]

theorem Veil.rates (v : Veil w f g) (hw : 0 ≤ w)
    (hf : RegAF w f) (hb : BoundAF w 0 2.8 q f) (ht : Still g) (ha : Away g) :
    (∃ q', Rates w 0.8 q' g) ∧ (∀ p < 0.8, Rates w p q g) := by
  obtain ⟨s, hs⟩ := ha
  have hd : BoundAF w 1 2.8 (q-w) f := by simpa using hb.more hf hw 1
  constructor
  · refine ⟨min q s, fun x hx => ?_⟩
    rw [show (0.8:ℝ) + 2 = 2.8 by norm_num]
    by_cases m : Moderate (ρ x)
    · exact ⟨(v.rate hw hb ht hx m).mono (min_le_left ..),
        (v.rate hw hd ht hx m).mono (by gcongr; exact min_le_left ..)⟩
    · have hi := hs x m (hx.two hw)
      exact ⟨(hi 0 (by decide)).mono (min_le_right ..),
        (hi 1 le_rfl).mono (by linarith [min_le_right q s])⟩
  intro p hp x hx
  have t := hx.two hw
  by_cases m : Moderate (ρ x)
  · exact ⟨(v.rate hw hb ht hx m).relax t (by linarith), (v.rate hw hd ht hx m).relax t (by linarith)⟩
  · exact ⟨(hs x m t 0 (by decide)).far t m (by linarith) _,
      (hs x m t 1 le_rfl).far t m (by linarith) _⟩

end

theorem Rate.zero_scaled (h : Rate 0 d q g x)
    (r : Hy ℝ) (hx : Ev (0 < ρ x)) (hr : Ev (0 < r)) (hs : r ≐ ρ x) :
    r ^ d * ‖g x‖ ≲[thin] stepR q := by
  have := h.2
  simp only [weight_zero] at this
  eprice [this, hx, hr, hs]

theorem Rate.one_scaled (h : Rate 1 d q g x)
    (r : Hy ℝ) (hx : Ev (0 < ρ x)) (hr : Ev (0 < r)) (hs : r ≐ ρ x) :
    Ev (DifferentiableAt ℝ g x) ∧ r ^ d * r * ‖fderiv ℝ g x‖ ≲[thin] stepR q := by
  refine ⟨h.1.mono (fun t => t.differentiableAt (by simp)), ?_⟩
  have := h.2
  simp only [weight_one] at this
  eprice [this, hx, hr, hs]

omit [Zoom] in
theorem screen_top (p : ℝ) (x : V 4) (h : 0 < ρ x) :
    (screenZ p 0).top x = ρ x ^ (p+2) := by
  simp only [Zone.top, Zone.w, Zone.σ, screenZ, div_self h.ne', Real.sqrt_one, mul_one]
  rw [Real.rpow_add h, Real.rpow_two]

theorem Rates.SBdY (h : Rates w p q g) (ha : Goodα α) (hw : 0 ≤ w)
    {q'} (hl : q' < q-α*(w+1)) :
    Ev (SBdY α p 0 (stepR q') g) := by
  let Z := screenZ p 0
  suffices H : Ev (∀ x ∈ Z.set, ‖Z.yQty g x x‖ ≤ stepR q' ∧
      ∀ y ∈ Z.set, dist y x ≤ ρ x/64 →
        ‖Z.yQty g x y - Z.yQty g x x‖ ≤ stepR q' * (dist y x / ρ x)^α) from
    H.mono fun H => ⟨fun x hx => (H x hx).1, fun x hx => (H x hx).2⟩
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_and.mpr ?_
  have e : Ev (3 ≤ ρ x) := hx.mono fun t => t.1
  have dx : Deck w x := .inl e
  have hr := dx.pos hw
  have hc : Ev (0 < ρ x ^ (p+2)) := hr.mono fun t => by positivity
  have hx := (h x dx).1.zero_scaled _ hr hr (.refl _)
  constructor
  · filter_upwards [hr, hc, step_ev hx (show q' < q by nlinarith [ha.1])] with _ hr hc b
    rwa [Zone.yQty, norm_smul, screen_top p _ hr, Real.norm_eq_abs, abs_of_pos hc]
  refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ev_imp.mpr fun hs => ?_
  have dy : Deck w y := .inl (hy.mono fun t => t.1)
  have hy := (h y dy).1.zero_scaled _ (dy.pos hw) hr (side hs)
  have a := holder ha hr hc hx hy (w := w) fun z hz =>
    let t := deck_near hw e hz
    (h z t.2).2.one_scaled _ (t.2.pos hw) hr t.1
  filter_upwards [hr, hc, move_test a (hr.mono fun t => by positivity) hl] with _ hr hc b
  rwa [Zone.yQty, Zone.yQty, ← smul_sub, norm_smul,
    screen_top p _ hr, Real.norm_eq_abs, abs_of_pos hc]

/-! ## Distant cut-off

We use a radial cut-off to arrange the crude away condition in both
existence and a priori bounds. The inverse radius detects violation
of a relaxed size bound in the first four derivatives. At every radius
of moderate growth these bounds already hold by price measurements,
so the cut-off only changes the field beyond all price scales.

This is a raw construction on individual inputs. It needs to be,
since in families we'll take inputs depending on raw representatives
of possibly external parameters.
-/

def Ticket (d C : ℝ) (g : V 4 → E) (x : V 4) : Prop :=
  ∀ j ≤ 4, weight j d g x ≤ C

def tolls (d C : ℝ) (g : V 4 → E) : Set ℝ :=
  {t | t = 0 ∨ ∃ x, 3 ≤ ρ x ∧ ¬Ticket d C g x ∧ t = (ρ x)⁻¹}

def knob (d C : ℝ) (g : V 4 → E) := sSup (tolls d C g)

section
omit [Zoom]
variable {C : ℝ} {v : V 4 → E}

theorem tolls_bdd : BddAbove (tolls d C v) := by
  use 1
  rintro _ (rfl | ⟨x, h, _, rfl⟩)
  · norm_num
  · exact inv_le_one_of_one_le₀ (by linarith)

theorem knob_nonneg : 0 ≤ knob d C v := le_csSup tolls_bdd (.inl rfl)

theorem knob_ticket {x} (hx : 3 ≤ ρ x) (h : knob d C v * ρ x < 1) :
    Ticket d C v x := by
  by_contra hn
  have hm : (ρ x)⁻¹ ≤ knob d C v := le_csSup tolls_bdd (.inr ⟨x, hx, hn, rfl⟩)
  rw [← one_div, div_le_iff₀ (by linarith)] at hm
  linarith

def taper (s : ℝ) (x : V 4) :=
  Real.smoothTransition (2 - 4*(s * ρ x))

def shear (s : ℝ) (g : V 4 → E) : V 4 → E := fun x => taper s x • g x

theorem taper_zero (s : ℝ) (x) (h : 1/2 ≤ s * ρ x) : taper s x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem taper_one (s : ℝ) (x) (h : s * ρ x ≤ 1/4) : taper s x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem taper_cd (s : ℝ) : ContDiff ℝ ∞ (taper s) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rcases (rad_nonneg (sp x)).eq_or_lt with h|h
  · have a : s * ρ x < 1 / 4 := by rw [show ρ x = 0 from h.symm]; norm_num
    exact (contDiffAt_const (c := 1)).congr_of_eventuallyEq <|
      ((continuous_const.mul Ax.continuous_srad).continuousAt.eventually
        (gt_mem_nhds a)).mono fun x h => taper_one s x h.le
  exact Real.smoothTransition.contDiff.contDiffAt.comp x
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_const.mul (Ax.contDiffAt_srad h))))

theorem shear_decay (hC : 0 ≤ C) (x) (hx : 3 ≤ ρ x) :
    ‖shear (knob d C v) v x‖ ≤ C * ρ x ^ (-d) := by
  rw [shear]
  have hr : 0 < ρ x := by linarith
  rcases le_or_gt (1/2) (knob d C v * ρ x) with h|h
  · rw [taper_zero _ _ h, zero_smul, norm_zero]
    positivity
  have b := knob_ticket hx (h.trans (by norm_num)) 0 (by decide)
  rw [weight_zero] at b
  rw [norm_smul, taper, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans ?_
  rwa [Real.rpow_neg hr.le, ← div_eq_mul_inv, le_div_iff₀' (by positivity)]

end

/-- The scale chosen by the ticket test is undetectable if we
pass the test on all moderate radii. Includes scale zero. -/
theorem knob_flat {C : Hy ℝ}
    (h : ∀ x : Hy (V 4), Ev (3 ≤ ρ x) → Moderate (ρ x) → Ev (Ticket d C g x)) :
    Flat (knob d C g) := by
  apply flat_iff.mpr
  intro p
  have hx : Ev (∀ x, 3 ≤ ρ x → ρ x ≤ stepR (-(p+1)) → Ticket d C g x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ev_imp.mpr fun hle => h x hx ?_
    refine moderate_iff.mpr ⟨-(p+1), ?_⟩
    simpa only [Ax.srad, abs_of_nonneg (rad_nonneg _)] using hle
  filter_upwards [hx, stepR_lt (lt_add_one p)] with _ hx hp
  rw [abs_of_nonneg knob_nonneg]
  refine lt_of_le_of_lt (csSup_le ⟨0, Or.inl rfl⟩ ?_) hp
  rintro _ (rfl|⟨x, hr, hn, rfl⟩)
  · exact (stepR_pos _).le
  · have : stepR (-(p+1)) < ρ x := lt_of_not_ge fun h => hn (hx x hr h)
    rw [stepR_neg] at this
    exact (inv_lt_comm₀ (by linarith) (stepR_pos _)).mpr this |>.le

section
variable {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E] {f : KV 4 → A}
  [AxK.Theory]

theorem Veil.flat [TransferTheory] [AFTheory] (v : Veil w f g)
    (hw : 0 ≤ w) (hb : BoundAF w 4 d q f) (ht : Still g) {p} (h : p < q) :
    Flat (knob d (stepR p) g) := by
  refine knob_flat fun x hx hm => ?_
  have t : Ev (∀ j : Fin 5, weight j d g x ≤ stepR p) :=
    eventually_all.mpr fun j =>
      step_ev (v.rate hw (hb.order (show (j:ℕ) ≤ 4 by omega)) ht (.inl hx) hm).2 h
  exact t.mono fun h j hj => h ⟨j, by omega⟩

omit [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A] [RepsCart A E] in
theorem Veil.shear {s : Hy ℝ} (v : Veil w f g) (hs : Flat s) :
    Veil w f (Booth.Crystal.shear s g) := by
  intro x hx
  refine drawsAt_iff.mpr <| (drawsAt_iff.mp (v x hx)).mono ?_
  intro y hy z hz
  have hm := (model_srad (Set.mem_univ y) hz).moderate
  have ht : Ev (s * ρ z < 1/4) := by
    unfold Moderate at hm
    unfold Flat at hs
    eprice [hm, hs]
  have he : Ev (Booth.Crystal.shear s g =ᶠ[𝓝 z] g) := by
    refine ht.mono fun ht => ?_
    filter_upwards [(continuous_const.mul Ax.continuous_srad).continuousAt.eventually
      (gt_mem_nhds ht)] with a ha
    rw [Booth.Crystal.shear, taper_one _ _ ha.le, one_smul]
  exact ⟨(hy hz).1.congr (he.mono fun h => h.self_of_nhds.symm), (hy hz).2.congr he⟩

end

/-! ## Recovering the whole domain

Enough to identify fields and equations strictly above the screen.
Everything through the little collar in `extAF` is then automatic by
analyticity on discs.
-/

section
variable [AxK.Theory]

theorem deck_iff {v : KV 4} (hx : Reads v x) : Deck w x ↔ v ∈ extAF w := by
  refine ⟨fun h => h.ext hx, fun h => ?_⟩
  have h3 : Reads (3:K) 3 := .ofNat _
  have hr := model_srad (Set.mem_univ v) hx
  by_cases hs : 3 < srad v
  · exact .inl ((h3.ev_lt hr hs).mono fun t => t.le)
  refine .inr ((hr.sub h3).high_iff.mp ?_)
  rcases h with h|h
  · rw [le_antisymm (not_lt.mp hs) h, sub_self]
    exact .zero
  · exact h

theorem above_mem (Y : KV 4) (h : 3 < srad Y) : ∀ᶠ Z in nhdsZ Y, 3 < srad Z := by
  obtain ⟨p, e⟩ := exists_exact (sub_pos.mpr h).ne'
  filter_upwards [eventually_high_nhdsZ p] with Z hz
  obtain ⟨t, ht, g⟩ := hz
  have a := ((price_srad_sub g).high ht).abs_lt e.low
  rw [abs_of_pos (sub_pos.mpr h), abs_lt] at a
  linarith

theorem above_continue [AFTheory] [ArcTheory]
    {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f g : KV 4 → A}
    (hw : 0 ≤ w)
    (hf : ∀ x ∈ extAF w, Hol f (discAF w x))
    (hg : ∀ x ∈ extAF w, Hol g (discAF w x))
    (e : ∀ x, 3 < srad x → f x = g x) :
    Set.EqOn f g (extAF w) := by
  intro X hx
  rcases lt_or_ge 3 (srad X) with h|h
  · exact e X h
  have hs : High w (srad X - 3) := by
    rcases hx with h'|h'
    · rw [le_antisymm h h', sub_self]
      exact .zero
    · exact h'
  have hr := srad_pos hw hx
  have h3 : ExactPrice 0 (3:K) := by
    have : Reads (3:K) 3 := .ofNat _
    apply this.exactPrice_iff.mpr
    simp only [stepR_zero]
    eprice []
  have ex : ExactPrice 0 (srad X) := by
    simpa using h3.add (hs.mono hw)
  let R := 3 + mon (w+1)
  have hR : 3 < R := lt_add_of_pos_right _ (mon_pos _)
  have eR : ExactPrice 0 R := h3.add ((Price.mon _).high (by linarith))
  let k := (R - srad X) / srad X
  let V := ktx 0 (ksp X)
  let Y := X + k • V
  have hz : R^2 = srad Y ^ 2 := by
    have t : (1+k)*srad X = R := by unfold k; field_simp; ring
    rw [← t, mul_pow, srad_sq, srad_sq]
    change _ = (X 1 + k*X 1)^2 + (X 2 + k*X 2)^2 + (X 3 + k*X 3)^2
    ring

  have ey : R = srad Y := (sq_eq_sq₀ (by linarith) (srad_nonneg _)).mp hz
  have y3 : 3 < srad Y := ey ▸ hR
  have dy : discAF w Y = disc w Y := by
    simpa using discAF_eq (x:=Y) (s:=0) (by simpa [← ey]) w
  have hy : Y ∈ extAF w := .inl y3.le
  refine Hol.eqOn_disc_of_eventuallyEq (dy ▸ hf Y hy) (dy ▸ hg Y hy)
    ((above_mem Y y3).mono e) ?_
  have hu : High w (R - srad X) := by
    convert ((Price.mon (w+1)).high (lt_add_one w)).sub hs using 1
    unfold R
    ring
  have hk : High w k := by simpa using hu.div ex.low
  have hV : Price 0 V := Price.zero.ktx (price_srad_iff.mp ex.price)
  refine High.sub_symm ?_
  rw [show Y-X = k • V by unfold Y; abel]
  simpa using hk.smul_price hV

end

/-! ## From measured derivatives back to price-field solutions -/

def Measured (w d q : ℝ) (g : Hy (V 4 → E)) : Prop :=
  (∀ x : Hy (V 4), Deck w x → Moderate (ρ x) → ∀ j ≤ 2, Rate j d q g x) ∧
    ∃ p : ℝ, ∀ x : Hy (V 4), Deck w x → Moderate (ρ x) →
      ∀ j, Rate j d (p-j*w) g x

section
variable (A : Type) [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [Reps A E] [RepsCart A E]
  [TransferTheory] [AxK.Theory] [AFTheory]

theorem Measured.read (h : Measured w d q g) (hw : 0 ≤ w) :
    ∃ f : KV 4 → A, RegAF w f ∧ Veil w f g ∧ BoundAF w 2 d q f := by
  obtain ⟨p, hp⟩ := h.2
  have hr (X) (e : X ∈ extAF w) (s) (hs : ExactPrice (-s) (srad X)) :
      RateZ g (discAF w X) (p+d*s) (w-s) := by
    intro Y hy y hread j
    have dr := (deck_iff hread).mpr (discAF_subset hw e hy)
    have m := model_srad (Set.mem_univ Y) hread
    obtain ⟨h1, h2⟩ := hp y dr m.moderate j
    have hs' := m.exactPrice_iff.mp (cost_discAF hs hw hy)
    unfold weight at h2
    rw [move_weight hs' (dr.pos hw)] at h2
    rw [show p - j*w + (d+j)*s = p+d*s-j*(w-s) by ring] at h2
    exact ⟨h1, h2⟩
  let f := shadowZ (KV 4) A g
  have ht : TameZ g (extAF w) := by
    intro X hx x hread
    obtain ⟨s, _, hs⟩ := exists_cost hw hx
    exact (hr X hx s hs).tame
      ((mem_nhdsZ.mp (discAF_mem X w)).mem) hread
  have hm : ModelsOn f g (extAF w) := ht.models_shadowZ
  refine ⟨f, ⟨⟨_, hm⟩, ?_⟩, fun X hx => ⟨_, extAF_mem hw hx, hm, ht⟩, ?_⟩
  · intro X hx
    obtain ⟨s, _, hs⟩ := exists_cost hw hx
    have a := hr X hx s hs
    rw [discAF_eq hs] at a ⊢
    exact a.hol_shadowZ
  intro X hx s hs j hj
  obtain ⟨x, hread⟩ := exists_reads X
  have dr := (deck_iff hread).mpr hx
  have m := model_srad (Set.mem_univ X) hread
  exact (hm.price_iter_iff ht (extAF_mem hw hx) hread).mp
    ((move_weight (m.exactPrice_iff.mp hs) (dr.pos hw) _).mp (h.1 x dr m.moderate j hj).2)

end

end

/-! # Operator transfer -/

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Ext.Ell.Engine Ultra
open scoped Topology

open Ext.EE.Spot
open Cal

variable [Zoom]

namespace Glass

open Ext.Ell.Reduced

/-! ## Differential transfer -/

inductive Side where
  | blue (x : KV 4)
  | red (i : UIdx) (x : V 4)

def R : Side → Type
  | .blue _ => K
  | .red _ _ => ℝ

instance (i : Side) : Field (R i) := by
  cases i <;> dsimp only [R] <;> infer_instance

instance (i : Side) : Algebra ℚ (R i) := by
  cases i
  · exact inferInstanceAs (Algebra ℚ K)
  · exact inferInstanceAs (Algebra ℚ ℝ)

def grade (x : KV 4) : Grade R where
  ok _ f := DrawsAt (fun y => f (.blue y)) (fun [i : UIdx] y => f (.red i y)) x
  zero _ := DrawsAt.zero
  one := DrawsAt.one
  half := DrawsAt.const (by
    change Reads (EE.half : K) (fun [UIdx] => (EE.half : ℝ))
    simp only [EE.half, map_inv₀, map_ofNat]
    exact (Reads.ofNat 2).inv (by norm_num))
  add h k := h.add k
  neg h := h.neg
  mul h k := h.mul k

abbrev M := Mat 4 4
abbrev I := Fin 4

def layerM (f : Ten) (g : Hy (V 4 → M)) : ∀ i, MS I (R i)
  | .blue x => ms (E := K) f x
  | .red i x => without_expected_type Chart.jetTwo (@g i) x

def layerV (f : SS.Vec) (g : Hy (V 4 → V 4)) : ∀ i, VS I (R i)
  | .blue x => vs (E := K) f x
  | .red i x => without_expected_type Chart.jetTwo (@g i) x

variable [ZoomTheory] [TransferTheory] {x : KV 4}
  {f h : Ten} {g j : Hy (V 4 → M)} {v : SS.Vec} {u : Hy (V 4 → V 4)}

theorem pdM (h : DrawsAt f g x) (hf : niceM f x) (i : I) :
    DrawsAt (fun y => dm f y i) (pd i g) x :=
  (h.pd i).congr (hf.eventually.mono fun _ hy => (Matrix.ext (hy.difZ_D i)).symm)

theorem pdV (h : DrawsAt v u x) (hv : niceV v x) (i : I) :
    DrawsAt (fun y => dv v y i) (pd i u) x :=
  (h.pd i).congr (hv.eventually.mono fun _ hy => (funext (hy.difZ_D i)).symm)

theorem onM (h : DrawsAt f g x) (hf : niceM f x) :
    (grade x).OnMS 0 0 (layerM f g) :=
  ⟨h.entry, fun i => (pdM h hf i).entry, fun i j =>
    (pdM (pdM h hf j) (nice_dm hf j) i).entry⟩

theorem onV (h : DrawsAt v u x) (hv : niceV v x) :
    (grade x).OnVS 0 0 (layerV v u) :=
  ⟨h.apply, fun i => (pdV h hv i).apply, fun i j =>
    (pdV (pdV h hv j) (nice_dv hv j) i).apply⟩

theorem onMetric (h : DrawsAt f g x) (hf : IsMetricAt f x) :
    (grade x).OnMetric 0 (layerM f g) :=
  ⟨onM h hf.nice, (h.matrix_inv hf.det_ne).entry⟩

omit [ZoomTheory] [TransferTheory] in
theorem mat {a : ∀ i, Mx I (R i)} {q} (h : (grade x).mx q a) :
    DrawsAt (B := KMat 4 4) (fun y => a (.blue y)) (fun [i : UIdx] y => a (.red i y)) x :=
  .matrix h

omit [ZoomTheory] [TransferTheory] in
theorem vec {a : ∀ i, I → R i} {q} (h : (grade x).vec q a) :
    DrawsAt (B := KV 4) (fun y => a (.blue y)) (fun [i : UIdx] y => a (.red i y)) x :=
  .pi h

theorem lich (hf : DrawsAt f g x) (m : IsMetricAt f x)
    (hh : DrawsAt h j x) (n : niceM h x) :
    DrawsAt (Lich f h) (Engine.L .m g j) x :=
  without_expected_type mat ((grade x).waveForm (onMetric hf m) (onM hh n))

theorem vect (hf : DrawsAt f g x) (m : IsMetricAt f x)
    (hv : DrawsAt v u x) (n : niceV v x) :
    DrawsAt (Vect f v) (Engine.L .v g u) x :=
  without_expected_type vec ((grade x).vecForm (onMetric hf m) (onV hv n))

theorem sym (hf : DrawsAt f g x) (m : IsMetricAt f x)
    (hv : DrawsAt v u x) (n : niceV v x) :
    DrawsAt (DeT.symD f v) (Engine.SymD g u) x :=
  without_expected_type mat ((grade x).symForm (onMetric hf m) (onV hv n))

end Glass

/-! ## Identifying the bulk operator -/

variable {w : ℝ}

section
variable [AFTheory] [ToolsTheory] [ZoomTheory]
  {p : Pilot} {x : KV 4}
variable [GaugeTheory]

omit [ToolsTheory] [ZoomTheory] [GaugeTheory] in
theorem symm_at {h : Ten} (hh : TenOK w h) (hw : 0 ≤ w) (hx : x ∈ extAF w) :
    IsSymmAt h x :=
  ⟨niceM_zoom.mpr (hh.holAt hx), mem_of_superset (extAF_mem hw hx) (fun _ => hh.symm _)⟩

theorem bulk_m (hp : Okay p w) {h : Ten} (hh : TenOK w h) (hx : x ∈ extAF w) :
    bulk p .m h x = Reduced.Lich p.g h x := by
  have m := hp.facts.metric hx
  have e : App p h x = (-EE.half : K) • reverse p (Reduced.Lich p.g h) x :=
    (sub_eq_add_neg ..).symm.trans <| m.reduced.app_eq (symm_at hh hp.facts.width hx)
      (hp.good.ricci _ (extAF_mono hp.width hx))
  change (-2 : K) • reverse p (App p h) x = _
  rw [reverse, e, reverse, EE.rev_smul, m.isMetric.rev_rev (by simp), smul_smul,
    neg_mul_neg, EE.two_mul_half, one_smul]

theorem bulk_v (hp : Okay p w) {v : Vec} (hv : VecOK w v) (hx : x ∈ extAF w) :
    bulk p .v v x = Reduced.Vect p.g v x := by
  rw [(hp.facts.metric hx).reduced.Vect_eq (niceV_zoom.mpr (hv.holAt hx))]
  have e : bGauge p.g (DeT.symD p.g v) x = -SS.D p (Bstar p v) x := by
    let h := hp.facts.Bstar_reg hv.toRegAF
    refine Eq.trans ?_ ((divCov_linear p.g).neg (niceM_zoom.mpr (h.holAt hx)))
    simp only [Bstar, Pi.neg_apply, neg_neg]
    rfl
  rw [e, smul_neg, ← neg_smul]
  rfl

theorem draws_bulk [TransferTheory] {k : Rank} {u : Bundle k}
    {g : Hy (V 4 → Glass.M)} {v : Hy (V 4 → k.R)}
    (hp : Okay p w) (hu : Good w k u) (hx : x ∈ extAF w)
    (h : DrawsAt p.g g x) (hu' : DrawsAt u v x) :
    DrawsAt (bulk p k u) (Engine.L k g v) x := by
  have nh := extAF_mem hp.facts.width hx
  have n := hu.reg.holAt hx
  cases k
  · exact (Glass.vect h (hp.facts.metric hx) hu' (niceV_zoom.mpr n)).congr
      (mem_of_superset nh fun _ => bulk_v hp hu)
  · exact (Glass.lich h (hp.facts.metric hx) hu' (niceM_zoom.mpr n)).congr
      (mem_of_superset nh fun _ => bulk_m hp hu)
end

/-! ## The Schwarzschild metric -/

theorem ext_far (hw : 0 ≤ w) {x : KV 4} (hx : x ∈ extAF w) : 2 < srad x := by
  rcases hx with h|h
  · exact lt_of_lt_of_le (by norm_num) h
  · have b := (h.mono hw).abs_lt ExactPrice.one.low
    rw [abs_one, abs_lt] at b
    linarith [b.1]

theorem veil_schwarz [KerrK.Theory] [AFTheory] [ToolsTheory] (hw : 0 ≤ w) :
    Veil w schwarzPilot.g (Kerr.bl 0) := by
  have maps : Set.MapsTo (fun x => (0, x)) (extAF w) KerrK.outer := by
    intro x hx
    exact ⟨by simp, (KerrK.rplus_le _).trans_lt (ext_far hw hx)⟩
  have d : Veil w (fun x => ((0:K), x)) (fun x => (0, x)) :=
    fun _ _ => .pair .zero .id
  have m := modelsOn_of_drawsAt d
  have t := tameZ_of_drawsAt d
  intro x hx
  have nh := extAF_mem hw hx
  refine ((KerrK.model_bl.comp m maps).drawsAt (KerrK.tame_bl.comp t m maps) nh).congr ?_
  exact mem_of_superset nh (fun _ h => schwarz_eq (ext_far hw h))

/-! ## Projection to admissible fields -/

variable {k : Rank} {f : Bundle k} {g : Hy (V 4 → k.R)}
  {z : Z k} {z' : Hy k.R}

structure Clean (u : V 4 → k.R) : Prop where
  cd : ContDiff ℝ ∞ u
  sta (x) : Ax.StationaryAt u x
  symm (x) : k.Symm (u x)
  inv (x) : k.pull inversion (u (inversion *ᵥ x)) = u x

omit [Zoom] in
theorem Clean.ok {u : V 4 → k.R} (h : Clean u) : SOK k 0 u where
  near_cd _ _ := .of_forall fun _ => h.cd.contDiffAt
  symm _ _ := .of_forall h.symm
  time x _ := h.sta x
  parity x _ := h.inv x

def tilt : (k : Rank) → k.R →L[ℝ] k.R
  | .v => .id ℝ _
  | .m => (Matrix.transposeLinearEquiv _ _ _ _).toLinearMap.toContinuousLinearMap

def mirror : (k : Rank) → Z k → Z k
  | .v => id
  | .m => Matrix.transpose

def turnBack : (k : Rank) → Z k → Z k
  | .v => parity
  | .m => fun m => parityM * m * parityM

def polish (k : Rank) : k.R →L[ℝ] k.R :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + tilt k)

section
open SmoothBranching.Extensions
omit [Zoom]
theorem tilt_eq_iff (z : k.R) : tilt k z = z ↔ k.Symm z := by
  cases k
  · exact iff_of_true rfl trivial
  · rfl

theorem symm_polish (z : k.R) : k.Symm (polish k z) := by
  have e : tilt k (tilt k z) = z := by cases k <;> rfl
  rw [← tilt_eq_iff]
  change tilt k ((2:ℝ)⁻¹ • (z + tilt k z)) = _
  rw [map_smul, map_add, e, add_comm (tilt k z)]
  rfl

def down (x : V 4) : V 4 := tx 0 (sp x)

def scrub (u : V 4 → k.R) (x : V 4) : k.R :=
  (2:ℝ)⁻¹ • (polish k (u (down x)) + k.pull inversion (polish k (u (inversion *ᵥ down x))))

theorem scrub_clean {u : V 4 → k.R} (h : ContDiff ℝ ∞ u) : Clean (scrub u) := by
  constructor
  · have d : ContDiff ℝ ∞ down := contDiff_const.tx contDiff_sp
    exact contDiff_const.smul (((polish k).contDiff.comp (h.comp d)).add
      ((k.pullL inversion).toContinuousLinearMap.contDiff.comp ((polish k).contDiff.comp
        (h.comp (inversion.mulVecLin.toContinuousLinearMap.contDiff.comp d)))))
  · intro x t
    simp only [scrub, down, Ax.sp_shiftT]
  · exact fun x => ((symm_polish _).add ((symm_polish _).pull _)).smul _
  · intro x
    have e : down (inversion *ᵥ x) = inversion *ᵥ down x := by
      rw [← tx_sp (inversion *ᵥ down x)]
      simp [down, inversion_sp, inversion_time]
    simp only [scrub, e, Matrix.mulVec_mulVec, inversion_sq, Matrix.one_mulVec,
      Rank.pull_smul, Rank.pull_add, ← Rank.pull_mul, Rank.pull_one]
    rw [add_comm]
end

theorem mirror_reads (h : Reads z z') : Reads (mirror k z) (tilt k z') := by
  cases k
  · exact h
  · exact fun i j => h j i

theorem half_reads : Reads ((2:K)⁻¹) ((2:ℝ)⁻¹) :=
  (Reads.ofNat _).inv (by norm_num)

theorem half_double (z : Z k) : (2:K)⁻¹ • (z + z) = z := by
  rw [← two_smul K z, inv_smul_smul₀ (by norm_num : (2:K) ≠ 0)]

theorem parityM_reads : Reads parityM inversion := by
  intro i j
  simp only [parityM, keta, Matrix.neg_apply, inversion, Matrix.diagonal_apply]
  by_cases h : i = j
  · simp only [ite_eq_left h]
    fin_cases i
    · simp; exact .one
    all_goals exact Reads.one.neg
  · simp only [ite_eq_right h, neg_zero]; exact .zero

variable [AxK.Theory]

theorem parity_reads {x : KV 4} {y : Hy (V 4)} (h : Reads x y) :
    Reads (parity x) (inversion *ᵥ y) := by
  rw [← parityM_mulVec]
  exact parityM_reads.mulVec h

theorem turnBack_reads (h : Reads z z') : Reads (turnBack k z) (k.pull inversion z') := by
  have e : inversionᵀ = inversion := Matrix.diagonal_transpose _
  cases k
  · simp only [Rank.pull_v, e]
    exact parity_reads h
  · simp only [Rank.pull_m, e]
    exact (parityM_reads.mul h).mul parityM_reads

variable {x : KV 4}

omit [AxK.Theory] in
theorem good_iff :
    Good w k f ↔ RegAF w f ∧
      ∀ x ∈ extAF w, AxK.StationaryAt f x ∧ mirror k (f x) = f x ∧
        f (parity x) = turnBack k (f x) := by
  cases k
  · exact ⟨fun h : VecOK w f =>
      ⟨h.toRegAF, fun x hx => ⟨h.sta _ hx, rfl, h.even _ hx⟩⟩,
      fun ⟨r, h⟩ => ⟨r, fun _ hx => (h _ hx).1, fun _ hx => (h _ hx).2.2⟩⟩
  · exact ⟨fun h : TenOK w f =>
      ⟨h.toRegAF, fun x hx => ⟨h.sta _ hx, h.symm _ hx, h.even _ hx⟩⟩,
      fun ⟨r, h⟩ => ⟨r, fun _ hx => (h _ hx).1, fun _ hx => (h _ hx).2.1, fun _ hx => (h _ hx).2.2⟩⟩

theorem Veil.good (v : Veil w f g) (r : RegAF w f) (h : Ev (Clean g)) :
    Good w k f := by
  rw [good_iff]
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := exists_reads x
  have hz := (v x hx).reads hy
  refine ⟨?_, (mirror_reads hz).eq hz (h.mono fun c => (tilt_eq_iff _).mpr (c.symm _)), ?_⟩
  · intro t
    obtain ⟨s, hs⟩ := exists_reads t
    have hs : Reads (shiftT t x) (Ax.shiftT s y) := ((hy 0).add hs).ktx hy.ksp
    exact ((v _ (shift_mem hx t)).reads hs).eq hz (h.mono fun c => c.sta _ _)
  · refine ((v _ (parity_mem hx)).reads (parity_reads hy)).eq (turnBack_reads hz) ?_
    filter_upwards [h] with _ h
    rw [← h.inv (inversion *ᵥ y), Matrix.mulVec_mulVec, inversion_sq, Matrix.one_mulVec]

variable [AFTheory]

omit [AxK.Theory] in
theorem Veil.polish (v : Veil w f g) (hw : 0 ≤ w) (hf : Good w k f) :
    Veil w f (fun y => Booth.Crystal.polish k (g y)) := by
  intro x hx
  have h := v x hx
  have t := h.map (mirror k) (tilt k) (fun _ _ h => mirror_reads h)
  apply ((DrawsAt.const half_reads).smul (h.add t)).congr
  filter_upwards [extAF_mem hw hx] with y hy
  rw [((good_iff.mp hf).2 _ hy).2.1, half_double]

def low (x : KV 4) : KV 4 := ktx 0 (ksp x)

omit [AxK.Theory] [AFTheory] in
theorem draws_low : DrawsAt low down x :=
  DrawsAt.id.map low
    ((txCLE 3).toContinuousLinearMap.comp ((0 : V 4 →L[ℝ] ℝ).prod (spCLM 3)))
    (fun _ _ h => Reads.zero.ktx h.ksp)

theorem Veil.scrub (v : Veil w f g) (hw : 0 ≤ w) (hf : Good w k f) :
    Veil w f (Booth.Crystal.scrub g) := by
  have e (y) : low y = shiftT (-(y 0)) y := by simp [low, shiftT]
  have hl {x} (hx : x ∈ extAF w) : low x ∈ extAF w := e _ ▸ shift_mem hx _
  intro x hx
  have t := v.polish hw hf
  have a := (t _ (hl hx)).comp draws_low
  have b := (t _ (parity_mem (hl hx))).comp (f := fun y => parity (low y))
    (draws_low.map parity inversion.mulVecLin.toContinuousLinearMap (fun _ _ h => parity_reads h))
  have b' := b.map (turnBack k) (k.pullL inversion).toContinuousLinearMap
    (fun _ _ h => turnBack_reads h)
  apply ((DrawsAt.const half_reads).smul (a.add b')).congr
  filter_upwards [extAF_mem hw hx] with y hy
  have n := (good_iff.mp hf).2
  rw [← (n _ (parity_mem (hl hy))).2.2, parity_parity, half_double, e, (n _ hy).1]

/-- Reconstruction, with exact symmetries. -/
def raw (s : ℝ) (u : V 4 → k.R) : V 4 → k.R := scrub (realizeRaw s u)

omit [AxK.Theory] [AFTheory] [Zoom] in
theorem raw_clean [FilterTheory] (s : ℝ) (u : V 4 → k.R) : Clean (raw s u) :=
  scrub_clean (realizeRaw_spec s u).1

theorem veil_raw [FilterTheory] (hw : 0 ≤ w) (hf : Good w k f)
    (h : ModelsOn f g (extAF w)) : Veil w f (raw (stepR (w+1)) g) := by
  have hu (x) (hx : x ∈ extAF w) : disc w x ⊆ extAF w ∧ Hol f (disc w x) := by
    obtain ⟨s, hs, hx'⟩ := exists_cost hw hx
    have d : disc w x ⊆ discAF w x := by
      rw [discAF_eq hx']
      exact fun _ h => High.mono h (sub_le_self _ hs)
    exact ⟨d.trans (discAF_subset hw hx), (hf.reg.hol x hx).mono d⟩
  obtain ⟨m, t⟩ := h.realizedOn hu (by rw [max_eq_left hw]; exact lt_add_one _)
    (.of_forall (stepR_pos (w+1))) ⟨.rfl, .rfl⟩
  exact Veil.scrub (fun x hx => m.drawsAt t (extAF_mem hw hx)) hw hf

theorem exists_clean [FilterTheory] (hw : 0 ≤ w) (hf : Good w k f) :
    ∃ g : Hy (V 4 → k.R), Ev (Clean g) ∧ Veil w f g := by
  obtain ⟨u, h⟩ := hf.reg.lifts
  exact ⟨_, .of_forall (raw_clean _ _), veil_raw hw hf h⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth.Crystal
