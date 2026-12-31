module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Tests
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar.Kit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Glider.PolarAurora
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory

/-!
# Coefficients over the geometry
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## Prices for the payment calculation
-/

section
open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

/-- Uniform relative accuracy for payment estimates. -/
abbrev acuity (c : Chance) := c.ω * 1e-11

theorem gleam_pos (c : Chance) : 0 < c.gleamFee := by xpay c.y.pos []

theorem acuity_pos (c : Chance) : 0 < acuity c := by xpay c.y.pos []

theorem eta_pos (c : Chance) : 0 < c.η := by xpay c.y.pos []

theorem omega_pos (c : Chance) : 0 < c.ω := by xpay c.y.pos []

end

/-!
## Twins

At an emitting cell we have two seeds, with the same elementary
payment rank. Cubic and quartic velocity moments provide another,
weak rank: this is for the two polarizations. Here we verify the
nondegeneracy of those moments for the layout.
-/

section

open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

section
variable (f : Gateway) (τ : f.Txn)

def mass (i : f.Leg) : K :=
  f.size τ * K.real (f.weight i)

def tilt (i : f.Leg) : K :=
  f.stretch τ * (K.real (f.vel i) + f.shift τ)

def moment (n : ℕ) : K := ∑ i, mass f τ i * tilt f τ i ^ n

abbrev third : K := moment f τ 3
abbrev fourth : K := moment f τ 4

def ratio : K := fourth f τ / third f τ

private def coeff (n : ℕ) : K :=
  K.real (∑ i, f.weight i * f.vel i ^ n)

end

namespace Moment

variable {f : Gateway} (w : f.Won) (τ : f.Txn)

include w

theorem lifts (n) : Lifts (fun t => moment f t n) :=
  LiftsOn.sum (f := fun i t => mass f t i * tilt f t i ^ n) fun _ _ =>
    (w.portable.size.mul (.const _)).mul
      ((w.portable.stretch.mul ((LiftsOn.const _).add w.portable.shift)).pow _)

theorem mass_cost (i) : ExactPrice 0 (mass f τ i) := by
  simpa only [mass, add_zero] using
    (w.seed.size τ).mul (ExactPrice.real (w.seed.physical.nonzero i))

theorem tilt_cost (i) : Price 0 (tilt f τ i) :=
  ((w.seed.stretch τ).price.mul ((Price.real _).add (w.seed.shift τ))).mono (by simp)

theorem cost (n) : Price 0 (moment f τ n) :=
  Price.sum fun i _ => ((mass_cost w τ i).price.mul ((tilt_cost w τ i).pow n)).mono (by simp)

private theorem z : coeff f 0 = 0 ∧ coeff f 1 = 0 ∧ coeff f 2 = 0 := by
  simp only [coeff, pow_zero, pow_one, mul_one, w.seed.physical.mass, w.seed.physical.first,
    w.seed.physical.second, map_zero, true_and]

private theorem cube : third f τ = f.size τ * f.stretch τ ^ 3 * coeff f 3 := by
  let r := f.shift τ
  have eq : coeff f 3 =
      coeff f 3 + 3*r * coeff f 2 + 3*r^2 * coeff f 1 + r^3 * coeff f 0 := by
    obtain ⟨a,b,c⟩ := z w
    simp [a,b,c]
  rw [eq]
  simp only [coeff, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mass, tilt, r, map_mul, map_pow]
  ring

private theorem quart :
    fourth f τ = f.size τ * f.stretch τ ^ 4 *
      (coeff f 4 + 4*f.shift τ * coeff f 3) := by
  let r := f.shift τ
  have eq : coeff f 4 + 4*f.shift τ * coeff f 3 =
      coeff f 4 + 4*r * coeff f 3 + 6*r^2 * coeff f 2 + 4*r^3 * coeff f 1 + r^4 * coeff f 0 := by
    obtain ⟨a,b,c⟩ := z w
    simp [r,a,b,c]
  rw [eq]
  simp only [coeff, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mass, tilt, r, map_mul, map_pow]
  ring

private theorem nonzero : ExactPrice 0 (coeff f 3) :=
  ExactPrice.real w.seed.cubic

theorem third_cost : ExactPrice 0 (third f τ) := by
  rw [cube w]
  simpa only [mul_zero, add_zero] using
    ((w.seed.size τ).mul ((w.seed.stretch τ).pow 3)).mul (nonzero w)

private theorem ratio_eq :
    ratio f τ = f.stretch τ * (coeff f 4 / coeff f 3 + 4*f.shift τ) := by
  rw [ratio, div_eq_iff (third_cost w τ).low.ne_zero, cube w, quart w]
  have k := div_mul_cancel₀ (coeff f 4) (nonzero w).low.ne_zero
  linear_combination -(f.size τ * f.stretch τ ^ 4) * k

theorem ratio_gap (a : f.Cell) :
    Low 0 (ratio f (.inr (a,true)) - ratio f (.inr (a,false))) := by
  obtain ⟨_,e,h⟩ := w.seed.twins a
  rw [ratio_eq w, ratio_eq w, e, ← mul_sub, add_sub_add_left_eq_sub, ← mul_sub]
  have four : Low 0 (4 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (4 : ℝ) ≠ 0)).low
  simpa only [add_zero] using (w.seed.stretch (.inr (a,false))).low.mul (four.mul h)

theorem ratio_cost : Price 0 (ratio f τ) :=
  ((cost w τ 4).div (third_cost w τ).low).mono (by simp)

end Moment
end

/-!
## Twin-seeded row inversion

Around each cell of a carrier emitter the two transactions have
independent launch amplitudes. The leading polarization pair
will have, after common scale factors, one column per transaction;
column entries proportional to the fourth and third planar moments
respectively. Invert this matrix for the launches.
-/

section
open ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

structure Stereo (f : Gateway) where
  gain : f.Emit → KC
  tone : f.Cell → Fin 2 → KC

namespace Stereo
variable {f : Gateway} (s : Stereo f)

/-- Ratio of fourth to third moment. -/
def slope (f : Gateway) (x : f.Emit) : KC := ratio f (.inr x)

def twin (f : Gateway) (x : f.Emit) : f.Emit := (x.1, !x.2)

/-- Column of response, stripped of common factors and row scalings. -/
def column (x : f.Emit) (i : Fin 2) : KC :=
  s.gain x * (s.tone x.1 i * if i = 0 then slope f x else 1)

/-- Inverse row, to inject a specified response (times cash). -/
def row (cash : KC) (x : f.Emit) (i : Fin 2) : KC :=
  cash / ((s.gain x * (slope f x - slope f (twin f x))) * s.tone x.1 i) *
    (if i = 0 then 1 else -slope f (twin f x))

structure Ready (p : ℝ) : Prop where
  gain (x) : Low p (s.gain x)
  tone (a i) : Low p (s.tone a i)
  gain_lift : Lifts s.gain
  tone_lift : Lifts s.tone

variable (w : f.Won)
include w

theorem gap (x : f.Emit) : Low 0 (slope f x - slope f (twin f x)) := by
  rw [slope, slope, ← KC.ofK_sub]
  obtain ⟨a, _|_⟩ := x
  · rw [← neg_sub]
    exact (Moment.ratio_gap w a).neg.ofK
  · exact (Moment.ratio_gap w a).ofK

theorem slope_lift : Lifts (slope f) :=
  let hr : Lifts (ratio f) :=
    (Moment.lifts w 4).div (Moment.lifts w 3) fun t _ =>
      (Moment.third_cost w t).low.ne_zero
  (LiftsOn.id.inr.post hr).ofK

variable {p : ℝ} (h : s.Ready p)
include h

theorem row_lift (cash : KC) : Lifts (s.row cash) := by
  have t : Lifts (twin f) :=
    LiftsOn.id.fst.pair (LiftsOn.id.snd.standard (!·))
  have st := t.post (slope_lift w)
  refine LiftsOn.pi fun i =>
    ((LiftsOn.const cash).div
      ((h.gain_lift.mul ((slope_lift w).sub st)).mul
        ((LiftsOn.id.fst.post h.tone_lift).apply i))
      (fun x _ => (((h.gain x).mul (gap w x)).mul (h.tone x.1 i)).ne_zero)).mul ?_
  by_cases e : i = 0
  · simp only [ite_eq_left e]
    exact .const _
  · simp only [ite_eq_right e]
    exact st.neg

theorem cost {cash : KC} (hc : Price (2*p) cash) :
    Price 0 (s.row cash) := by
  intro x i
  refine ((hc.div (((h.gain x).mul (gap w x)).mul (h.tone x.1 i))).mul (q := 0) ?_).mono (by ring_nf; exact le_rfl)
  split
  · exact Price.one
  · exact (Moment.ratio_cost w _).ofK.neg

theorem single (cash : KC) (x : f.Emit) (o : Fin 2 → KC) :
    (s.gain x * (s.row cash x ⬝ᵥ o)) * (slope f x - slope f (twin f x)) =
      cash * (o 0 / s.tone x.1 0 - slope f (twin f x) * (o 1 / s.tone x.1 1)) := by
  have n := (h.gain x).ne_zero
  have d := (gap w x).ne_zero
  rw [dotProduct, Fin.sum_univ_two, row, row, ite_eq_left rfl, ite_eq_right (by decide)]
  field_simp
  ring

theorem stereo (cash : KC) (a : f.Cell) (o : Fin 2 → KC) (i : Fin 2) :
    s.column (a,true) i * (s.row cash (a,true) ⬝ᵥ o) +
      s.column (a,false) i * (s.row cash (a,false) ⬝ᵥ o) =
      cash * o i := by
  have t := single s w h cash (a,true) o
  have r := single s w h cash (a,false) o
  simp only [twin, Bool.not_true, Bool.not_false] at t r
  simp only [column]
  have gap' : slope f (a,true) - slope f (a,false) ≠ 0 :=
    (gap w (a,true)).ne_zero
  apply mul_left_cancel₀ gap'
  have tone := div_mul_cancel₀ (o i) (h.tone a i).ne_zero
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    linear_combination
      s.tone a 0 * (slope f (a,true) * t - slope f (a,false) * r)
      + cash * (slope f (a,true) - slope f (a,false)) * tone
  · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
    linear_combination
      s.tone a 1 * (t - r)
      + cash * (slope f (a,true) - slope f (a,false)) * tone

end Stereo
end

/-!
## Paid parcel

Here we establish the premise for pole cancellation in a layout,
given a balance bound on total momentum.
-/

section

open ZoomCalc Matrix RoadRates Geo

variable [Request] [Design] [Forecast] [Zoom]

section
variable (f : Gateway) (τ : f.Txn)

/-- Hard frequency parcel; signed plus. -/
structure Parcel (u : Geo.Vec K) (p : f.Leg → Geo.Vec K) : Prop where
  cross : f.Cross τ (tailXY u)
  bridge (i) : p i =
    f.c.brass⁻¹ • (f.arrow (τ,i)).chirp.momentum f.c u
  ray (i) : Ray (f.c.ω * 0.13) (f.c.b.gPocket u) (p i)
  total : Price (5 * f.c.dWidth) (∑ i, p i)

end

namespace Parcel
variable {f : Gateway} {τ : f.Txn} {u : Geo.Vec K} {p : f.Leg → Geo.Vec K}
variable (v : Parcel f τ u p)
include v

theorem leg (i) :
    refC (f.c.b.gPocket u) (p i) = cv (f.leg τ u i) := by
  rw [v.bridge, Gateway.leg, refC, Pole.inFrame]
  change cm (Geo.frame _ _)ᵀ *ᵥ _ = _
  rw [mv_cm, mulVec_smul]

omit v in
private theorem mom (j) :
    Pole.moment (fun i => mass f τ i) (fun i => tilt f τ i) j =
      (↑(moment f τ j) : KC) := by
  let ι := algebraMap K KC
  change ∑ i, ι (mass f τ i) * ι (tilt f τ i) ^ j = ι (∑ i, _)
  simp only [map_sum, map_mul, map_pow]

omit [Request] [Design] [Forecast] v in
private theorem sum_cv {ι : Type} [Fintype ι] (x : ι → Geo.Vec K) :
    ∑ i, cv (x i) = cv (∑ i, x i) := by
  funext j
  rw [Finset.sum_apply]
  change _ = algebraMap K KC ((∑ i, x i) j)
  rw [Finset.sum_apply, map_sum]
  rfl

variable [MeridianTheory]

theorem paid (won : f.Won) (h : Lens (f.c.b.gPocket u)) :
    Pole.Paid (acuity f.c) f.c.dWidth f.c.dSlope
      (fun i => cv ((f.c.b.gPocket u)⁻¹ *ᵥ p i)) (frameC (f.c.b.gPocket u))
      (third f τ) (fourth f τ) := by
  have planar := (won.exchange v.cross).planar u rfl
  rw [third, fourth, ← mom, ← mom]
  refine Pole.Matches.paid (p := refC _ ∘ p) ⟨?_, ?_, (ExactPrice.mon _).ofK,
    fun i => (Moment.mass_cost won τ i).ofK,
    fun i => (Moment.tilt_cost won τ i).ofK,
    ?_, ?_, ?_, fun i => (v.ray i).cone_frame h, ?_, ?_⟩
  · xpay f.c.y.pos []
  · xpay f.c.y.pos []
  · intro i
    rw [Function.comp_apply, v.leg]
    change Price _ ((f.leg τ u i 1 : KC) - (mass f τ i : KC))
    rw [← KC.ofK_sub]
    exact (planar i).longitudinal.ofK.mono (by xpay f.c.y.pos [])
  · intro i
    rw [Function.comp_apply, v.leg]
    change Price _ (((f.leg τ u i 3 : KC) / (f.leg τ u i 1 : KC)) / _ - (tilt f τ i : KC))
    rw [← KC.ofK_div, ← KC.ofK_div, ← KC.ofK_sub]
    exact (planar i).slope.ofK.mono (by xpay f.c.y.pos [])
  · intro i
    rw [Function.comp_apply, v.leg]
    change KC.ofK _ = _
    rw [(planar i).axial, KC.ofK_zero]
  · intro i
    rw [← mv_cm, h.basis.raise]
    rfl
  · simp only [Function.comp_apply, refC, Pole.inFrame]
    rw [← mulVec_sum, sum_cv]
    have a : Price (5 * f.c.dWidth) (cv (∑ i, p i)) := fun i => (v.total i).ofK
    exact ((show Price 0 (frameC (f.c.b.gPocket u))ᵀ from fun i j => h.frame_cost j i).mulVec a).mono
      (zero_add _).ge

/-- Improved radial velocity at a paying point. -/
theorem radial (won : f.Won) (h : Lens (f.c.b.gPocket u))
    (i) :
    Price f.c.dWidth (((f.c.b.gPocket u)⁻¹ *ᵥ p i) 2) := by
  obtain ⟨L,t,w,e⟩ := v.paid won h
  let F := frameC (f.c.b.gPocket u)
  let a := ((f.c.b.gPocket u)⁻¹ *ᵥ p i) 2
  change Price _ a
  suffices Price f.c.dWidth (a : KC) by zprice [this]
  have ez : (F *ᵥ Pi.single 0 1) 2 = 0 := by
    rw [mulVec, dotProduct_single, mul_one]
    change KC.ofK _ = _
    rw [(h.ok true).tangent 0 (by decide), KC.ofK_zero]
  have p := h.frame_cost.mulVec
    (Pole.Paid.price_step (by xpay f.c.y.pos []) (w.small i)).2
  have p2 := p.apply 2
  rw [mulVec_sub, Pi.sub_apply, ez, sub_zero] at p2
  rw [show (a : KC) = _ from congrFun (e i) 2, Pi.smul_apply, smul_eq_mul]
  exact ((w.mass i).price.neg.mul p2).mono (by simp)

end Parcel
end

/-!
## Glider polarization at the halo

At a station, a circular polarization has a cubic glint detected
against either the ideal target (glider covector times the charge)
or the actual one. See `Polar.Tests` for the pole calculation itself.
-/

section
open ZoomCalc Geo Matrix Glider

variable [Zoom]

/-- Cubic glint in pocket coordinates. -/
def twinkle (g : Geo.Mat K) (k : Geo.Vec K) (e : Pole.M) : KC :=
  Pole.glint (refC g k) (Pole.read (frameC g) e)

section
variable {ε : ℝ} {g : Geo.Mat K} {k : Geo.Vec K} {e : Pole.M}

theorem low_of_pos {x : K} (h : T.Glide.Pos ε x) : Low ε x := by zprice [h.inv, h.pos.ne']

omit [Zoom] in
theorem shift_low {A : Type} [Prices A] [AddCommGroup A] [PriceGroup A]
    {a b : A} (h : Low ε a) (g : High ε (b - a)) : Low ε b :=
  add_sub_cancel a b ▸ h.add g

private theorem shade (h : Light e) : e *ᵥ (frameC g).col 2 = 0 := by
  change e *ᵥ cv ((Geo.frame g true).col 2) = _
  have l : cv (Pi.single 1 1) = Pi.single 1 1 := by
    funext i
    by_cases hi : i = 1 <;> simp [cv, hi]
  rw [frame_axial, cv_smul, mulVec_smul, l]
  have z : e *ᵥ Pi.single 1 1 = 0 := by
    funext i
    rw [mulVec, dotProduct_single, mul_one, h.symm.apply 1 i, h.axial]
    rfl
  rw [z, smul_zero]

variable [MeridianTheory]

theorem Sight.perturb (s : Sight ε g k) (f : Lens g) {η k'}
    (gap : 2*ε < η) (h : Couple η (-ε) k' k) : Sight ε g k' where
  pos := s.pos
  price := h.left
  meridian := shift_low s.meridian
    ((h.dotProduct (Couple.refl (f.ray_cost true))).err.high (by price [gap]))
  axial := shift_low s.axial ((h.apply 1).err.high (by price [gap]))

theorem twinkle_shift (s : Sight ε g k) (f : Lens g) {η k'}
    (gap : 2*ε < η) (h : Couple η (-ε) k' k) (he : Price (-ε) e) :
    Couple η (-16*ε) (twinkle g k' e) (twinkle g k e) :=
  let b := (s.perturb f gap h).both s (.refl f.frame_cost) h
  (b.inv.neg.mul (b.run3 (.refl (Pole.price_read f.frame_cost he)))).mono (by price [])

theorem twinkle_price (s : Sight ε g k) (f : Lens g) (he : Price (-ε) e) :
    Price (-14*ε) (twinkle g k e) :=
  ((s.signal f).toOK.bright (Pole.price_read f.frame_cost he)).mono (by price [])

end

variable [Request] [Design] [Forecast] {c : Chance} {u : KV 4} {a : K} {e : Pole.M}
local notation "ε" => c.gleamFee
local notation "g" => c.b.gPocket u
local notation "A" => c.apex u

theorem sight_apex (h : Apex c u) (ha : ExactPrice 0 a) : Sight ε g (a • A) where
  pos := gleam_pos c
  price := (ha.price.smul h.price).mono (zero_add _).ge
  meridian := by
    rw [smul_dotProduct]
    exact (ha.low.mul (h.meridian true)).mono (zero_add _).le
  axial := (ha.low.mul h.axis).mono (zero_add _).le

variable [MeridianTheory]

theorem glance (f : Lens g) (h : Apex c u) (ha : ExactPrice 0 a) (pol : Polarized c u e) :
    Pole.Glance (refC g (a • A)) (Pole.read (frameC g) e) := by
  refine f.basis.glance ((sight_apex h ha).signal f).low.ne_zero ?_
    pol.light.symm (shade pol.light) ?_ pol.trace pol.null
  · rw [mv_cm, dot_cv, mulVec_smul, smul_dotProduct, dotProduct_smul, h.null, smul_zero, smul_zero,
      KC.ofK_zero]
  · have e₀ : e *ᵥ cv (g⁻¹ *ᵥ A) = 0 := pol.transverse
    rw [mv_cm, mulVec_smul, cv_smul, mulVec_smul, e₀, smul_zero]

theorem twinkle_apex_low (f : Lens g) (h : Apex c u) (ha : ExactPrice 0 a)
    (pol : Polarized c u e) (pe : Price (-ε) e) :
    Low (80*ε) (twinkle g (a • A) e) :=
  f.basis.low (glance f h ha pol) ((sight_apex h ha).signal f)
    f.frame_cost pe (fun hz => low_of_pos pol.positive hz.re)

/-- Sight and glint for a focused target. -/
theorem twinkle_near (f : Lens g) (h : Apex c u) (ha : ExactPrice 0 a)
    {k} (near : Couple (acuity c) (-ε) k (a • A)) :
    Sight ε g k ∧
    ∀ ⦃e⦄, Polarized c u e → Price (-ε) e → Low (80*ε) (twinkle g k e) := by
  have s := sight_apex h ha
  have gap : 2*ε < acuity c := by xpay c.y.pos []
  refine ⟨s.perturb f gap near, fun _ pol pe => ?_⟩
  exact shift_low (twinkle_apex_low f h ha pol pe)
    ((twinkle_shift s f gap near pe).err.high (by xpay c.y.pos []))

end

/-!
## Liftability of pole coefficients
-/

section
open ZoomCalc

variable [Zoom] {X Y : Type} [Reps X Y] {s : Set X}

namespace Pole
variable {k : X → V} {e : X → M}

private theorem half {f : X → KC} (h : LiftsOn f s) : LiftsOn (fun x => f x / 2) s :=
  h.div (.const _) (by intros; norm_num)

variable (h : LiftsOn k s) (nz : ∀ x ∈ s, k x 0 ≠ 0)
include h nz

theorem lift_glint (f : LiftsOn e s) : LiftsOn (fun x => glint (k x) (e x)) s :=
  let i := (h.apply 0).inv nz
  let a := (h.apply 3).div (h.apply 0) nz
  let b := half ((h.apply 1).div (h.apply 0) nz)
  let p₁ := ((f.entry 0 3).add (f.entry 3 0)).neg
  let p₂ := (f.entry 3 3).add (half ((f.entry 0 1).add (f.entry 1 0)))
  let p₃ := (half ((f.entry 1 3).add (f.entry 3 1))).neg
  let c₀ := f.entry 0 0
  let c₁ := p₁.add (a.mul c₀)
  let c₂ := (p₂.add (a.mul c₁)).sub (b.mul c₀)
  let c₃ := (p₃.add (a.mul c₂)).sub (b.mul c₁)
  i.neg.mul c₃

theorem lift_major : LiftsOn (fun x => major (k x)) s :=
  ((h.apply 0).inv nz).mul ((h.apply 2).div (h.apply 0) nz)

theorem lift_minor : LiftsOn (fun x => minor (k x)) s :=
  let i := (h.apply 0).inv nz
  let a := (h.apply 3).div (h.apply 0) nz
  let b := (h.apply 1).div (h.apply 0) nz
  let z := ((h.apply 2).div (h.apply 0) nz).pow 2
  let d := (z.add (a.pow 2)).sub ((LiftsOn.const 2).mul b)
  i.neg.mul ((half z).sub (d.div (.const 4) (by intros; norm_num)))

end Pole

open scoped Matrix

theorem lift_cv {v : X → Geo.Vec K} (h : LiftsOn v s) :
    LiftsOn (fun x => cv (v x)) s :=
  .pi fun i => (h.apply i).ofK

theorem lift_cm {u : X → Geo.Mat K} (h : LiftsOn u s) :
    LiftsOn (fun x => cm (u x)) s :=
  .matrix fun i j => (h.entry i j).ofK

theorem lift_transpose {u : X → Pole.M} (h : LiftsOn u s) :
    LiftsOn (fun x => (u x)ᵀ) s :=
  .matrix fun i j => h.entry j i

variable {g : X → Geo.Mat K} {k : X → Geo.Vec K}

theorem lift_refC (hf : LiftsOn (fun x => frameC (g x)) s) (hk : LiftsOn k s) :
    LiftsOn (fun x => refC (g x) (k x)) s :=
  (lift_transpose hf).mulVec (lift_cv hk)

theorem lift_twinkle {e : X → Pole.M}
    (hf : LiftsOn (fun x => frameC (g x)) s) (hk : LiftsOn k s)
    (nz : ∀ x ∈ s, refC (g x) (k x) 0 ≠ 0)
    (he : LiftsOn e s) :
    LiftsOn (fun x => twinkle (g x) (k x) (e x)) s :=
  Pole.lift_glint (lift_refC hf hk) nz (((lift_transpose hf).matMul he).matMul hf)

end

/-!
## Gaussian arithmetic

At a glider station use the normalized transverse coordinate
`σ = (x - xSlot)/(a penScale)`. This file collects pointwise
identities useful for the profiles in `Polar.Kit`. We write `gauss w σ`
for the Gaussian of complex width w.
-/

section
open ZoomCalc
open scoped ComplexConjugate

variable [Zoom] {x y : K} {w z : KC} {p : ℝ}

def gauss (w : KC) (σ : K) : KC :=
  KC.exp (-w * σ^2)

theorem exp_le_one (hx : x ≤ 0) : K.exp x ≤ 1 :=
  (K.exp_le_exp .zero hx).trans_eq K.exp_zero

theorem exp_price (hx : x ≤ 0) : Price 0 (K.exp x) :=
  Price.one.of_le (K.exp_nonneg (.of_nonpos hx)) (exp_le_one hx)

private theorem contract (hx : x ≤ 0) (h : y ≤ x) :
    K.exp x - K.exp y ≤ x - y := by
  have diff := ExpOK.of_nonpos (sub_nonpos.mpr h)
  have b := ExpOK.of_nonpos hx
  calc
    _ = K.exp x * (1 - K.exp (y - x)) := by
      rw [mul_sub, mul_one, ← K.exp_add b diff, add_sub_cancel]
    _ ≤ 1 * (x - y) :=
      mul_le_mul_of_nonneg_left (by rw [sub_le_comm]; convert K.add_one_le_exp diff using 1; abel)
          (K.exp_nonneg b)
        |>.trans (mul_le_mul_of_nonneg_right (exp_le_one hx) (sub_nonneg.mpr h))
    _ = _ := one_mul _

theorem exp_diff (hx : x ≤ 0) (hy : y ≤ 0) (h : Price p (x - y)) :
    Price p (K.exp x - K.exp y) := by
  rcases le_total y x with g|g
  · exact h.of_le (sub_nonneg.mpr (K.exp_le_exp (.of_nonpos hx) g)) (contract hx g)
  · exact (h.sub_symm.of_le (sub_nonneg.mpr (K.exp_le_exp (.of_nonpos hy) g))
      (contract hy g)).sub_symm

theorem cexp_compare (hw : w.re ≤ 0) (hz : z.re ≤ 0) (h : Price p (w - z)) :
    Couple p 0 w.exp z.exp := by
  have hr := exp_diff hw hz ((KC.sub_re ..) ▸ h.re)
  have hi : Price p (w.im - z.im) := (KC.sub_im ..) ▸ h.im
  have a : Couple p 0 w.re.exp z.re.exp :=
    ⟨exp_price hw, exp_price hz, (zero_add p).symm ▸ hr⟩
  have b : Couple p 0 (KC.phase w.im) (KC.phase z.im) :=
    ⟨.phase _, .phase _, (zero_add p).symm ▸ hi.phase_sub⟩
  exact (a.ofK.mul b).mono (zero_add _).ge

theorem gauss_ofK (x σ : K) :
    gauss (x : KC) σ = KC.ofK (K.exp (-x * σ^2)) := by
  rw [gauss, ← KC.exp_ofK, KC.ofK_mul, KC.ofK_neg, KC.ofK_pow]

theorem gauss_re (w : KC) (σ : K) :
    (-w * σ^2).re = -w.re * σ^2 := by
  rw [← KC.ofK_pow, KC.mul_re, KC.ofK_im, mul_zero, sub_zero, KC.ofK_re, KC.neg_re]

theorem gauss_neg (hw : 0 ≤ w.re) (σ : K) : (-w * σ^2).re ≤ 0 := by
  rw [gauss_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) (sq_nonneg _)

theorem gauss_price (hw : 0 ≤ w.re) (σ : K) : Price 0 (gauss w σ) :=
  ((exp_price (gauss_neg hw σ)).ofK.mul (.phase _)).mono (zero_add _).ge

theorem gauss_compare (hw : 0 ≤ w.re) (hz : 0 ≤ z.re)
    (h : Price p (w - z)) {σ : K} (hσ : Price 0 σ) :
    Couple p 0 (gauss w σ) (gauss z σ) := by
  refine cexp_compare (gauss_neg hw σ) (gauss_neg hz σ) ?_
  rw [← sub_mul, ← neg_sub']
  exact (h.neg.mul (hσ.ofK.pow 2)).mono (by simp)

theorem gauss_support_real (hx : 0 ≤ x) (l : Low 0 x) {σ : K}
    (nz : K.exp (-x * σ^2) ≠ 0) : Price 0 σ := by
  have b := ExpOK.of_nonpos
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (sq_nonneg σ))
  have h := Price.log (K.exp (-x * σ^2))
  rw [K.log_exp b (lt_of_le_of_ne (K.exp_nonneg b) (Ne.symm nz))] at h
  zprice [h, l]

theorem gauss_support (hw : 0 ≤ w.re) (l : Low 0 w.re) {σ : K}
    (nz : gauss w σ ≠ 0) : Price 0 σ := by
  refine gauss_support_real hw l (fun h => nz ?_)
  rw [gauss, KC.exp, gauss_re, h, KC.ofK_zero, zero_mul]

theorem gauss_zero (σ : K) : gauss 0 σ = 1 := by simp [gauss]

theorem gauss_add (hw : 0 ≤ w.re) (hz : 0 ≤ z.re) (σ : K) :
    gauss (w + z) σ = gauss w σ * gauss z σ := by
  rw [gauss, neg_add, add_mul]
  exact KC.exp_add (.of_nonpos (gauss_neg hw σ)) (.of_nonpos (gauss_neg hz σ))

theorem add_conj (w : KC) : w + conj w = KC.ofK (2 * w.re) := by
  ext <;> simp [two_mul]

theorem gauss_conj (w : KC) (σ : K) : gauss (conj w) σ = conj (gauss w σ) := by
  simp [gauss]

theorem gauss_square (hw : 0 ≤ w.re) (σ : K) :
    gauss w σ * conj (gauss w σ) = KC.ofK (K.exp (-(2 * w.re) * σ^2)) := by
  have hz : 0 ≤ (conj w).re := by simpa using hw
  rw [← gauss_conj, ← gauss_add hw hz, add_conj, gauss_ofK]

theorem gauss_sum {ι : Type*} {s : Finset ι} {f : ι → KC}
    (h : ∀ i ∈ s, 0 ≤ (f i).re) (σ : K) :
    gauss (∑ i ∈ s, f i) σ = ∏ i ∈ s, gauss (f i) σ := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, gauss_zero]
  | insert i s hi ih =>
    have p := h i (Finset.mem_insert_self ..)
    have l j (hj : j ∈ s) := h j (Finset.mem_insert_of_mem hj)
    have b : 0 ≤ (∑ i ∈ s, f i).re := by rw [KC.re_sum]; exact Finset.sum_nonneg l
    rw [Finset.sum_insert hi, Finset.prod_insert hi, gauss_add p b, ih l]

theorem gauss_nsmul (hw : 0 ≤ w.re) (n : ℕ) (σ : K) :
    gauss (n • w) σ = gauss w σ ^ n := by
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using
    gauss_sum (s := Finset.range n) (f := fun _ => w) (fun _ _ => hw) σ

end

/-!
## Freezing a glider Profile

On a transaction meeting place, angle y is in a small footprint
(up to deck). The glider wave may there be approximated by the
glint model frozen at one angle without changing the across coordinate.
-/

open ZoomCalc Glider

variable [Zoom]

theorem Couple.freeze [ArcTheory]
    {A B : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {f : A → B} {r p q η : ℝ} {x y : A} (a : Hol f (disc r y))
    (b : ∀ z ∈ disc r y, Price p (f z))
    (near : Price q (x - y)) (room : r < q ∧ r + η ≤ q) :
    Couple η p (f x) (f y) :=
  let h := mem_disc.mpr (near.high room.1)
  ⟨b x h, b y mem_disc_self,
    (a.price_sub_disc b h mem_disc_self near).mono (by linarith only [room.2])⟩

/-- Width of a Gaussian with damping, detected even after
standard part. -/
structure Gold (w : KC) : Prop where
  limited : Limited w
  pos : 0 < w.re
  bright : Bright w.re

namespace Gold
variable {w z : KC}

theorem add (h : Gold w) (g : Gold z) : Gold (w+z) where
  limited := h.limited.add g.limited
  pos := by rw [KC.add_re]; exact add_pos h.pos g.pos
  bright := by
    rw [KC.add_re]
    obtain ⟨_,a,n⟩ := h.bright.shadow
    obtain ⟨_,b,_⟩ := g.bright.shadow
    exact .of_shadow (a.add b) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne' (a.nonneg h.pos.le) n) (b.nonneg g.pos.le)).ne'

theorem pos_nsmul (h : Gold w) {n : ℕ} (p : 0 < n) : Gold (n • w) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  clear p
  induction n with
  | zero => simpa using h
  | succ n ih => rw [succ_nsmul]; exact ih.add h

theorem sum {ι : Type*} {s : Finset ι} {f : ι → KC} (ne : s.Nonempty)
    (h : ∀ i ∈ s, Gold (f i)) : Gold (∑ i ∈ s, f i) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton i => simpa using h i (Finset.mem_singleton_self i)
  | cons i s hi ne ih =>
    rw [Finset.sum_cons]
    exact (h i (Finset.mem_cons_self ..)).add (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

end Gold

variable [Request] [Design] [Forecast] {f : Gateway}

def dye (q : Book f) (j : f.Glider) (y : K) : KC := f.charge j * q.rate j.1 y

variable {q : Book f} {j : f.Glider}

/-- Gaussian factor in a glint at angle y. -/
def streak (q : Book f) (j : f.Glider) (y x : K) : KC :=
  gauss (dye q j y) (f.across j.1 x)

theorem dye_re (q : Book f) (j : f.Glider) (y : K) :
    (dye q j y).re = f.charge j * (q.rate j.1 y).re := by simp [dye]

variable (g : Geometry f) (h : q.Pilot)
include g h

theorem dye_pos (j : f.Glider) (y) : 0 < (dye q j y).re := by
  rw [dye_re]
  exact mul_pos (g.positive _) ((h.prism _).good y).1

theorem dye_gold (j : f.Glider) (y) : Gold (dye q j y) where
  limited :=
    let ⟨_,s⟩ := (g.clear_single j).1.1
    s.ofK.limited.mul ((h.prism _).limited _)
  pos := dye_pos g h j y
  bright := by
    rw [dye_re]
    exact (g.clear_single j).1.mul ((h.prism _).good _).2

theorem dye_gap {k} (ne : j ≠ k) (same : j.1 = k.1) (y) :
    Bright ((dye q j y).re - (dye q k y).re) := by
  rw [dye_re, dye_re, same, ← sub_mul]
  exact (g.charge_gap ne same).mul ((h.prism _).good _).2

theorem dye_lift : Lifts (Function.uncurry (dye q)) :=
  (LiftsOn.id.fst.post g.charges).ofK.mul
    ((LiftsOn.id.fst.fst.pair LiftsOn.id.snd).post h.lift_rate)

theorem streak_price (j : f.Glider) (y x) : Price 0 (streak q j y x) :=
  gauss_price (dye_pos g h j y).le _

local notation "ε" => f.c.gleamFee
local notation "a" => acuity f.c

theorem streak_wave (j : f.Glider) (y x) :
    Couple a (-ε) (q.wave j (x,y)) (streak q j y x • q.pol j y) := by
  have b := (h.column j).approximation (x,y)
  have e : q.glint j (x,y) = streak q j y x • q.pol j y := by
    simp only [Book.glint, streak, gauss, dye, neg_mul]
  rw [Pi.sub_apply, e] at b
  exact Couple.of_right (((streak_price g h j y x).smul ((h.column j).price y)).mono (zero_add _).ge)
    (b.mono (by xpay f.c.y.pos [])) (acuity_pos _).le

theorem wave_price (j : f.Glider) : Price (-ε) (q.wave j) :=
  fun _ => (streak_wave g h ..).left

variable [ArcTheory]

theorem frozen_wave {x y y' d : K} (deck : f.c.DeckY d)
    (near : Price (f.c.ω * 0.1) (y - (y' + d)))
    (across : Price 0 (f.across j.1 x)) :
    Couple a (-ε) (q.wave j (x,y)) (streak q j y' x • q.pol j y') := by
  have room : ε < f.c.ω * 0.1 ∧ ε + a ≤ f.c.ω * 0.1 := by xpay f.c.y.pos []
  have w := h.prism j.1
  have rate := Couple.freeze (w.wide.hol _) (fun z _ => (w.limited z).price) near room
  rw [w.deck deck] at rate
  have charge := (g.clear_single j).1.exactPrice.price
  have cd := ((Couple.refl charge.ofK).mul rate).err.mono
    (show a ≤ 0+0+a by simp)
  have ga := gauss_compare (dye_pos g h j y).le (dye_pos g h j y').le cd across
  have v := h.column j
  have p := Couple.freeze (v.wide.hol _) (fun z _ => v.price z) near room
  rw [v.deck deck] at p
  exact (streak_wave g h ..).trans ((ga.smul p).mono (zero_add _).ge)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Polar
