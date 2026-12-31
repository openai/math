module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.RunPrimer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp.Ticket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Pane.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# At the lip of the recovery region

Window estimates for the hard fan sectors (clock and axial)
of the ADS exterior solve. Put a calibrated window at a Penrose
center in work (and optionally ROI), at an adapted scale. In
particular, we want to recover price of equations through the ROI
even though available price of the divergence test may be only
through the ROI as well – the window need not be inside! Use
one-sided interpolation after a push one *window scale* in the
+X direction.

Also includes some patch estimates on the two clocks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc T.Glide E.Place
open scoped Matrix

open scoped XPay

variable [Request] [Design] [Forecast] [Zoom] (p : SetUp)
open Axis Raw Pane

/-! ### A loup at an eye -/

def loup (g : Glass) : Pane.Plate := ⟨p.t.b, p.t.l, g, p.t.db, p.t.w⟩

abbrev firstSpeed := p.t.f / p.t.m.v 241.05

def tempo (g : Glass) := -(p.t.l.L * g.A)

/-- The patch is inked and ready. -/
structure Eye (g : Glass) : Prop extends p.OK where
  geo : p.t.Geometry g.y g
  ink : (p.loup g).Ink

namespace Eye

variable {p} {g : Glass} {z : K4} (h : p.Eye g)

omit [Request] [Design] [Forecast] in
private theorem exact_small {x c r : K} (b : |x-c| ≤ r) (w : 1/4 ≤ -r + c ∧ r + c ≤ 2) :
    0 < x ∧ ExactPrice 0 x := by
  have g := abs_le.mp b
  rw [le_sub_iff_add_le,sub_le_iff_le_add] at g
  have l := w.1.trans g.1
  have pos : 0 < x := lt_of_lt_of_le (by positivity) l
  refine ⟨pos, ?_, ?_⟩
  · refine (Price.ofNat 2).of_abs_le ?_
    rw [abs_of_pos pos]
    exact (g.2.trans w.2).trans (le_abs_self _)
  · refine (ExactPrice.real (c := 1/4) (by norm_num)).2.of_abs_le ?_
    rw [map_div₀,map_one,map_ofNat,abs_of_pos (by positivity)]
    exact l.trans (le_abs_self _)

include h

theorem diag (i : Fin 4) : 0 < g.tc.frame i i ∧ ExactPrice 0 (g.tc.frame i i) := by
  have v := h.geo.fair.frame i i
  rw [Matrix.sub_apply,Matrix.one_apply_eq] at v
  exact exact_small v (by norm_num)

theorem alpha : ExactPrice 0 g.α := (h.diag 2).2

theorem A : ExactPrice 0 g.A := (h.diag 0).2

theorem beta : ExactPrice 0 g.β :=
  (exact_small h.geo.β_bound (by norm_num)).2

theorem slope : ExactPrice (-hiss p.t.y) (p.S.slope g) := by
  simpa [Stage.slope] using (h.ready.stage.clock.freq.mul h.A).neg

theorem speed : ExactPrice (tilt p.t.y) (p.S.speed g) := by
  have := ((h.ready.stage.clock.shift.mul h.beta).neg.div h.slope)
  rwa [add_zero,sub_neg_eq_add,sub_add_cancel] at this

theorem freq : ExactPrice (-p.firstSpeed) p.t.l.L := by
  rw [firstSpeed,← neg_div]
  exact h.ready.cast.lamp_freq

theorem tempo : ExactPrice (-p.firstSpeed) (p.tempo g) := by
  simpa [SetUp.tempo] using (h.freq.mul h.A).neg

theorem level (hz : z ∈ Glass.patch) :
    p.t.b.level ((p.loup g).chart z) = g.port z 2 :=
  Door.level_chart h.ink.regular (h.geo.band (h.geo.into hz))

variable {a r : ℝ} {x : K4}

omit h [Request] [Design] [Forecast] in
theorem patch (hz : z ∈ Glass.patch) : disc 0 z ⊆ Glass.patch := by
  intro y hy
  have w : Price 0 (y - z) := High.price hy
  rw [← sub_add_cancel y z]
  exact ⟨(w 2).add hz.1, (w 3).add hz.2⟩

theorem through (hz : z ∈ Glass.patch) (hr : 0 ≤ r) (hx : High r (x - z)) :
    High (r + 2*p.t.db) (g.port x 2 - g.port z 2) := by
  refine ((h.geo.go hz (patch hz (hx.mono hr)) hr).mpr ?_).1
  obtain ⟨q,l,m⟩ := hx
  exact ⟨q,l,by intro i; fin_cases i; exact m 2; exact m 3⟩

theorem level_work (hz : z ∈ Glass.patch) :
    (p.loup g).chart z ∈ p.scene.work ↔ p.scene.workX (g.port z 2) := by
  rw [← h.level hz]; rfl

theorem work (hz : z ∈ Glass.patch) (hw : p.scene.workX (g.port z 2)) (hx : x ∈ disc 0 z) :
    p.scene.workX (g.port x 2) := by
  apply p.scene.workX_perturb hw
  have q := h.through hz le_rfl hx
  rw [zero_add] at q
  exact q

/-! ### Push back from the lip -/

def ahead : K4 := Pi.single 2 1

omit h [Request] [Design] [Forecast] in
theorem forward : Price 0 ahead := by
  intro i; simp only [ahead, Pi.single_apply]
  split
  · exact Price.one
  · exact Price.zero

omit h [Request] [Design] [Forecast] in
theorem advance {t : K} (ht : Price r t) (hr : a < r) : z + t • ahead ∈ disc a z := by
  rw [mem_disc, add_sub_cancel_left]
  exact (ht.smul forward).high (by simpa)

variable [ArcTheory]

theorem margin {t : K} (hz : z ∈ Glass.patch) (ht : Price r t) (hr : 0 < r) :
    High r ((g.port (z+t • ahead) 2 - g.port z 2) / p.t.unit^2 - g.α*t) := by
  let F (x : K4) := g.port x 2 / p.t.unit^2 - (g.α*x 2 - g.κ*x 3^2)
  have hol : Hol F Glass.patch := by
    simp only [F, div_eq_mul_inv]
    exact ((h.geo.hol.apply 2).mul (.const _)).sub
      (((Hol.const _).mul (Hol.id.apply 2)).sub
        ((Hol.const _).mul ((Hol.id.apply 3).pow 2)))
  have l : r - 0.9*p.t.db < r :=
    sub_lt_self _ (by xpay p.t.y.pos [])
  have u := (hol.mono (patch hz)).high_sub_disc
    (fun _ hx => h.geo.depth (patch hz hx)) (advance ht hr) mem_disc_self (advance ht l)
  rw [add_sub_cancel, sub_zero] at u
  convert u using 1
  simp [F, ahead]
  ring

theorem upwards {t : K} (hz : z ∈ Glass.patch) (pos : 0 < t)
    (ht : ExactPrice r t) (hr : 0 < r)
    (hx : x ∈ disc r (z + t • ahead)) :
    g.port z 2 < g.port x 2 := by
  have sq : ExactPrice (2*p.t.db) (p.t.unit^2) := by
    rw [two_mul,pow_two]; exact h.ready.exact_unit.mul h.ready.exact_unit
  have a := h.through (patch hz (advance ht.1 hr)) hr.le hx
  have b := a.div sq.2
  rw [add_sub_cancel_right] at b
  have v := b.add (h.margin hz ht.1 hr)
  rw [← add_sub_assoc, ← add_div, sub_add_sub_cancel] at v
  have l := h.alpha.mul ht
  rw [zero_add] at l
  have pos' : 0 < g.α*t := mul_pos (h.diag 2).1 pos
  have d := v.abs_lt l.2
  rw [abs_of_pos pos',abs_lt] at d
  exact sub_pos.mp ((div_pos_iff_of_pos_right (pow_pos h.ready.pos 2)).mp (by linarith only [d.1]))

theorem to_roi {t : K} (hz : z ∈ Glass.patch) (hw : p.scene.workX (g.port z 2))
    (hroi : (p.loup g).chart z ∈ p.b.roi) (pos : 0 < t) (ht : ExactPrice r t) (hr : 0 < r)
    (hx : x ∈ disc r (z + t • ahead)) : (p.loup g).chart x ∈ p.b.roi := by
  have g₀ : x ∈ disc 0 z := by
    rw [← disc_eq (advance (z := z) ht.1 hr)]
    exact disc_anti hr.le hx
  have up := h.upwards hz pos ht hr hx
  have xp := patch hz g₀
  rw [← h.level hz, ← h.level xp] at up
  refine ⟨hroi.1.trans_right up.le,Fuzzy.of_le ?_⟩
  change p.t.b.level _ ≤ 2 * p.b.z.dial.Ldiam
  rw [h.level xp,h.lawful.dial]
  change _ ≤ 2 * p.scene.L
  linarith only [(abs_le.mp (p.scene.workX_bound (h.work hz hw g₀))).2,p.scene.L_pos]

end Eye

/-! ### Positioning a window in work -/

theorem OK.safety {p : SetUp} (h : p.OK) : Axis.Regular (p.s.venue 0) := by
  have v : p.s.Specs := (h.lawful.mint .fan).toSpecs
  exact ⟨⟨_,v.venue_uniform _⟩, fun _ => (v.venue_background ..).symmetric, fun x e => by
    have q := (v.venue_background 0 x).negative
    rw [e] at q
    simp at q⟩

/-- A window posed on a little disc (with room to spare on the rate). -/
structure Perched (g : Glass) (z : K4) (w : Axis.Window) : Prop extends p.Eye g where
  patch : z ∈ Glass.patch
  work_here : p.scene.workX (g.port z 2)
  domain : ∃ a, 0 ≤ a ∧ a < w.rate ∧ w.S = disc a z
  chart : w.chart = (p.loup g).chart
  e x : ExactPrice 0 (w.e x)
  good : w.Good
  bounds : w.Bounds p.t.f
  fits : w.Fits p.s.Λ (p.s.venue 0)

namespace Eye

variable {p} {g : Glass} {z : K4} {s : Pane.Scene}

theorem fit_lambda [Factory] (h : p.Eye g) (hr : 0 ≤ s.rate) (hf : 0 < s.fee) :
    Price (-2*s.rate - s.fee) (p.s.Λ / ((p.loup g).window s).scale) := by
  have lam : Price 0 p.s.Λ := by rw [h.lawful.lam]; exact h.lawful.lam_price.ofK
  have u := (Factory.plate h.ink).unit
  change Price _ (p.s.Λ / (((p.loup g).unit^2)⁻¹ : K))
  rw [KC.ofK_inv,div_inv_eq_mul,pow_two]
  refine (lam.mul (u.mul u).ofK).mono ?_
  have pos : 0 < (p.loup g).d := show 0 < p.t.db by xpay p.t.y.pos []
  linarith only [hr,hf,pos]

theorem perch [Factory] (h : p.Eye g)
    (hz : z ∈ Glass.patch) (hw : p.scene.workX (g.port z 2))
    {a : ℝ} (ha : 0 ≤ a) (ha' : a < s.rate) (e : s.S = disc a z)
    (r : (p.loup g).Ready s) (speed : s.speed ≤ p.t.f) :
    p.Perched g z ((p.loup g).window s) := by
  have k := Factory.ticket h.ink r
  have budget : 100*p.t.db ≤ p.t.f := by xpay p.t.y.pos []
  refine ⟨h,hz,hw,⟨a,ha,ha',e⟩,rfl,fun _ => .phase _,k.good,k.bounds speed budget, ?_⟩
  refine k.fits_exact (h.fit_lambda r.rate r.fee) ?_
  rw [e]
  intro x hx
  have near := disc_anti ha hx
  have f := (h.level_work (patch hz near)).mpr (h.work hz hw near)
  exact h.lawful.venue_carriage (p.b.work_carriage _ f) 0

end Eye

/-! ### Softness for raw and Penrose tensors -/

section
omit [Request] [Design] [Forecast]
variable {w : Axis.Window} {f : MF}

def fog (w : Axis.Window) (f : MF) : MF := fun z => (w.e z)⁻¹ • f (w.chart z)

theorem soft (h : w.Good) (u : Hol (fog w f) w.S) : w.SoftM f :=
  fun i j z hz => ((u.apply i).apply j).mono (h.wide z hz)

theorem fog_Y (h : w.Good) (f : MF) {z} (hz : z ∈ w.S) :
    fog w f z = w.scale⁻¹ • (((w.jac z)⁻¹)ᵀ * w.Y f z * (w.jac z)⁻¹) := by
  have ne := (h.jac_good z hz).isUnit
  rw [Window.Y, Window.metric, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, smul_comm, inv_smul_smul₀ h.scale]
  rw [Matrix.mul_assoc, Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ne, Matrix.mul_one]
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ ne,
    Matrix.transpose_one,Matrix.one_mul]
  rfl

theorem fog_F (h : w.Good) (f : MF) {z} (hz : z ∈ w.S) :
    fog w f z = ((w.jac z)⁻¹).det • (w.jac z * w.F f z * (w.jac z)ᵀ) := by
  have ne := (h.jac_good z hz).isUnit
  rw [Window.F, Matrix.mul_smul, Matrix.smul_mul, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv, mul_comm (w.e z)⁻¹, mul_smul, inv_smul_smul₀ ne.ne_zero]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ ne,Matrix.transpose_one,Matrix.mul_one,
    ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ne,Matrix.one_mul]
  rfl

theorem soft_Y (h : w.Good) (u : Hol (w.Y f) w.S) : w.SoftM f := by
  intro i j z hz
  have v : Hol (fog w f) (disc w.rate z) := by
    have b := h.jac_inv.thick z hz
    exact ((Hol.const _).smul' ((b.transposeZ.matMulZ (u.mono (h.wide z hz))).matMulZ b)).congr
      (fun _ e => (fog_Y h f (h.wide z hz e)).symm)
  exact (v.apply i).apply j

theorem soft_F (h : w.Good) (u : Hol (w.F f) w.S) : w.SoftM f := by
  intro i j z hz
  have v : Hol (fog w f) (disc w.rate z) := by
    have b := h.jac.thick z hz
    exact ((h.jac_inv.thick z hz).detZ.smul'
        ((b.matMulZ (u.mono (h.wide z hz))).matMulZ b.transposeZ)).congr
      (fun _ e => (fog_F h f (h.wide z hz e)).symm)
  exact (v.apply i).apply j

end

namespace Perched

variable {p} {w : Axis.Window} {g : Glass} {z : K4} (h : p.Perched g z w)
include h

theorem center : z ∈ w.S := by
  obtain ⟨_,_,_,e⟩ := h.domain
  rw [e]; exact mem_disc_self

theorem into {x : K4} (hx : x ∈ w.S) : x ∈ Glass.patch := by
  obtain ⟨_,h₁,_,e⟩ := h.domain
  rw [e] at hx
  exact Eye.patch h.patch (disc_anti h₁ hx)

theorem raw {q : ℝ} {f : MF} {x} :
    Price q (fog w f x) ↔ Price q (f (w.chart x)) := by
  constructor
  · intro foggy
    simpa only [zero_add,fog,smul_inv_smul₀ (h.e x).ne_zero] using (h.e x).1.smul foggy
  · intro clear
    unfold fog
    simpa only [neg_zero,zero_add] using (h.e x).inv.1.smul clear

variable [Booster] [ArcTheory] {q r : ℝ} {f : MF}

/-- Use recovery on discs just inside ROI to price a test at the center.
Offer price of tested equation only through the ROI. -/
theorem price_observable (roi : w.chart z ∈ p.b.roi)
    (uniform : UniformZ r f) (symm : ∀ x, (f x).IsSymm) (bd : ∃ q, Price q f)
    (test : ∀ x ∈ w.S, w.chart x ∈ p.b.roi → Price q (w.tested f x))
    (div : PriceOn p.b.roi q (Raw.div (p.s.venue 0) f))
    (soft : w.SoftM f) {F : MF} {a : ℝ}
    (hol : Hol F w.S)
    (read : ∀ x ∈ w.S, Price (q-100*p.t.f) (f (w.chart x)) → Price a (F x)) :
    Price a (F z) := by
  obtain ⟨b,h₁,h₂,e⟩ := h.domain
  rw [e] at hol
  apply Primer.test_lip hol Eye.forward h₂
  intro t pos ht
  have inS : z + t • Eye.ahead ∈ w.S := by rw [e]; exact Eye.advance ht.1 h₂
  apply read _ inS
  have sub := h.good.wide _ inS
  have wide : w.Wide (disc w.rate (z + t • Eye.ahead)) := fun _ hy => (disc_eq hy).subset
  have inROI {x} (hx : x ∈ disc w.rate (z + t • Eye.ahead)) :
      w.chart x ∈ p.b.roi := by
    rw [h.chart] at roi ⊢
    exact h.to_roi h.patch h.work_here roi pos ht (h₁.trans_lt h₂) hx
  obtain ⟨a',ha⟩ := bd
  exact Booster.recover h.good h.safety h.fits h.bounds sub wide uniform symm soft
    ⟨a',fun _ _ => ha _⟩ (fun _ hx => test _ (sub hx) (inROI hx))
    (fun _ hx => div _ (inROI hx)) _ mem_disc_self

theorem recover (roi : w.chart z ∈ p.b.roi)
    (uniform : UniformZ r f) (symm : ∀ x, (f x).IsSymm) (bd : ∃ q, Price q f)
    (test : ∀ x ∈ w.S, w.chart x ∈ p.b.roi → Price q (w.tested f x))
    (div : PriceOn p.b.roi q (Raw.div (p.s.venue 0) f))
    (hol : Hol (fog w f) w.S) : Price (q-100*p.t.f) (f (w.chart z)) :=
  h.raw.mp (h.price_observable roi uniform symm bd test div (soft h.good hol) hol
    fun _ _ => h.raw.mpr)

theorem recover_F (roi : w.chart z ∈ p.b.roi)
    (uniform : UniformZ r f) (symm : ∀ x, (f x).IsSymm) (bd : ∃ q, Price q f)
    (test : ∀ x ∈ w.S, w.chart x ∈ p.b.roi → Price q (w.tested f x))
    (div : PriceOn p.b.roi q (Raw.div (p.s.venue 0) f))
    (hol : Hol (w.F f) w.S) : Price (q-200*p.t.f) (w.F f z) := by
  apply h.price_observable roi uniform symm bd test div (soft_F h.good hol) hol
  intro x hx m
  refine Booster.price_F h.good h.bounds (Set.singleton_subset_iff.mpr hx) ?_ x rfl
  rintro _ rfl
  exact m.mono (by linarith only)

end Perched

/-! ### Clock slips on the patch -/

def tock (g : Glass) := p.t.l.χ ∘ g.port
def also (g : Glass) := p.S.ν ∘ g.port

namespace Eye

variable {p} {g : Glass} (h : p.Eye g)
include h

theorem tock_hol : Hol (p.tock g) Glass.patch := h.geo.hol_clock

theorem also_hol : Hol (p.also g) Glass.patch :=
  ((Hol.const _).mul h.tock_hol).add ((Hol.const _).mul (h.geo.hol.apply 3))

variable [ArcTheory] {z v : K4}

omit h [Request] [Design] [Forecast] in
private theorem slope_price {f l : K4 → K} {c n : K} {a : ℝ}
    (hz : z ∈ Glass.patch) (hv : Price 0 v)
    (hf : Hol f Glass.patch) (hl : Hol l Glass.patch) (dl : HasDifZ l z v (l v))
    (small : ∀ x ∈ Glass.patch, Price a ((f x - c) / n - l x)) :
    Price a (difZ f z v / n - l v) := by
  simp only [div_eq_mul_inv] at small ⊢
  have q := (((hf.mono (patch hz)).at_disc mem_disc_self).hasDifZ v).sub (.const c)
  have e := ((q.mul (.const n⁻¹)).sub dl).difZ
  rw [mul_zero,add_zero,sub_zero] at e
  rw [← e]
  have H := (((hf.sub (.const c)).mul (.const n⁻¹)).sub hl).mono (patch hz)
  exact (H.price_difZ_disc (fun _ hx => small _ (patch hz hx)) mem_disc_self hv).mono (by simp)

private theorem tock_aux (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (0.3*p.t.db) (difZ (p.tock g) z v / p.t.l.L + g.A * v 1) := by
  let l (x : K4) := g.A * (p.t.l.τ ^ 3 * x 0 - x 1)
  have hl : Hol l Glass.patch :=
    (Hol.const _).mul (((Hol.const _).mul (Hol.id.apply 0)).sub (Hol.id.apply 1))
  have dl : HasDifZ l z v (l v) := by
    simpa only [zero_mul,zero_add] using (HasDifZ.const g.A).mul
      (((HasDifZ.const (p.t.l.τ ^ 3)).mul ((HasDifZ.id (x:=z) (v:=v)).apply 0)).sub
        ((HasDifZ.id (x:=z) (v:=v)).apply 1))
  have q := slope_price hz hv h.tock_hol hl dl (fun _ hx => h.geo.slip hx)
  have τ : Price (p.t.db / 5) p.t.l.τ := h.ink.lamp.price.1
  have a := h.A.1.mul ((τ.pow 3).mul (hv 0))
  have b := q.add (a.mono (by xpay p.t.y.pos []))
  unfold l at b
  convert b using 1
  ring

theorem tock_slope (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (0.2*p.t.db) (difZ (p.tock g) z v - p.tempo g * v 1) := by
  have q := (h.tock_aux hz hv).mul h.freq.1
  rw [add_mul,div_mul_cancel₀ _ h.freq.ne_zero] at q
  unfold SetUp.tempo
  rw [neg_mul, sub_neg_eq_add, mul_assoc, mul_comm p.t.l.L]
  exact q.mono (by xpay p.t.y.pos [])

private theorem turn_aux (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (0.9*p.t.db) (difZ (fun x => g.port x 3) z v / p.t.unit - g.β * v 3) := by
  let l (x : K4) := g.β * x 3
  have dl : HasDifZ l z v (l v) := by
    simpa only [zero_mul,zero_add] using
      (HasDifZ.const g.β).mul ((HasDifZ.id (x:=z) (v:=v)).apply 3)
  have hl : Hol l Glass.patch := (Hol.const _).mul (Hol.id.apply 3)
  have m := slope_price hz hv (h.geo.hol.apply 3) hl dl (fun _ hx => h.geo.angle hx)
  exact m

private theorem also_dif (hz : z ∈ Glass.patch) (v : K4) :
    difZ (p.also g) z v =
      p.S.beats * difZ (p.tock g) z v + p.S.turn * difZ (fun x => g.port x 3) z v := by
  have a := ((h.tock_hol.mono (patch hz)).at_disc mem_disc_self).hasDifZ v
  have b := (((h.geo.hol.apply 3).mono (patch hz)).at_disc mem_disc_self).hasDifZ v
  have d := (((HasDifZ.const p.S.beats).mul a).add ((HasDifZ.const p.S.turn).mul b)).difZ
  simp only [zero_mul, zero_add] at d
  exact d

theorem also_slope (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (0.2*p.t.db)
      (difZ (p.also g) z v - p.S.slope g * (v 1 - p.S.speed g * v 3)) := by
  rw [h.also_dif hz, Stage.speed,mul_sub,
    ← mul_assoc (p.S.slope g), mul_div_cancel₀ _ h.slope.ne_zero]
  have a : Price (-hiss p.t.y) (p.S.beats * p.t.l.L) := h.ready.stage.clock.freq.1
  have b : Price (tilt p.t.y - hiss p.t.y) (p.S.turn * p.t.unit) := h.ready.stage.clock.shift.1
  have q := (h.tock_aux hz hv).mul a
  have r := (h.turn_aux hz hv).mul b
  rw [mul_comm p.S.beats, add_mul, ← mul_assoc _ p.t.l.L, div_mul_cancel₀ _ h.freq.ne_zero] at q
  rw [mul_comm p.S.turn, sub_mul, ← mul_assoc _ p.t.unit, div_mul_cancel₀ _ h.ready.exact_unit.ne_zero] at r
  change Price _ (_ + _ - (-(p.S.beats * p.t.l.L * g.A) * _ -
    -(p.S.turn * p.t.unit * g.β) * _))
  convert (q.mono (show 0.2*p.t.db ≤ _ by xpay p.t.y.pos [])).add (r.mono (by xpay p.t.y.pos [])) using 1
  ring

theorem tock_price (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (-p.firstSpeed) (difZ (p.tock g) z v) := by
  have a := h.tempo.1.mul (hv 1)
  rw [add_zero] at a
  simpa using ((h.tock_slope hz hv).mono (by xpay p.t.y.pos [])).add a

theorem also_price (hz : z ∈ Glass.patch) (hv : Price 0 v) :
    Price (-hiss p.t.y) (difZ (p.also g) z v) := by
  have a := h.slope.1.mul ((hv 1).sub ((h.speed.1.mul (hv 3)).mono (by xpay p.t.y.pos [])))
  rw [add_zero] at a
  simpa using ((h.also_slope hz hv).mono (by xpay p.t.y.pos [])).add a

end Eye

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.SetUp
