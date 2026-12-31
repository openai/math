module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Wear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFair
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Rack

/-!
# Symbol and drive checks in a boosted window

* Polynomial: Polynomial dependence on the inverse screen
* Model: Oscillator model
* Fingers: Nested anisotropic widths (and the shutter)
* Bow: The TT transport approximation
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

/-!
## Polynomial: Polynomial dependence on the inverse screen

The model momentum depends at most affinely on the screen, and in fact
only depends in the single case. In particular, charging nothing for a
bounded inverse screen, the square computed with the actual screen versus
the flat screen is accurate with no loss over screen accuracy. This allows
geometric-series inversion.
-/

section

open Head Geo DSL Ultra ZoomCalc
open scoped Matrix

variable [Zoom]
variable {X : Type} [Arcs X] {S : Set X}

open SW.Rosen

theorem square (A : Mat2 K) (v : K4) :
    SW.sq (metric A) v = Roll.square A v := by
  simp [Roll.square, SW.sq, metric, vec, dotProduct, Matrix.mulVec,
    Fin.sum_univ_four, Fin.sum_univ_two]
  ring

theorem mom_eq (A : Mat2 K) (v : Vec2 K) (l) :
    mom A v l = l • Roll.ray A v := by
  simp [mom, vec, omega, EE.half, Roll.ray, div_eq_inv_mul]

private theorem hol_ray (v) {g : X → Mat2 K} (h : Hol g S) :
    Hol (fun x => Roll.ray (g x) v) S := by
  rw [hol_pi_iff]
  intro i
  simp only [Roll.ray, div_eq_mul_inv]
  fin_cases i
  · exact .const 1
  · exact .const (v 0)
  · exact .const (v 1)
  · exact ((Hol.const v).dotZ (h.mulVecZ (Hol.const v))).mul (.const 2⁻¹)

private theorem price_ray {g : Mat2 K} {v} (hg : Price 0 g) (hv : Price 0 v) :
    Price 0 (Roll.ray g v) := by
  intro i
  fin_cases i
  · exact .one
  · exact hv 0
  · exact hv 1
  · have two : ExactPrice 0 (2 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)
    simpa only [add_zero, sub_zero] using! (hv.dotZ (hg.mulVec hv)).div two.low

private theorem hol_square {g : X → Mat2 K} {p : X → K4}
    (h : Hol g S) (k : Hol p S) : Hol (fun x => Roll.square (g x) (p x)) S := by
  have v : Hol (fun x => ![p x 1, p x 2]) S := by
    rw [hol_pi_iff]; intro j; fin_cases j
    · exact k.apply 1
    · exact k.apply 2
  exact (v.dotZ (h.mulVecZ v)).sub (((Hol.const 2).mul (k.apply 0)).mul (k.apply 3))

private theorem price_square {g : Mat2 K} {p : K4} (h : Price 0 g) (k : Price 0 p) :
    Price 0 (Roll.square g p) := by
  have v : Price 0 ![p 1, p 2] := by
    intro j; fin_cases j
    · exact k 1
    · exact k 2
  have two : Price 0 (2 : K) := by
    rw [show (2 : K) = 1 + 1 by norm_num]
    exact Price.one.add Price.one
  have a := v.dotZ (h.mulVec v)
  have b := (two.mul (k 0)).mul (k 3)
  simp only [add_zero] at a b
  exact a.sub b

variable [Request] [Design] [Forecast] {m : Menu}

theorem hol_model (b : Roll m K) (r) {g : X → Mat2 K} (h : Hol g S) :
    Hol (fun x => b.model r (g x)) S := by
  simp only [Roll.model]
  cases r.pattern with
  | single => exact Hol.sum (fun _ _ => (Hol.const _).smul (hol_ray _ h))
  | _ => exact .const _

variable [Pen.Press] [Camera] {p : Concert m} {s : Skin m}
variable [E.Size] {i : Mode m K}

namespace Playing

local notation "r" => score i
local notation "h" => Score.anchor r
local notation "d" => Score.hard r h

variable (g : s.Playing p i)
include g

theorem flat_model : Roll.PlaysModel r 1 (s.b.model r 1) :=
  g.holds.model _ (by rw [sub_self]; exact .zero)

theorem flat_low (q : (r).sec = false) : Low 0 (s.kit.flat r) := by
  rw [Kit.flat, square]
  exact g.flat_model.virtual q

private theorem vote (j) : Price 0 (s.b.vote d j) := by
  have k : Price 0 ((d).label.full j) := by
    refine Fin.lastCases ?_ ?_ j
    · rw [Label.full_last]
      exact .zero
    · intro l
      rw [Label.full_castSucc]
      exact (g.range.hard h).1.knot_price g.well.register _ _
  exact (k.mul (g.well.ink.ref _ _).price).mono (by simp)

private theorem price_model {A} (a : Price 0 A) : Price 0 (s.b.model r A) := by
  have t := g.flat_model.price
  simp only [Roll.model] at t ⊢
  revert t
  cases (r).pattern with
  | single =>
    intro _
    exact Price.sum fun j _ =>
      ((g.vote j).smul (price_ray a (g.well.ink.vel _ j))).mono (by simp)
  | _ => exact id

private theorem polynomial [ArcTheory] {A} (a : Price s.tol (A - 1)) :
    Price s.tol (Roll.square A (s.b.model r A) -
      Roll.square 1 (s.b.model r 1)) := by
  have p (B : Mat2 K) (b : B ∈ disc 0 1) : Price 0 B := by
    rw [← sub_add_cancel B 1]
    exact (mem_disc.mp b).price.add Price.one
  have e := (hol_square Hol.id (hol_model s.b r Hol.id)).price_sub_disc
    (fun B b => price_square (p B b) (g.price_model (p B b)))
    (mem_disc.mpr (a.high g.tol_pos)) mem_disc_self a
  simpa only [zero_add, sub_zero] using e

theorem perturbed [ArcTheory] (q : (r).sec = false) {a}
    (ha : Price s.tol (s.kit.upper r a - 1)) :
    s.kit.flat r ≠ 0 ∧ Price s.fee (s.kit.q r a / s.kit.flat r - 1) := by
  have u : Price s.tol (s.kit.q r a - s.kit.flat r) := by
    rw [Kit.q, Kit.flat, square, square]
    exact g.polynomial ha
  have l := g.flat_low q
  refine ⟨l.ne_zero, ?_⟩
  rw [div_sub_one l.ne_zero]
  exact (u.div l).mono (by eprice [g.pos])

end Playing
end

/-!
## Model: Oscillator model

Algebraic tests at a point with lit chart. Here we settle screen, gauge
and polarization questions, and some clipping questions.
-/

section

open Head Geo DSL Ultra ZoomCalc Axis SW.Rosen
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}
variable [Pen.Press] [Camera] {p : Concert m} {s : Skin m}

namespace Cast

variable (g : s.Cast p)
include g

theorem tiny_cost : High s.cost s.kit.tiny := g.tiny.high (by eprice [g.pos])

theorem tiny_zero : High 0 s.kit.tiny := g.tiny.high (by eprice [g.pos])

theorem screen [ArcTheory] {h a} (l : s.b.Lit h a) :
    (s.perch h).Screen a :=
  Perch.screen_of_close (by eprice [g.pos] : 0 < s.tol) (g.well.screen h a l) g.tiny_zero

end Cast

variable [E.Size] {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "a" => s.boost r z
local notation "d" => s.perch (Score.anchor r)
local notation "k" => s.kit

omit [Pen.Press] [Camera] in section
open ZoomCalc.KC

def longitude (s : Skin m) (j : Mode m K) : K :=
  let b := (score j).hard (score j).anchor
  b.count * s.b.ref b.pool b.vertex

theorem m_eq : (w).m z = metric (cmat ((d).lower a)) := c_metric _

theorem u_eq : (w).u z = metric (cmat ((d).upper a)) := c_metric _

theorem h_eq : (w).h z = SW.pols (co (cmat ((d).lower a)) (cmat ((d).frame a))
    (cvec ((k).vel r))) := by
  funext j
  exact (c_pols _ j).trans (congrArg (SW.pols · j) (funext fun _ => c_co ..))

theorem q_eq : (w).q z = ((k).q r a : KC) := by
  rw [Kit.q, SW.sq, c_dotProduct, cvec_mulVec]
  rfl

end

namespace Playing

variable (g : s.Playing p i)
include g

theorem base_clip : clipInv (k).tiny (s.b.base r) = (s.b.base r)⁻¹ :=
  clipInv_of_le (g.tiny_zero.abs_lt
    (g.fast.mono (by
      rw [slack_eq]
      linarith only [g.rate_pos, g.fee_pos]))).le

theorem vel : Price 0 ((k).vel r) := g.well.ink.vel _ _

theorem mom_real (q : (r).sec) (b) :
    (k).p r b = mom ((k).upper r b) ((k).vel r) (s.longitude i) := by
  rw [mom_eq]; exact g.holds.follows q _

theorem lon (q : (r).sec) (b) : (k).p r b 0 = s.longitude i := by
  rw [g.mom_real q]
  exact mul_one _

theorem momentum (q : (r).sec) :
    (w).p z = mom (KC.cmat ((d).upper a)) (KC.cvec ((k).vel r))
      ((s.longitude i : K) : KC) := by
  change KC.cvec ((k).p r a) = _
  rw [g.mom_real q]
  exact c_mom ..

variable [SW.Theory]

theorem q_zero (q : (r).sec) (b) : (k).q r b = 0 := by
  rw [Kit.q, g.mom_real q]
  exact SW.Theory.sq_rosen ..

theorem null (q : (r).sec) : (w).q z = 0 := by
  rw [q_eq, g.q_zero q, KC.ofK_zero]

end Playing

namespace Local

variable (g : s.Local p i z)
include g

theorem lit : s.b.Lit (r).anchor a :=
  (g.scroll _).attaches g.here.1

theorem close : Price s.tol ((d).upper a - 1) :=
  g.well.screen _ _ g.lit

theorem model : Roll.PlaysModel r ((k).upper r a) ((k).p r a) :=
  g.holds.model _ g.close

theorem q_low (n : (r).sec = false) : Low 0 ((k).q r a) := by
  rw [Kit.q, square]; exact g.model.virtual n

theorem virtual (n : (r).sec = false) : Low 0 ((w).q z) := by
  rw [q_eq]
  exact (g.q_low n).ofK

theorem p_price : Price 0 ((w).p z) := g.model.price.cvec

theorem p_exact (n : (r).exc = false) : ExactPrice 0 ((k).p r a 0) :=
  ⟨g.model.price.apply _, g.model.longitude n⟩

theorem longitude_price (q : (r).sec) : ExactPrice 0 (s.longitude i) :=
  g.lon q a ▸ g.p_exact (Score.sec_normal q)

theorem longitude_clip (n : (r).exc = false) :
    clipInv (k).tiny ((k).p r a 0) = ((k).p r a 0)⁻¹ :=
  clipInv_of_le (g.tiny_zero.abs_lt (g.p_exact n).low).le

theorem q_clip [SW.Theory] :
    clipInv (k).tiny ((k).q r a) = ((k).q r a)⁻¹ := by
  cases q : (r).sec with
  | true => simp [clipInv, g.q_zero q]
  | false => exact clipInv_of_le (g.tiny_zero.abs_lt (g.q_low q)).le

theorem gauge_real (n : (r).exc = false) :
    (k).v r a = gauge (((k).p r a 0)⁻¹) := by
  rw [Kit.v, ite_eq_right (by simp [n]), g.longitude_clip n]

open ZoomCalc.KC

theorem sec_gauge (q : (r).sec) :
    (w).v z = gauge ((s.longitude i : KC)⁻¹) := by
  change cvec ((k).v r a) = _
  rw [g.gauge_real (Score.sec_normal q), g.lon q, c_gauge, ofK_inv]

theorem b_eq (q : (r).sec) : (w).b z = -((s.longitude i : KC)⁻¹) := by
  change ((-(clipInv (k).tiny ((k).p r a 0)) : K) : KC) = _
  rw [g.longitude_clip (Score.sec_normal q), g.lon q, ofK_neg, ofK_inv]

theorem b_exact (q : (r).sec) : ExactPrice 0 ((w).b z) := by
  rw [g.b_eq q]
  simpa only [neg_zero] using (g.longitude_price q).ofK.inv.neg

variable [ArcTheory]

theorem membrane : (d).Screen a := g.screen g.lit

theorem m_price : Price 0 ((w).m z) := (Pen.Armor.price_metric le_rfl g.membrane.lower).cmat

theorem u_price : Price 0 ((w).u z) := (Pen.Armor.price_metric le_rfl g.membrane.upper).cmat

theorem h_price : Price 0 ((w).h z) :=
  price_pi_iff.mpr fun j => by
    have co := Pen.Armor.price_co g.membrane.lower g.membrane.frame g.vel
    exact ((Pen.Armor.price_pols co).apply j).cmat.mono (by simp)

theorem amp_eq : (w).amp z = ((d).quarter a : KC)⁻¹ := by
  change ((clipInv (d).tiny ((d).quarter a) : K) : KC) = _
  rw [g.membrane.clip, ofK_inv]

theorem amp_exact : ExactPrice 0 ((w).amp z) := by
  rw [g.amp_eq]
  simpa only [neg_zero] using g.membrane.quarter.ofK.inv

variable [SW.Theory]

omit g [Pen.Press] [Camera] [ArcTheory] [SW.Theory] in
private theorem exc_virtual (e : (r).exc) : (r).sec = false :=
  Bool.eq_false_iff.mpr (fun t => by have := Score.sec_normal t; simp [e] at this)

theorem v_price : Price 0 ((w).v z) := by
  suffices Price 0 ((k).v r a) from this.cvec
  cases e : (r).exc with
  | true =>
    rw [Kit.v, ite_eq_left e, g.q_clip]
    simpa only [neg_zero, add_zero] using!
      (g.q_low (exc_virtual e)).inv.smul
        ((Pen.Armor.price_metric le_rfl g.membrane.upper).mulVec g.model.price)
  | false =>
    rw [g.gauge_real e]
    exact Pen.Armor.price_gauge (by simpa using (g.model.longitude e).inv)

omit [ArcTheory] in
private theorem gauge_dot_real : (k).p r a ⬝ᵥ (k).v r a = 1 := by
  cases e : (r).exc with
  | true =>
    rw [Kit.v, ite_eq_left e, g.q_clip, dotProduct_smul]
    exact inv_mul_cancel₀ (g.q_low (exc_virtual e)).ne_zero
  | false =>
    rw [g.gauge_real e]
    simpa [gauge, vec, dotProduct, Fin.sum_univ_four] using
      mul_inv_cancel₀ (g.p_exact e).ne_zero

theorem gauge_setup : SW.Setup ((w).m z) ((w).u z) ((w).p z) ((w).v z) := by
  rw [m_eq, u_eq]
  have t := SW.Theory.setup_rosen g.membrane.symm_c g.membrane.inverse_c
    (l := 1) (il := 1) (one_mul _) 0
  refine ⟨t.g_symm, t.inv, ?_⟩
  change cvec ((k).p r a) ⬝ᵥ cvec ((k).v r a) = _
  rw [← c_dotProduct, g.gauge_dot_real, ofK_one]

theorem frame (q : (r).sec) : SW.Frame ((w).u z) ((w).p z) ((w).v z) ((w).h z) := by
  rw [h_eq]
  refine SW.Theory.frame_pols g.gauge_setup (g.null q) ?_
  rw [m_eq, u_eq, g.momentum q, g.sec_gauge q]
  exact SW.Theory.coframe_rosen g.membrane.symm_c g.membrane.inverse_c
    g.membrane.ortho_c (inv_mul_cancel₀ (g.longitude_price q).ofK.ne_zero) _

/-- Absence of clipping, given also volume and socket estimates. -/
theorem free_of
    (size : Low s.cost ((k).size r))
    (det : Low s.cost ((s.view r).jac z).det)
    (vol : Low s.cost ((s.view r).signed z))
    (sock : (r).sec → Kit.pure r η = false → Low s.cost ((k).drive r η a)) :
    (k).Free r η a s.fee where
  size := clipInv_of_le (g.tiny_cost.abs_lt size).le
  base := g.base_clip
  longitude := g.longitude_clip
  square := g.q_clip
  perturbed := fun q => g.perturbed q g.close
  det := ⟨det.ne_zero, clipInv_of_le (g.tiny_cost.abs_lt det).le,
    clipMat_of_le (g.tiny_cost.abs_lt det).le⟩
  lower := g.membrane.lower_inv
  quarter := g.membrane.clip
  vol := clipInv_of_le (g.tiny_cost.abs_lt vol).le
  socket := fun q n => clipInv_of_le (g.tiny_cost.abs_lt (sock q n)).le

end Local

open ZoomCalc.KC

namespace Playing

variable (g : s.Playing p i)
include g

theorem pixel (f : (k).Free r η a s.fee)
    (jac : (w).jac z = cmat ((s.view r).jac z)) :
    s.cell r z = (w).pixel z := by
  unfold cell Kit.cell Kit.pixel Window.pixel
  have scale : (w).scale = (algebraMap K KC) (((k).size r)⁻¹) := rfl
  have amp : (w).amp z = (algebraMap K KC) (clipInv (k).tiny ((k).quarter r a)) := rfl
  have ratio (t b : KC) (ne : t ≠ 0) : t / (b * t) = b⁻¹ := by
    rw [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ ne, one_mul]
  have u : (s.b.ratio r : KC) / (w).n = (algebraMap K KC) (((k).b.base r)⁻¹) := by
    rw [map_inv₀]
    change _ / ((s.b.base r * s.b.ratio r : K) : KC) = _
    rw [ofK_mul]
    exact ratio _ _ g.ratio_exact.ofK.ne_zero
  have t : (w).fineTT z * I / (w).n = I * (algebraMap K KC) (((k).b.base r)⁻¹) := by
    rw [mul_comm, mul_div_assoc, ← u]; rfl
  have n : (w).fine z / (w).n ^ 2 = ((algebraMap K KC) (((k).b.base r)⁻¹)) ^ 2 := by
    change ((s.b.ratio r ^ 2 : K) : KC) / _ = _
    rw [ofK_pow, ← div_pow, u]

  rw [f.size, f.square, f.base, f.vol, f.det.2.2, jac, q_eq, scale, amp,
      f.quarter, t, n, ← cmat_inv, ← c_det]
  simp only [map_inv₀, inv_inv, map_mul, div_eq_mul_inv]
  rfl

end Playing

/-! ## Width channel through the inverse screen -/

omit [Pen.Press] [Camera] in section

variable {X : Type} [Arcs X]

structure Sight (s : Skin m) (i : Mode m K) (f : X → K4) (U : Set X) : Prop where
  clear : (s.perch (score i).anchor).Clear (fun x => s.boost (score i) (f x)) U

namespace Sight

variable {f : X → K4} {U : Set X} (g : s.Sight i f U)
include g

theorem u : Hol (fun x => (w).u (f x)) U :=
  fun _ hx e => Pen.Armor.Coin.arc_cmat
    (Pen.Armor.Coin.arc_metric (g.clear.upper hx e))

theorem momentum : Hol (fun x => (w).p (f x)) U :=
  (hol_model s.b r g.clear.upper).cvec

variable [ArcTheory]

theorem m_form : Hol (fun x => (w).m (f x)) U :=
  fun _ hx e => Pen.Armor.Coin.arc_cmat
    (Pen.Armor.Coin.arc_metric (g.clear.lower hx e))

theorem h : Hol (fun x => (w).h (f x)) U :=
  hol_pi_iff.mpr fun j => fun _ hx e =>
    Pen.Armor.Coin.arc_cmat ((Pen.Armor.Coin.arc_pols (Pen.Armor.Coin.arc_co
      (g.clear.lower hx e) (g.clear.frame hx e) (.const _))).apply j)

variable [ElemTheory]

theorem amp : Hol (fun x => (w).amp (f x)) U :=
  g.clear.clipped.linear (Algebra.linearMap K KC)

theorem inv_amp : Hol (fun x => ((w).amp (f x))⁻¹) U := by
  apply g.amp.inv (p := 0)
  intro x hx
  have t := g.clear.screen _ hx
  change ExactPrice 0 ((clipInv (d).tiny ((d).quarter (s.boost r (f x))) : K) : KC)
  rw [t.clip]
  simpa only [neg_zero] using t.quarter.inv.ofK

end Sight
end
end

/-!
## Fingers: Nested anisotropic widths (and the shutter)

Though the booster uses a uniform rate for its disc estimates,
in the TT calculation we will need finer control in each coordinate.
In particular, the payload after *all* carrier removal has an
ordinary-coordinate width that beats the socket frequency.
We use a few nested widths:
* payload (mode-dependent), also for geometry;
* reading (half the rate), for working with one carrier stripped;
* the booster disc itself.
These first two use ordinary-coordinate discs, seen in the boosted
domain, plus a fine Jacobian fee for disc inclusion. All of them
stay in the active face.
-/

section

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

section
variable [E.Size] (s : Skin m) (i : Mode m K)

/-- Width through the view. -/
def bed (z : K4) (t : ℝ) : Set K4 :=
  (s.view (score i)).warp ⁻¹' disc (t + s.fineFee) ((s.view (score i)).warp z)

abbrev payload := s.width (score i) (whistle i)

abbrev reading := (s.window i).rate / 2

abbrev palm (z) := s.bed i z (s.payload i)

abbrev finger (z) := s.bed i z (s.reading i)

/-- Above a Cartesian region. -/
abbrev spanOver (U : Set K4) :=
  (s.window i).S ∩ (s.window i).chart ⁻¹' U

theorem bed_mono {z t u} (h : u ≤ t) : s.bed i z t ⊆ s.bed i z u :=
  fun _ hx => (mem_disc.mp hx).mono (add_le_add_left h _)

end

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "v" => s.view r
local notation "a" => s.boost r z
local notation "payload₀" => s.palm i z
local notation "reading₀" => s.finger i z
local notation "readFee" => s.reading i

namespace Act
omit [E.Size]

variable (g : s.Act p)
include g

theorem stage {x} (hx : x ∈ s.site) : s.Stage x := by
  obtain ⟨-, h, e, b, hb, rfl⟩ := hx
  exact ⟨h, e, (g.scroll h).root ((g.scroll h).attaches hb)⟩

theorem range_short : s.rangeWidth ≤ s.shortWidth := by eprice [g.pos]

theorem near_site {x} (hx : x ∈ s.site) : disc s.rangeWidth x ⊆ s.site := by
  obtain ⟨h₀, h, e, hb⟩ := hx
  intro y hy
  obtain ⟨a₀, a₁⟩ := (g.propels h e).cart ⟨h₀, hb⟩ hy
  exact ⟨a₀, h, e, a₁⟩

end Act

namespace Playing

variable (g : s.Playing p i)
include g

theorem anchor_e : s.enjoys (r).anchor := g.enjoys _ g.anchor

theorem range_payload : s.rangeWidth ≤ s.payload i :=
  g.range_short.trans (g.short_le _ _)

theorem at_site {x} (hx : x ∈ s.plan.face i) : x ∈ s.site :=
  ⟨hx.1, _, g.anchor_e, hx.2.2 _ g.anchor⟩

theorem live_at {x} (hx : x ∈ s.plan.face i) (d) : s.b.Live r d x := by
  intro h hd
  obtain ⟨b, hb, rfl⟩ := hx.2.2 h (play_active hd)
  exact (g.scroll h).root ((g.scroll h).attaches hb)

theorem face {x} (hx : x ∈ s.plan.face i) : disc (s.payload i) x ⊆ s.plan.face i := by
  intro y hy
  have h₀ := (mem_disc.mp hy).mono g.range_payload
  refine ⟨(g.near_site (g.at_site hx) h₀).1, fun ne => ?_, fun h hh => ?_⟩
  · obtain ⟨_, l⟩ := g.wide (g.band.2 ne)
    exact l.apron (g.at_site hx) (hx.2.1 ne) ((mem_disc.mp hy).mono (g.short_le ..))
  · exact ((g.propels h (g.enjoys h hh)).cart ⟨hx.1, hx.2.2 h hh⟩ h₀).2

theorem wide_U {U x} (hu : s.Wide U) (hx : x ∈ s.plan.face i) (mu : x ∈ U) :
    disc (s.payload i) x ⊆ U := by
  unfold payload width
  split
  · rename_i h; exact hu.2 (g.band.2 h.2.2) _ ⟨⟨mu, hx.1⟩, hx.2.1 h.2.2⟩
  · exact hu.1 _ mu

theorem reading_base : s.baseWidth ≤ readFee :=
  le_trans (by eprice [g.pos]) (div_le_div_of_nonneg_right g.rate_lo (by norm_num))

theorem reading_payload : s.payload i ≤ readFee :=
  (g.width_le ..).trans g.reading_base

theorem reading_le : readFee + s.fineFee ≤ (w).rate := by
  have b : 2 * s.fineFee ≤ s.rateLo := by eprice [g.pos]
  unfold reading
  linarith only [b.trans g.rate_lo]

theorem reading_breadth : Roll.breadth m s.f ≤ readFee :=
  le_trans (by eprice [g.pos]) (div_le_div_of_nonneg_right g.rate_lo (by norm_num))

theorem reading_mask (e : (r).leading) : s.f * (db m * c 9) ≤ readFee := by
  rw [reading, rate_cases, ite_eq_left e]
  eprice [g.pos]

theorem finger_palm : reading₀ ⊆ payload₀ :=
  s.bed_mono i g.reading_payload

theorem disc_finger : disc (w).rate z ⊆ reading₀ :=
  fun _ hx => (v).warp_disc (g.setup r).stretch _ z ((mem_disc.mp hx).mono g.reading_le)

theorem disc_palm : disc (w).rate z ⊆ payload₀ :=
  g.disc_finger.trans g.finger_palm

theorem beta_ne : (v).beta ≠ 0 :=
  (g.age_exact r).ne_zero

theorem boost : Function.Bijective (s.boost r) :=
  let h : Function.LeftInverse (v).unwarp (v).warp := (v).unwarp_warp g.beta_ne
  ⟨h.injective, fun b => ⟨_, (v).warp_unwarp g.beta_ne b⟩⟩

end Playing

namespace Local

variable (g : s.Local p i z)
include g

theorem attach : Attached ((v).wing) a := g.here.1

theorem on_face : (w).chart z ∈ s.plan.face i := g.here.2

theorem site : (w).chart z ∈ s.site := g.at_site g.on_face

theorem live (d) : s.b.Live r d ((w).chart z) := g.live_at g.on_face d

theorem dome : z ∈ (v).dome := g.lit

theorem tent : a ∈ (v).tent := ⟨g.attach, g.site.1⟩

theorem patch :
    (v).Patch p.A.gCart (s.podium (r).anchor) s.fineFee (s.age r) z payload₀ where
  toSetUp := g.setup r
  center := g.dome
  maps _ hx := (mem_disc.mp hx).mono
    (((g.podium_plus _).trans g.range_payload).trans (le_add_of_nonneg_right g.fine_pos.le))

theorem seen :
    (v).Seen p.A.gCart z s.fineFee (s.age r) := (g.setup r).see g.dome

theorem chart : Hol (w).chart payload₀ :=
  g.patch.hit_width

theorem sight : s.Sight i id payload₀ :=
  ⟨g.patch.clear⟩

variable [ArcTheory]

theorem maps {t} (ht : s.rangeWidth ≤ t) :
    Set.MapsTo (w).chart (s.bed i z t) (disc t ((w).chart z)) :=
  fun _ hx => (g.scroll _).maps g.lit ((g.podium_le _).trans
    (ht.trans (le_add_of_nonneg_right g.fine_pos.le))) (add_comm ..).le hx

theorem palm_maps : Set.MapsTo (w).chart payload₀ (disc (s.payload i) ((w).chart z)) :=
  g.maps g.range_payload

theorem finger_maps {t} (ht : t ≤ readFee) :
    Set.MapsTo (w).chart reading₀ (disc t ((w).chart z)) :=
  fun _ hx =>
    (mem_disc.mp (g.maps (g.range_payload.trans g.reading_payload) hx)).mono ht

theorem palm {y} (hy : y ∈ payload₀) : s.Local p i y :=
  g.point ⟨((g.propels _ g.anchor_e).tent g.tent ((mem_disc.mp hy).mono
    (g.range_payload.trans (le_add_of_nonneg_right g.fine_pos.le)))).1,
    g.face g.on_face (g.palm_maps hy)⟩

theorem palm_above {U} (hu : s.Wide U) (mu : (w).chart z ∈ U) :
    payload₀ ⊆ s.spanOver i U :=
  fun _ hy => ⟨(g.palm hy).here, g.wide_U hu g.on_face mu (g.palm_maps hy)⟩

theorem disc_above {U} (hu : s.Open U) (mu : (w).chart z ∈ U) :
    disc (w).rate z ⊆ s.spanOver i U :=
  fun _ hy => ⟨(g.palm (g.disc_palm hy)).here,
    hu _ mu (g.finger_maps g.reading_base (g.disc_finger hy))⟩

end Local

namespace Playing

variable (g : s.Playing p i)
include g

theorem in_dome : (w).S ⊆ (v).dome := fun _ hz => (g.point hz).dome

theorem thick {X : Type} [Arcs X] {f : K4 → X}
    (h : ∀ z, s.Local p i z → Hol f (s.palm i z)) : (w).Thick f :=
  fun _ hz => (h _ (g.point hz)).mono g.disc_palm

variable [ArcTheory]

theorem wide_window : (w).Wide (w).S :=
  fun _ hz _ hy => ((g.point hz).palm (g.disc_palm hy)).here

theorem wide_above {U} (hu : s.Open U) : (w).Wide (s.spanOver i U) :=
  fun _ hz => (g.point hz.1).disc_above hu hz.2

end Playing

end

/-!
## Bow: The TT transport approximation

Here we compare model transport to ruling differentiation,
including the screen connection calculation and suppression of
transverse derivatives. Width control used on the TT amplitude is
in the *ordinary*, not merely boosted, coordinates.
-/

open Head Geo DSL ZoomCalc Axis
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom] {m : Menu}

variable [Pen.Press] [Camera] [E.Size]
variable {s : Skin m} {p : Concert m} {i : Mode m K} {z : K4}

local notation "r" => score i
local notation "η" => whistle i
local notation "w" => s.window i
local notation "v" => s.view r
local notation "a" => s.boost r z
local notation "payload₀" => s.palm i z
local notation "reading₀" => s.finger i z
local notation "readFee" => s.reading i

open EE.Spot SW.Rosen ZoomCalc.KC

/-- Boosted derivative in one coordinate. -/
abbrev stroke {X : Type} [Sub X] [SMul K X] [Prices X] (f : K4 → X) (z : K4) (j : Fin 4) :=
  difZ f z (Pi.single j 1)

omit [Pen.Press] [Camera] in
/-- Derivative estimate by ordinary width. -/
theorem price_stroke [ArcTheory] {X : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {f : K4 → X} {t q r' : ℝ}
    (h : Hol f (s.bed i z t))
    (hp : ∀ y ∈ s.bed i z t, Price r' (f y)) {j}
    (hs : Price (q + (t + s.fineFee)) ((v).stretch j)) :
    Price (r' + q) (stroke f z j) := by
  refine h.price_difZ_scaled hp (fun u hu => ?_)
  rw [smul_smul]
  refine mem_disc.mpr ?_
  rw [View.warp_shift, add_sub_cancel_left]
  have b : Price 0 (Wing.unit j) := by
    refine ⟨fun l => ?_, ?_⟩ <;> simp only [Wing.unit] <;> split <;> (first | exact .one | exact .zero)
  have d : High 0 u := hu
  exact ((d.mul_price (Price.mon (-q))).smul_price (hs.smul b)).mono (by linarith)

omit [Request] [Design] [Forecast] [E.Size] [Camera] [Pen.Press] in section
variable [ArcTheory]

private theorem dm_eq {f : MF} (h : HolAt f z) :
    dm f z = stroke f z :=
  funext fun _ => Matrix.ext fun j k => ((h.hasDifZ _).entryZ j k).difZ

private theorem h_eq' {f : Axis.Screen} (h : HolAt f z) :
    (fun j k => dm (fun y => f y k) z j) = stroke f z :=
  funext fun _ => funext fun j => Matrix.ext fun k l =>
    (((h.hasDifZ _).apply j).entryZ k l).difZ

theorem dv_eq {ι : Type} [Finite ι] {f : K4 → ι → KC} (h : HolAt f z) :
    dv f z = stroke f z :=
  funext fun _ => funext fun j => h.difZ_apply j _

end

namespace Playing

variable (g : s.Playing p i) (q : (score i).sec)
include g q

theorem stretch_gain {j : Fin 4} (ne : j ≠ 3) :
    Price ((w).slack + (readFee + s.fineFee)) ((v).stretch j) := by
  have b : Price s.dilation (v).beta := by
    change Price _ (s.b.beta r); rw [beta_eq s q]
    exact g.alpha_exact.price
  rw [slack_eq, reading, rate_high q]
  fin_cases j
  · exact (b.pow 2).mono (by push_cast; eprice [g.pos])
  · exact b.mono (by eprice [g.pos])
  · exact b.mono (by eprice [g.pos])
  · exact (ne rfl).elim

end Playing

namespace Local

variable (g : s.Local p i z)
include g

theorem at_palm {X : Type} [Arcs X] {f : K4 → X} (h : Hol f payload₀) :
    HolAt f z := ⟨_, h.mono g.disc_palm⟩

theorem at_finger {X : Type} [Arcs X] {f : K4 → X} (h : Hol f reading₀) :
    HolAt f z := ⟨_, h.mono g.disc_finger⟩

local notation "vp" => cvec (s.kit.vel r)
local notation "lp" => ofK (s.longitude i)
local notation "book" => Perch.profile (View.toPerch v) (Prod.fst a)

variable (q : (score i).sec)
include q

theorem transverse [ArcTheory] {X : Type} [AddCommGroup X] [Module K X]
    [Prices X] [Arcs X] [Cart X] {f : K4 → X} (h : Hol f payload₀)
    (hp : ∀ y, s.Local p i y → Price 0 (f y)) (j) (ne : j ≠ 3) :
    Price (w).slack (stroke f z j) :=
  (price_stroke (h.mono g.finger_palm)
    (fun _ hy => hp _ (g.palm (g.finger_palm hy))) (g.stretch_gain q ne)).mono (by simp)

theorem b_s : (w).b z * ((w).u z *ᵥ (w).p z) 3 = 1 := by
  rw [g.b_eq q, u_eq, g.momentum q]
  change _ * ((book).u (z 3) *ᵥ (book).p vp lp (z 3)) 3 = _
  rw [Profile.ray_s, neg_mul_neg]
  exact inv_mul_cancel₀ (g.longitude_price q).ofK.ne_zero

variable [ArcTheory] [ElemTheory] [SW.Theory]

open SW in
/-- Connection ignoring transverse derivatives. -/
private theorem line_zero (ia b) :
    conn ((w).u z) (atS (stroke (w).m z 3))
      ((w).p z) (atS (stroke (w).p z 3))
      ((w).h z) (atS (stroke (w).h z 3))
      ((w).amp z) (atS (stroke (w).amp z 3)) ia b = 0 := by
  have e := ((g.setup r).profile_at g.dome).conn_zero vp lp ia b
  have x : stroke (w).m z 3 = difZ (book).m (z 3) 1 := by
    rw [show (w).m = _ from funext fun _ => m_eq]
    exact (v).ruling (fun t => ((v).profile t.1).m t.2) _
  have y : stroke (w).p z 3 = difZ ((book).p vp lp) (z 3) 1 := by
    rw [show (w).p = _ from funext fun _ => g.momentum q]
    exact (v).ruling (fun t => ((v).profile t.1).p vp lp t.2) _
  have j : stroke (w).h z 3 = difZ ((book).h vp) (z 3) 1 := by
    rw [show (w).h = _ from funext fun _ => h_eq]
    exact (v).ruling (fun t => ((v).profile t.1).h vp t.2) _
  have k : stroke (w).amp z 3 = difZ (book).amp (z 3) 1 :=
    (v).ruling (fun t => ((v).profile t.1).amp t.2) _
  rw [x, y, j, k, g.momentum q, u_eq, h_eq]
  exact e

theorem conn_price : Price (w).slack ((w).conn z) := by
  have m₀ : Hol (w).m payload₀ := g.sight.m_form
  have p₀ : Hol (w).p payload₀ := g.sight.momentum
  have h₀ : Hol (w).h payload₀ := g.sight.h
  have b₀ : Hol (w).amp payload₀ := g.sight.amp
  rw [Window.conn, dm_eq (g.at_palm m₀), dv_eq (g.at_palm p₀), h_eq' (g.at_palm h₀)]
  suffices Price ((w).slack - 100 * 0) _ from this.mono (by simp)
  refine price_conn (g.line_zero q _ _) le_rfl ?_ ?_ ?_ ?_ ?_ ?_
    (g.transverse q m₀ (fun _ h => h.m_price))
    (g.transverse q p₀ (fun _ h => h.p_price))
    (g.transverse q h₀ (fun _ h => h.h_price))
    (g.transverse q b₀ (fun _ h => h.amp_exact.price))
  · rw [neg_zero]; exact g.u_price
  · rw [neg_zero]; exact g.p_price
  · rw [neg_zero]; exact g.h_price
  · rw [neg_zero]; exact g.amp_exact.price
  · exact g.amp_exact.low.inv
  · rw [neg_zero]; exact (g.b_exact q).price

/-- Approximation by the stroke along the ruling, for any TT quantity
satisfying the requisite width and price tests at the point. -/
theorem bow {y : MF} {n : ℝ} (h : Hol ((w).label y) reading₀)
    (hp : ∀ t ∈ reading₀, Price n ((w).label y t)) :
    Price (n + (w).slack) ((w).drive y z - stroke ((w).label y) z 3) := by
  rw [Window.drive, dv_eq (g.at_finger h),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ 3), smul_add, smul_smul,
    g.b_s q, one_smul, add_assoc, add_sub_cancel_left]
  have self := hp z (g.disc_finger mem_disc_self)
  refine Price.add ?_ (((g.conn_price q).mulVec self).mono (add_comm ..).le)
  rw [Finset.smul_sum]
  apply Price.sum
  intro j hj
  have vj := (g.u_price.mulVec g.p_price).apply j
  have dj := price_stroke h hp (g.stretch_gain q (Finset.mem_erase.mp hj).1)
  exact ((g.b_exact q).price.smul (vj.smul dj)).mono (by simp)

end Local

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Lyre.Skin
