module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave.Cashier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.EngineKilnClaspPacket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.FPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.ZoomDiff
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Star speeds and residues

Part of the axial jet prescription (ADS dann; cf F D7).

* Velocity: Pen velocity at and near observations.
* Detune: leading model in the presence of half metric and
  phase gradient estimates.
* Flight: gradient estimates from placement for actual packet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped XPay ZoomCalc.FPrice

open ZoomCalc
open scoped Matrix

/-! ## Velocity: Velocity near a slit query, in Penrose coordinates -/

namespace Velocity

open Place Geo Geo.Meridian

variable [Zoom]

section Ortho

variable (g : Geo.Mat K)

/-- Orthonormal frame components, given (minus) meridian
pairings b. -/
def orth (b : K4) :=
  ![b 1 / normT g + b 0 * (normT g / 2), -b 2, -b 3, b 1 / normT g - b 0 * (normT g / 2)]

variable {g} (h : IsOrtho g)
include h

theorem near (i) : 0.99 ≤ ortho g i i ∧ ortho g i i ≤ 1.01 := by
  have e := h.bound i i
  rw [Matrix.one_apply_eq, abs_le] at e
  constructor <;> linarith only [e]

theorem triad : Lamp.Triad g (ortho g) where
  gram := by
    rw [h.basis]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  axial := h.ez 0 (by decide)
  fiber₀ := ⟨h.et_x, h.et_y⟩
  fiber₁ := ⟨h.ez 2 (by decide), h.ez 3 (by decide)⟩
  tangent := h.ey
  positive i := (by norm_num : (0 : K) < 0.99).trans_le (near h i).1

omit h in
theorem top : ortho g 0 0 = (normT g)⁻¹ := by
  change et g 0 = _
  simp [et, stripZ, ez]

theorem norm_pos : 0 < normT g := by
  have p := (triad h).positive 0
  rwa [top, inv_pos] at p

theorem norm_exact : ExactPrice 0 (normT g) := by
  have p : ExactPrice 0 (ortho g 0 0) := by
    obtain ⟨l, u⟩ := near h 0
    refine ⟨exact_two.price.of_abs_le ?_, (exact_two.inv.low.of_abs_le ?_).mono (by simp)⟩
    · rw [abs_of_pos ((triad h).positive 0)]
      exact u.trans (by norm_num)
    · exact (le_trans (by norm_num) l).trans (le_abs_self _)
  simpa only [top, neg_zero, inv_inv] using p.inv

theorem forward_apply (neg i) :
    forward g neg 0 i = ((et g i) + sign neg * ey g i) / normT g := by
  unfold forward yaw Meridian.time
  rw [zero_mul, sub_zero, zero_smul, sub_zero, zero_pow (by decide), sub_zero]
  have e : root ((1 / normT g) ^ 2) = 1 / normT g :=
    K.sqrt_sq (one_div_pos.mpr (norm_pos h)).le
  rw [e, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem orth_eq (b) :
    Geo.frame g false *ᵥ (nullGram *ᵥ -b) = ortho g *ᵥ orth g b := by
  have e : nullGram *ᵥ -b = ![b 1, b 0, -b 2, -b 3] := by
    ext i
    fin_cases i <;> simp [nullGram, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [e]
  have ne := (norm_pos h).ne'
  ext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Geo.frame, counter, ortho, orth,
    forward_apply h, sign]
  field_simp
  ring

end Ortho

section
open scoped RealArith

variable [Request] [Design] [Forecast]

abbrev pitch (b : Book) := Ark.pitchCost b.yr

theorem exact_pi (b : Book) :
    ExactPrice (pitch b) b.dial.pi := Ark.pitch_price _

/-- The covector p measured (and negated) in the meridian frame.
Grid queries have a specific pattern here, enforcing nullness. -/
def view (b : Book) (u p) := -((mer b.ann u false)ᵀ *ᵥ p)

def pattern (b : Book) (r s : K) :=
  ![1, ((r ^ 2 + s ^ 2) / 2) / b.dial.pi ^ 2, r / b.dial.pi, s / b.dial.pi]

variable {b : Book} {u : KV 4}

structure Stand (b : Book) (u : KV 4) : Prop where
  ready : b.Ready
  band : u ∈ b.ann.pocketBand
  staff : Mer.Staff b.ann u false
  ortho : IsOrtho (b.ann.gPocket u)

theorem stand [StaffTheory] [OrthoTheory]
    (hb : b.Ready) (hu : u ∈ b.ann.pocketBand) :
    Stand b u where
  ready := hb
  band := hu
  staff := (StaffTheory.line hb.regular).staff hu false
  ortho := OrthoTheory.isOrtho {
    symm := hb.regular.pocket_symm hu
    bound := fun i j => by
      rw [show (Meridian.mink : Geo.Mat K) = keta 4 by ext i j; fin_cases i <;> fin_cases j <;> rfl]
      exact (hb.regular.close hu i j).trans (by norm_num) }

theorem pattern_price {r s} (hr : Price 0 r) (hs : Price 0 s) :
    Price (-2 * pitch b) (pattern b r s) := by
  intro i
  fin_cases i <;> simp [pattern] <;>
    fprice +goals [hr, hs, exact_pi b] <;> eprice [b.yr.pos]

namespace Stand

variable (h : Stand b u)
include h

local notation "M" => mer b.ann u false
local notation "X" => b.ann.pocketChart u

theorem tube : X ∈ b.ann.tube :=
  h.ready.regular.toCharted.into (q := b.ann.pocket u) h.band

theorem cart : Price (-b.w) (b.ann.gCart X) :=
  h.ready.regular.cart_reg.val _ h.tube _ mem_disc_self

theorem inv : Price (-b.w) (M⁻¹) := by
  have eq : M⁻¹ = nullGram * Mᵀ * b.ann.gCart X := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc, ← mul_assoc, ← h.staff.g_inv,
      Matrix.nonsing_inv_mul _ (h.ready.regular.cart_det h.tube).ne.isUnit]
  rw [eq]
  have cheap : Price 0 (nullGram : Geo.Mat K) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [nullGram] <;>
      first | exact .zero | exact .one
  have mp : Price 0 Mᵀ := fun i j => h.staff.price j i
  simpa using (cheap.mul mp).mul h.cart

theorem view_price {w} {p} (hp : Price w p) :
    Price w (view b u p) := by
  have mp : Price 0 Mᵀ := fun i j => h.staff.price j i
  simpa only [zero_add, view] using (mp.mulVec hp).neg

theorem draw (r s) :
    view b u ((Ark.string b.yr b.ann u).draw r s 0) = pattern b r s := by
  change -(Mᵀ *ᵥ (-M)ᵀ⁻¹ *ᵥ _) = _
  rw [add_zero, ← Matrix.neg_mulVec, ← Matrix.transpose_neg, Matrix.mulVec_mulVec]
  rw [Matrix.mul_nonsing_inv, Matrix.one_mulVec]
  · rfl
  rw [Matrix.det_transpose, Matrix.det_neg]
  exact ((isUnit_one.neg).pow _).mul h.staff.det.isUnit

theorem null {r s p} (e : view b u p = pattern b r s) :
    p ⬝ᵥ (b.ann.gCart X)⁻¹ *ᵥ p = 0 := by
  have m : Mᵀ *ᵥ p = -pattern b r s := (neg_eq_iff_eq_neg.mp e)
  rw [h.staff.g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, m,
    Matrix.mulVec_neg, neg_dotProduct_neg]
  simp [pattern, Matrix.mulVec, dotProduct, nullGram, Fin.sum_univ_four]
  ring

variable {r s : K} {p : K4}

theorem plain (e : view b u p = pattern b r s) (hr : Price 0 r) (hs : Price 0 s) :
    Ark.Plain b.yr p := by
  have m : Mᵀ *ᵥ p = -pattern b r s := (neg_eq_iff_eq_neg.mp e)
  constructor
  · have hp : (M⁻¹)ᵀ *ᵥ (-pattern b r s) = p := by
      rw [← m, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        Matrix.mul_nonsing_inv _ h.staff.det.isUnit, Matrix.transpose_one, Matrix.one_mulVec]
    have ip : Price (-b.w) (M⁻¹)ᵀ := fun i j => h.inv j i
    rw [← hp]
    exact (ip.mulVec (pattern_price hr hs).neg).mono (by
      rw [h.ready.width]; unfold Book.fare; eprice [b.yr.pos])
  · intro high
    have pv := h.view_price high.price
    rw [e] at pv
    exact ExactPrice.one.low ((show Price _ (1 : K) from pv 0).high
      (by rarith [Ark.pitch_pos b.yr]))

omit h in
theorem slant (e : view b u p = pattern b r s)
    (hr : Price (Ark.step b.yr) r) (hs : Price (Ark.step b.yr) s) :
    Ark.Slant b.yr b.ann u p := by
  unfold Ark.Slant
  rw [show Mᵀ *ᵥ p = -pattern b r s from neg_eq_iff_eq_neg.mp e]
  simp [pattern]
  refine ⟨?_, ?_, ?_⟩ <;> fprice +goals [hr, hs, exact_pi b] <;> eprice [b.yr.pos]

end Stand

/-- Near a query in meridian-frame components. -/
def aims (b : Book) (r s : K) (u p : K4) : Prop :=
  Price (b.i 18) (view b u p - pattern b r s)

/-- Changing deck representative does not change the components. -/
theorem aims_deck (h : Stand b u) {u' : K4} (hu' : u' ∈ b.ann.pocketBand)
    (e : b.ann.pocketChart u = b.ann.pocketChart u') (p) :
    view b u' p = view b u p := by
  rw [view, view, h.staff.deck hu' e]

theorem aims_near [ArcTheory] [StaffTheory]
    (h : Stand b u) (all : disc (3 * b.d) u ⊆ b.ann.pocketBand) {p r s}
    (e : view b u p = pattern b r s) (hr : Price 0 r) (hs : Price 0 s)
    {u' p'} (hu : Price (4 * b.d) (u' - u)) (hp : Price (b.i 20) (p' - p)) :
    aims b r s u' p' := by
  have t : u' ∈ disc (3 * b.d) u := hu.high (by eprice [b.yr.pos])
  have line := StaffTheory.line h.ready.regular
  have hol := (line.hol h.band false).mono (fun y (hy : y ∈ disc (3 * b.d) u) =>
    ⟨disc_anti (by rw [h.ready.width]; unfold Book.fare; eprice [b.yr.pos]) hy, all hy⟩)
  have mv := hol.price_sub_disc (fun _ hy => (line.staff (all hy) false).price) t mem_disc_self hu
  have py := (line.staff (all t) false).price
  rw [aims, ← e, view, view, ← neg_sub']
  refine Price.neg (Price.sub_trans (b := (mer b.ann u' false)ᵀ *ᵥ p) ?_ ?_)
  · rw [← Matrix.mulVec_sub]
    have y : Price 0 (mer b.ann u' false)ᵀ := fun i j => py j i
    exact (y.mulVec hp).mono (by eprice [b.yr.pos])
  · rw [← Matrix.sub_mulVec]
    have y : Price b.d ((mer b.ann u' false)ᵀ - (mer b.ann u false)ᵀ) :=
      fun i j => (mv j i).mono (by rarith)
    exact (y.mulVec (h.plain e hr hs).1).mono (by eprice [b.yr.pos])

end

variable [Request] [Design] [Forecast] {b : Book} (a : Atlas b)
variable (c : a.Cell) (u : K4)

def ruler : Ruler where
  g := b.ann.gCart (b.ann.pocketChart u)
  j := (a.paneUnit c)⁻¹ • a.paneJac c u
  n := a.paneUnit c • (a.paneJac c u)⁻¹
  δ := a.lamp.D

theorem ruler_hat (M) :
    (ruler a c u).hat M = Kiln.Form.metric.toGlass a c u M := by
  let J := Ruler.cast (a.paneJac c u)
  have e : Ruler.cast (ruler a c u).j = (↑((a.paneUnit c)⁻¹) : KC) • J := by
    ext i j : 1
    exact (algebraMap K KC).map_mul _ _
  change (Ruler.cast _)ᵀ * M * Ruler.cast _ = (↑((a.paneUnit c ^ 2)⁻¹) : KC) • (Jᵀ * M * J)
  rw [e, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← sq, ← inv_pow]
  push_cast
  rfl

/-- A Pen-frame observation point. -/
structure Here : Prop extends Stand b u where
  venue : a.Venue
  pane : a.Pane
  win : u ∈ a.window c
  tariff : a.Tariff

namespace Here

variable {a c u} (h : Here a c u)
include h

local notation "G" => a.lensAt c
local notation "A" => Glass.A G
local notation "L" => a.paneUnit c
local notation "R" => ruler a c u
local notation "D" => a.lamp.D
local notation "X" => Glass.back G u

theorem patch : X ∈ Glass.patch := (h.venue.lit c).into_back (by rw [h.venue.y_eq]; exact h.win)

theorem port : (G).port X = u := (h.venue.lit c).right (by rw [h.venue.y_eq]; exact h.win)

theorem unit_ne : L ≠ 0 := (h.pane.unit c).ne'

theorem size : ExactPrice b.d D := h.tariff.dilation

theorem good : (R).Good where
  det := (h.ready.regular.cart_det h.tube).ne.isUnit
  symm := h.ready.regular.cart_symm h.tube
  jn := by
    dsimp only [ruler]
    rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ h.unit_ne,
      Matrix.mul_nonsing_inv _ (h.pane.here h.win).det_ne.isUnit]
  ne := h.size.low.ne_zero

theorem metric :
    (R).B = (G).metric b.ann a.lamp X := by
  rw [Ruler.B, (h.pane.here h.win).metric]
  dsimp only [ruler]
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sq, inv_pow]

omit h [Request] [Design] [Forecast] in
theorem cheap_plane : Price 0 (Glass.plane : Geo.Mat K) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Glass.plane] <;> first | exact .zero | exact .one

theorem flat :
    Price (0.79 * b.d) ((R).B - Glass.plane) := by
  rw [h.metric]
  exact (h.venue.lit c).flat h.patch

theorem price : Price 0 (R).B := by
  simpa using ((h.flat.mono (by eprice [b.yr.pos])).add cheap_plane)

theorem flat_inv :
    Price (0.79 * b.d) ((R).B⁻¹ - Glass.plane) := by
  have sq : (Glass.plane : Geo.Mat K) * Glass.plane = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Glass.plane, Matrix.mul_apply, Fin.sum_univ_four]
  have low : ExactPrice 0 (Glass.plane : Geo.Mat K).det := by
    have e := congrArg Matrix.det sq
    rw [Matrix.det_mul, Matrix.det_one, ← pow_two] at e
    rcases sq_eq_one_iff.mp e with i | i
    · rw [i]; exact .one
    · rw [i]; exact ExactPrice.one.neg
  have m : EE.MatchPrice (0.79 * b.d) 0 (R).B Glass.plane :=
    ⟨h.price, cheap_plane, by rw [zero_add]; exact h.flat⟩
  have d := low.add (m.det.diff.high (by eprice [b.yr.pos]))
  rw [add_sub_cancel] at d
  have e := (m.invM d.low low.low).diff
  rwa [zero_add, Matrix.inv_eq_right_inv sq] at e

theorem price_inv : Price 0 (R).B⁻¹ := by
  simpa using ((h.flat_inv.mono (by eprice [b.yr.pos])).add cheap_plane)

local notation "F" => ortho (b.ann.gPocket u)
local notation "ν" => normT (b.ann.gPocket u)
local notation "J" => T.Glide.jac (Glass.port G) X
local notation "ρ" => Touch.Chart.ratio (Glass.tc G)
local notation "ℓ" => a.lamp

theorem beta_near : Price (0.9 * b.d) (beta a c - ν) := by
  have e := ((h.venue.lit c).across h.patch («F» := F) (by rw [h.port]; exact triad h.ortho)) 0 0
  change Price _ (A - ρ * F 0 0) at e
  rw [top] at e
  have t := (e.neg.mul (norm_exact h.ortho).price).div (h.tariff.A c).low
  rw [add_zero, sub_zero, neg_sub, sub_mul, mul_assoc, inv_mul_cancel₀ (norm_pos h.ortho).ne',
    mul_one, sub_div, mul_div_cancel_left₀ _ (h.tariff.A c).low.ne_zero] at t
  exact t

/-- Relate ruler velocity (at Cartesian p) to the meridian
components. J is the Jacobian from Glass/Pen coordinates
to pocket; H below continues to Cartesian. -/
theorem w_eq (p) :
    (R).w p =
      (ρ * D ^ 3) • ((J)⁻¹ *ᵥ F *ᵥ orth (b.ann.gPocket u) (view b u p)) := by
  let H := T.Glide.jac b.ann.pocketChart u
  have vel :
      (R).g⁻¹ *ᵥ p = b.ann.pocketUnit⁻¹ • (H *ᵥ F *ᵥ orth (b.ann.gPocket u) (view b u p)) := by
    rw [← orth_eq h.ortho, view, neg_neg]
    change (b.ann.gCart _)⁻¹ *ᵥ p = _
    rw [h.staff.g_inv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    conv => lhs; rw [mer, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    rfl
  have ch : (a.paneJac c u)⁻¹ * H = (J)⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    rw [mul_assoc, ← show a.paneJac c u = H * J from (h.pane.here h.win).chain,
      Matrix.nonsing_inv_mul _ (h.pane.here h.win).det_ne.isUnit]
  rw [Ruler.w, vel]
  dsimp only [ruler]
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul,
    Matrix.mulVec_mulVec, ch]
  congr 1
  have ne := h.tariff.unit_low.ne_zero
  rw [mul_assoc]
  change D * (ρ * b.ann.pocketUnit * D ^ 2 * b.ann.pocketUnit⁻¹) = _
  field_simp

theorem tilt : Price (2 * b.d / 5) (ℓ).h := by
  unfold Lamp.h
  fprice +goals [h.venue.clear.price]
  eprice [b.yr.pos]

theorem k_near : Price (4 * b.d / 5) ((ℓ).k - 1) := by
  have tp := h.tilt.pow 2
  have id : (ℓ).k ^ 2 = 1 - (ℓ).h ^ 2 := K.sq_sqrt (by
    rw [sub_nonneg]
    have ha : High 0 ((ℓ).h ^ 2) := tp.high (by eprice [b.yr.pos])
    by_contra! t
    exact ExactPrice.one.low (ha.of_abs_le (by rw [abs_one]; exact t.le.trans (le_abs_self _))))
  have low : Low 0 ((ℓ).k + 1) := ExactPrice.one.low.of_abs_le (by
    rw [abs_one]
    exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  have e : (ℓ).k - 1 = -((ℓ).h ^ 2) / ((ℓ).k + 1) := by
    rw [eq_div_iff low.ne_zero, mul_comm, ← sq_sub_sq, id]
    ring
  rw [e]
  exact (tp.neg.div low).mono (by eprice [b.yr.pos])

theorem k : ExactPrice 0 (ℓ).k := by
  simpa using ExactPrice.one.add (h.k_near.high (by eprice [b.yr.pos]))

variable {p : K4}

/-- Leading velocity components for bounded observations. -/
private theorem velocity_unit (pv : Price 0 (view b u p)) :
    Price (2 * b.d / 5) ((R).w p 0 - view b u p 0 * beta a c) ∧
    Price (2 * b.d / 5) ((R).w p 1 / D - -view b u p 2) ∧
    Price (2 * b.d / 5) ((R).w p 2 / D - -view b u p 3) ∧
    Price 0 ((R).w p 3 / D ^ 2) := by
  let v := orth (b.ann.gPocket u) (view b u p)
  have cheap : Price 0 v := by
    intro i
    fin_cases i <;> simp [v, orth] <;> fprice [norm_exact h.ortho, pv]
  let z := (J)⁻¹ *ᵥ F *ᵥ v
  have w (i) : (R).w p i = (ρ * D ^ 3) * z i := by rw [h.w_eq]; rfl
  have wd (i) : (R).w p i / D = ρ * (D ^ 2 * z i) := by
    rw [w, div_eq_iff h.size.low.ne_zero]; ring
  have ee := (h.venue.lit c).velocity («F» := F) h.patch
    (by rw [h.port]; exact triad h.ortho) cheap
  have gap : 2 * b.d / 5 ≤ 0.9 * b.d := by eprice [b.yr.pos]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [w, mul_assoc]
    refine Price.sub_trans (b := v 0 + (ℓ).h * v 1 - (ℓ).k * v 3)
      ((ee 0).mono gap) ?_
    -- Leading component uses cancellation (bad component in v canceled between v0,v3).
    have e : v 0 - v 3 = view b u p 0 * ν := by simp [v, orth]; ring
    rw [show _ - _ = (ℓ).h * v 1 - ((ℓ).k - 1) * v 3 - view b u p 0 * (beta a c - ν) by
      rw [mul_sub, ← e]; ring]
    fprice +goals [cheap, pv, h.tilt, h.k_near, h.beta_near]
    eprice [b.yr.pos]
  · rw [wd]
    change Price _ (_ - v 1)
    refine Price.sub_trans (b := v 1 + (ℓ).h * v 3 / (ℓ).k)
      ((ee 1).mono gap) ?_
    rw [add_sub_cancel_left]
    fprice +goals [cheap, h.tilt, h.k]
    eprice [b.yr.pos]
  · rw [wd]; exact (ee 2).mono gap
  · rw [w, show _ / _ = ρ * (D * z 3) by rw [div_eq_iff (pow_ne_zero 2 h.size.low.ne_zero)]; ring]
    have t : Price (0.9 * b.d) (ρ * (D * z 3) - v 3 / (ℓ).k) := ee 3
    rw [← sub_add_cancel (ρ * (D * z 3)) (v 3 / (ℓ).k)]
    fprice +goals [t, cheap, h.k]
    eprice [b.yr.pos]

theorem w_price (pv : Price 0 (view b u p)) : Price 0 ((R).w p) := by
  obtain ⟨a0, a1, a2, a3⟩ := h.velocity_unit pv
  intro i
  have d := h.size
  fin_cases i
  · have t := pv 0
    have k := beta_exact _ h.venue h.tariff c
    simpa using Price.add (a0.mono (by eprice [b.yr.pos]))
      ((t.mul k.price).mono (show 0 ≤ _ by simp))
  · have t := Price.add (a1.mono (by eprice [b.yr.pos])) (pv 2).neg
    rw [sub_add_cancel] at t
    simpa [d.low.ne_zero] using (t.mul d.price).mono (show 0 ≤ _ by eprice [b.yr.pos])
  · have t := Price.add (a2.mono (by eprice [b.yr.pos])) (pv 3).neg
    rw [sub_add_cancel] at t
    simpa [d.low.ne_zero] using (t.mul d.price).mono (show 0 ≤ _ by eprice [b.yr.pos])
  · simpa [d.low.ne_zero] using
      (a3.mul (d.price.pow 2)).mono (show 0 ≤ _ by eprice [b.yr.pos])

/-- Uniform crude Jacobian-inverse price with the factor D.
Read off by probing basis directions on the velocity. -/
theorem w_matrix_price :
    Price (-b.w) (D • (R).n) := by
  have wt : Price 0 (D • ((R).n * (R).g⁻¹)) := by
    intro i j
    have hp : Price 0 (Pi.single j 1 : K4) := by
      intro k; rw [Pi.single_apply]; split
      · exact .one
      · exact .zero
    have g := h.w_price (h.view_price hp) i
    rw [Ruler.w, Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at g
    exact g
  have m := wt.mul (show Price (-b.w) (R).g from h.cart)
  rwa [Matrix.smul_mul, mul_assoc, Matrix.nonsing_inv_mul _ h.good.det, mul_one, zero_add] at m

theorem kick_price {fee : ℝ} {k : K4} (pk : Price fee k) :
    Price (-b.w + fee) ((R).kick k) := by
  rw [Ruler.kick, ← Matrix.smul_mulVec]
  exact Price.mulVec (fun i j => h.w_matrix_price j i) pk

theorem velocity {x : ℝ} (pv : Price x (view b u p)) :
    Price (2 * b.d / 5 + x) ((R).w p 0 - view b u p 0 * beta a c) ∧
    Price (2 * b.d / 5 + x) ((R).w p 1 / D - -view b u p 2) ∧
    Price (2 * b.d / 5 + x) ((R).w p 2 / D - -view b u p 3) ∧
    Price x ((R).w p 3 / D ^ 2) := by
  have vw : view b u (mon (-x) • p) = mon (-x) • view b u p := by
    rw [view, view, Matrix.mulVec_smul, smul_neg]
  have hh := h.velocity_unit (p := mon (-x) • p)
    (by rw [vw]; simpa using (Price.mon (-x)).smul pv)
  simp only [Ruler.w_smul, vw, Pi.smul_apply, smul_eq_mul, mul_assoc (mon (-x)),
    mul_div_assoc (mon (-x)), ← mul_neg, ← mul_sub] at hh
  have strip {y fee} (t : Price fee (mon (-x) * y)) : Price (fee + x) y := by
    simpa [mon_neg, (mon_pos _).ne', add_comm] using (Price.mon x).mul t
  exact ⟨strip hh.1, strip hh.2.1, strip hh.2.2.1, by simpa using strip hh.2.2.2⟩

end Here

/-- Focused velocity. -/
structure Focus (r s : K) (p) : Prop where
  lead : Price (b.i 16) ((ruler a c u).w p 0 - beta a c)
  axial : Price (b.i 16) ((ruler a c u).w p 1 / a.scale - -r)
  depth : Price (b.i 16) ((ruler a c u).w p 2 / a.scale - -s)
  angle : Price (1.9 * b.d) ((ruler a c u).w p 3)

variable {a c u} {p : K4} {r s : K} {z : Fin 4}

private theorem trans (h : Here a c u) (x y : K)
    (h₁ : Price (2 * b.d / 5 + -2 * pitch b) ((ruler a c u).w p z / a.lamp.D - -x))
    (h₂ : Price (b.i 18) (x - y / b.dial.pi)) :
    Price (b.i 16) ((ruler a c u).w p z / a.scale - -y) := by
  have hp := (exact_pi b).low.ne_zero
  have e : (ruler a c u).w p z / a.scale - -y =
      (((ruler a c u).w p z / a.lamp.D - -x) - (x - y / b.dial.pi)) * b.dial.pi := by
    have := h.size.low.ne_zero
    unfold Atlas.scale
    field_simp
    ring
  rw [e]
  fprice +goals [h₁, h₂, exact_pi b]
  eprice [b.yr.pos]

theorem Here.focus (h : Here a c u) (e : aims b r s u p)
    (hr : Price 0 r) (hs : Price 0 s) :
    Focus a c u r s p := by
  have pv := pattern_price (b := b) hr hs
  unfold aims at e
  have pv' := Price.add (e.mono (by eprice [b.yr.pos])) pv
  rw [sub_add_cancel] at pv'
  obtain ⟨a0, a1, a2, a3⟩ := h.velocity pv'
  refine ⟨?_, trans h _ _ a1 (e 2), trans h _ _ a2 (e 3), ?_⟩
  · have l := beta_exact _ h.venue h.tariff c
    have t : Price (b.i 18) (view b u p 0 - 1) := e 0
    refine Price.sub_trans (a0.mono (by eprice [b.yr.pos])) ?_
    rw [← sub_one_mul]
    exact (t.mul l.price).mono (by eprice [b.yr.pos])
  · simpa [h.size.low.ne_zero] using
      (a3.mul (h.size.pow 2).price).mono (show 1.9 * b.d ≤ _ by xpay b.yr.pos [])

/-- Getting the patch-sized disc needed for moving a query. -/
theorem win_near (h : Here a c u) :
    disc (3 * b.d) u ⊆ a.window c := by
  intro x hx
  have t := High.price hx
  exact ⟨by simpa using (((show Price (3 * b.d) (x 2 - u 2) from t 2).mono
    (by eprice [b.yr.pos])).add h.win.1),
    Price.sub_trans ((t 3).mono (by eprice [b.yr.pos])) h.win.2⟩

end Velocity

/-! ## Detune: Local prices and residues for the pole -/

section Detune

open Place Transport Velocity
section

variable [Request] [Design]

abbrev half := side dims

theorem split_nonempty (i) : (half i).Nonempty :=
  Finset.card_pos.mp ((by decide : 0 < 2).trans_le (side_size _ _))

def splitPair : Pair Part where
  left := half 0
  right := half 1
  proper_left := ⟨split_nonempty 0, fun h =>
    (split_nonempty 1).ne_empty (by rw [show half 1 = (half 0)ᶜ from rfl, h]; simp)⟩
  proper_right := ⟨split_nonempty 1, fun h =>
    (split_nonempty 0).ne_empty (by simpa using congrArg (·ᶜ) (show (half 0)ᶜ = _ from h))⟩
  disj := disjoint_compl_right (α := Finset Part) (a := half 0)
  cover i := (em (i ∈ half 0)).imp_right Finset.mem_compl.mpr

theorem split_half (i) : splitPair.Half (half i) := by
  fin_cases i
  · exact .inl rfl
  · exact .inr rfl

end

variable [Request] [Design] [Forecast] [Zoom] {b : Book}

abbrev error (b : Book) := b.i 42

variable [E.Size] {o : Office b}

/-- A grid query in a positive transaction. -/
structure Query (o : Office b) extends Shot o where
  r₁ : K
  r₂ : K
  sr : Price (Ark.step b.yr) r₁
  ss : Price (Ark.step b.yr) r₂

namespace Query
variable (q : Query o)

abbrev p₀ := q.momentum q.r₁ q.r₂
abbrev ray := Display.ray o.a q.c q.d q.p
abbrev charge := Reserve.charge o.a q.t

abbrev gain := beta o.a q.c
abbrev drift := Display.drift o.a q.c q.d q.p q.r₁ q.r₂
abbrev norm2 := Display.norm2 o.a q.c q.d q.p
abbrev den := q.gain * q.charge - q.drift
abbrev fuse := spark o.a q.c q.d q.p

theorem price_r : Price 0 q.r₁ := q.sr.mono (Ark.step_pos _).le
theorem price_s : Price 0 q.r₂ := q.ss.mono (Ark.step_pos _).le
theorem read : Display.Ready o.a q.c q.d := q.r.ready q.purpose

theorem gain_exact : ExactPrice 0 q.gain := by
  rw [gain, ← q.chest.solvent.beta]
  exact q.r.beta_exact q.c

theorem charge_exact : ExactPrice 0 q.charge :=
  q.r.exact_charge q.chest.pane q.tray

theorem ray_Z : Price 0 (q.ray 1) :=
  (q.read.exactZ _ q.r.rates).price.mono q.r.rates.narrow

theorem ray_X : Price 0 (q.ray 2) := (q.read.exactX _ q.r.rates).price

theorem den_exact : ExactPrice 0 q.den := by
  have h : Price (Ark.step b.yr) q.drift := by
    exact (Price.add (q.ray_Z.mul q.sr) (q.ray_X.mul q.ss)).mono (by simp)
  simpa [den, sub_eq_add_neg] using
    (show ExactPrice 0 (q.gain * q.charge) by simpa using q.gain_exact.mul q.charge_exact).add
      (h.neg.high (Ark.step_pos _))

theorem norm_price : Price 0 q.norm2 := (q.read.norm2 _ q.r.rates).price
theorem filament : Filament o.a q.c q.d q.p := q.read.filament _

/-- Total launch fee and slightly cheaper additive transport fee. -/
def faceSum (I : Finset Part) := ∑ i ∈ I, face q.d q.q i

def fee (I : Finset Part) := q.faceSum I - I.card * (300 * error b)

theorem total : q.faceSum Finset.univ = 4 * Q b + (q.q - Reserve.loss b) := face_sum ..

theorem fee_add {U V : Finset Part} (d : Disjoint U V) :
    q.fee (U ∪ V) = q.fee U + q.fee V := by
  simp only [fee, faceSum, Finset.sum_union d, Finset.card_union_of_disjoint d,
    Nat.cast_add, add_mul]
  abel

theorem fees (I : Finset Part) : q.faceSum I - 0.01 * b.d ≤ q.fee I := by
  have h : (I.card : ℝ) ≤ Rung.order :=
    Nat.cast_le.mpr ((Finset.card_le_univ _).trans (by rw [ZMod.card]; exact le_rfl))
  have p : 0 ≤ 300 * error b := by eprice [b.yr.pos]
  refine sub_le_sub_left ((mul_le_mul_of_nonneg_right h p).trans ?_) _
  eprice [b.yr.pos]

theorem cheap {I : Finset Part} (i : I.Nonempty) :
    q.fee I + 200 * error b ≤ q.faceSum I - b.i 40 := by
  unfold fee
  have h : (1 : ℝ) ≤ I.card := by exact_mod_cast i.card_pos
  have p : 0 ≤ 300 * error b := by eprice [b.yr.pos]
  have t : 200 * error b + b.i 40 ≤ (I.card : ℝ) * (300 * error b) :=
    (le_mul_of_one_le_left p h).trans' (by eprice [b.yr.pos])
  linarith only [t]

end Query

/-- Sign of a half. -/
def wing : Fin 2 → K := ![1, -1]

omit [Request] [Design] [Forecast] [E.Size] in
theorem wing_sq (i) : wing i ^ 2 = 1 := by fin_cases i <;> simp [wing]

omit [Request] [Design] [Forecast] [E.Size] in
theorem wing_exact (i) : ExactPrice 0 (wing i) := by
  fin_cases i
  · exact .one
  · exact ExactPrice.one.neg

omit [Request] [Design] [Forecast] [E.Size] in
theorem wing_cross {i j} (n : i ≠ j) : wing i * wing j = -1 := by
  fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | simp [wing]

namespace Query

variable (q : Query o)

/-- Normalized phase covector tests in the Pen frame. -/
structure Flight (k : Finset Part → K4) : Prop where
  price {I} : Proper I → Price 0 (k I)
  low {I} : Proper I → ¬ splitPair.Half I → Low (b.i 29) (k I 0)
  half (i) :
    Price (b.i 12) (k (half i) 0 / o.a.scale - wing i * q.charge) ∧
    Price (b.i 12) (k (half i) 1 - wing i * q.ray 1) ∧
    Price (b.i 12) (k (half i) 2 - wing i * q.ray 2)

abbrev frame (u) := ruler o.a q.c u

/-- Tests at a momentum p and pocket representative u near
an observation. Together they give divisor price in Pen and
a leading divisor with sufficient accuracy for the half sets. -/
structure Seen (u : K4) (p : K4) (k) : Prop extends
    Here o.a q.c u, Velocity.Focus o.a q.c u q.r₁ q.r₂ p where
  flight : q.Flight k

omit [E.Size] in
/-- Products at the retained scale. -/
private theorem approx_mul {x y x' y' : K}
    (px : Price 0 x) (py : Price 0 y) (dx : Price (b.i 11) (x - x'))
    (dy : Price (b.i 11) (y - y')) : Price (b.i 11) (x * y - x' * y') := by
  have px' : Price 0 x' := by
    simpa using px.sub (dx.mono (by eprice [b.yr.pos]))
  rw [show _ - _ = (x - x') * y + x' * (y - y') by ring]
  exact .add ((dx.mul py).mono (by simp)) ((px'.mul dy).mono (by simp))

/-- Normalized half divisor. -/
def ratio (u p : K4) (k : Finset Part → K4) (i) :=
  (q.frame u).gap p (k (half i)) / (2 * o.a.scale)

namespace Seen

variable {q} {u p : K4} {k : Finset Part → K4} (h : q.Seen u p k)
include h

local notation "R" => frame q u
local notation "W" => Ruler.w R p
local notation "s" => o.a.scale
local notation "ε" => error b

theorem scale : ExactPrice (Q b) s := h.tariff.scale
theorem scale_ne : s ≠ 0 := h.scale.low.ne_zero

theorem priceW₀ : ExactPrice 0 (W 0) := by
  simpa [gain] using q.gain_exact.add (h.lead.high (by eprice [b.yr.pos]))

theorem axial_price : Price 0 (W 1 / s) :=
  sub_add_cancel (W 1 / s) (-q.r₁) ▸ Price.add
    (h.axial.mono (by eprice [b.yr.pos])) q.price_r.neg

theorem depth_price : Price 0 (W 2 / s) :=
  sub_add_cancel (W 2 / s) (-q.r₂) ▸ Price.add
    (h.depth.mono (by eprice [b.yr.pos])) q.price_s.neg

theorem priceWT {i} (n : i ≠ 0) : Price (Q b) (W i) := by
  fin_cases i
  · exact (n rfl).elim
  · simpa [h.scale_ne] using h.axial_price.mul h.scale.price
  · simpa [h.scale_ne] using h.depth_price.mul h.scale.price
  · exact h.angle.mono (by xpay b.yr.pos [])

theorem priceW : Price 0 W := by
  intro i
  rcases eq_or_ne i 0 with rfl | n
  · exact h.priceW₀.price
  · exact (h.priceWT n).mono (by eprice [b.yr.pos])

theorem k₀ (i) : Price 0 (k (half i) 0 / s) :=
  sub_add_cancel (k (half i) 0 / s) (wing i * q.charge) ▸ Price.add
    ((h.flight.half i).1.mono (by eprice [b.yr.pos]))
    (by simpa using (wing_exact i).price.mul q.charge_exact.price)

theorem k₀_price (i) : Price (Q b) (k (half i) 0) := by
  simpa [h.scale_ne] using (h.k₀ i).mul h.scale.price

theorem k_price (i) : Price 0 (k (half i)) := h.flight.price (split_half i).proper

variable {I : Finset Part}

theorem sharp (hi : Proper I) : Price 0 ((R).sharp (k I)) := by
  simpa [Ruler.sharp] using h.price_inv.mulVec (h.flight.price hi)

theorem covector (hi : Proper I) : Price (-ε) ((R).kick (k I)) :=
  (h.kick_price (h.flight.price hi)).mono (by
    rw [h.ready.width]; unfold Book.fare; eprice [b.yr.pos])

/-- Nonexceptional proper speed stays separated. -/
theorem swift (hi : Proper I) (n : ¬ splitPair.Half I) :
    Low ε ((R).gap p (k I)) := by
  have l := h.priceW₀.low.mul (h.flight.low hi n)
  have err : Price (Q b) ((W ⬝ᵥ k I) - W 0 * k I 0) := by
    rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), add_sub_cancel_left]
    exact .sum fun i a => ((h.priceWT (Finset.mem_erase.mp a).1).mul
      (h.flight.price hi i)).mono (by simp)
  have low := l.add (err.high (by eprice [b.yr.pos]))
  rw [add_sub_cancel] at low
  exact (exact_two.low.mul low).mono (by eprice [b.yr.pos])

theorem ratio_near (i) : Price (b.i 11) (q.ratio u p k i - wing i * q.den) := by
  obtain ⟨t, z, x⟩ := h.flight.half i
  let l := k (half i)
  have e₁ : q.ratio u p k i =
      W 0 * (l 0 / s) + W 1 / s * l 1 + W 2 / s * l 2 + W 3 / s * l 3 := by
    rw [ratio, Ruler.gap, dotProduct, Fin.sum_univ_four]
    change 2 * (W 0 * l 0 + W 1 * l 1 + W 2 * l 2 + W 3 * l 3) / _ = _
    have := h.scale_ne
    field_simp
  have e₂ : wing i * q.den =
      q.gain * (wing i * q.charge) +
        -q.r₁ * (wing i * q.ray 1) + -q.r₂ * (wing i * q.ray 2) := by
    unfold den drift Display.drift ray
    ring
  rw [e₁, e₂, add_sub_right_comm, add_sub_add_comm, add_sub_add_comm]
  have g₁ : b.i 11 ≤ b.i 12 := by eprice [b.yr.pos]
  have g₂ : b.i 11 ≤ b.i 16 := by eprice [b.yr.pos]
  refine Price.add (.add (.add ?_ ?_) ?_)
    (((h.angle.div h.scale.low).mul (h.k_price i 3)).mono
      (le_trans (b := 0.1 * b.d) (by eprice [b.yr.pos]) (by xpay b.yr.pos [])))
  · exact approx_mul h.priceW₀.price (h.k₀ i) (h.lead.mono g₂) (t.mono g₁)
  · exact approx_mul h.axial_price (h.k_price i 1) (h.axial.mono g₂) (z.mono g₁)
  · exact approx_mul h.depth_price (h.k_price i 2) (h.depth.mono g₂) (x.mono g₁)

theorem ratio_exact (i) : ExactPrice 0 (q.ratio u p k i) := by
  simpa using ((wing_exact i).mul q.den_exact).add
    ((h.ratio_near i).high (by eprice [b.yr.pos]))

theorem speed {I} (hi : Proper I) : Low (b.d + error b) ((R).gap p (k I)) := by
  by_cases n : splitPair.Half I
  · obtain ⟨i, rfl⟩ : ∃ i, I = half i := n.elim (fun e => ⟨0, e⟩) (fun e => ⟨1, e⟩)
    have r := exact_two.low.mul h.scale.low
    rw [← div_mul_cancel₀ ((R).gap _ _) r.ne_zero]
    exact ((h.ratio_exact i).low.mul r).mono (by eprice [b.yr.pos])
  exact (h.swift hi n).mono (by eprice [b.yr.pos])

/-- Leading inner product of opposite half covectors. -/
theorem cross {i j} (n : i ≠ j) :
    Price (b.i 11)
      (-((R).sharp (k (half i)) ⬝ᵥ k (half j)) - q.norm2) := by
  let v := k (half i)
  let w := k (half j)
  have flat : Price (b.i 11)
      ((R).sharp v ⬝ᵥ w - (Glass.plane *ᵥ v) ⬝ᵥ w) := by
    rw [Ruler.sharp, ← sub_dotProduct, ← Matrix.sub_mulVec]
    exact .sum fun t _ => (((h.flat_inv.mulVec (h.k_price i)) t).mul
      (h.k_price j t)).mono (by eprice [b.yr.pos])
  have wp : -q.norm2 =
      (wing i * q.ray 1) * (wing j * q.ray 1) +
      (wing i * q.ray 2) * (wing j * q.ray 2) := by
    unfold norm2 Display.norm2 ray
    rw [← neg_one_mul, ← wing_cross n]; ring
  rw [← neg_sub_neg, wp, neg_neg]
  refine Price.sub_symm (Price.sub_trans flat ?_)
  have e : (Glass.plane *ᵥ v) ⬝ᵥ w =
      -(v 3 * w 0) - v 0 * w 3 + (v 1 * w 1 + v 2 * w 2) := by
    simp [Matrix.mulVec, Glass.plane, dotProduct, Fin.sum_univ_four]
    ring
  rw [e, add_sub_assoc, add_sub_add_comm]
  have bd : b.i 11 ≤ b.i 12 := by eprice [b.yr.pos]
  exact .add
    (.sub (((h.k_price i 3).mul (h.k₀_price j)).neg.mono (by eprice [b.yr.pos]))
      (((h.k₀_price i).mul (h.k_price j 3)).mono (by eprice [b.yr.pos])))
    (.add (approx_mul (h.k_price i 1) (h.k_price j 1)
      ((h.flight.half i).2.1.mono bd) ((h.flight.half j).2.1.mono bd))
      (approx_mul (h.k_price i 2) (h.k_price j 2)
        ((h.flight.half i).2.2.mono bd) ((h.flight.half j).2.2.mono bd)))

theorem pokeD (i j) :
    Price (2 * b.d - error b) ((R).gap ((R).kick (k (half i))) (k (half j))) := by
  rw [h.good.gap_kick]
  have e : Price 0 ((R).sharp (k (half i)) ⬝ᵥ k (half j)) :=
    Price.sum fun t _ => ((h.sharp (split_half i).proper t).mul (h.k_price j t)).mono (by simp)
  exact ((exact_two.price.mul (h.size.price.pow 2)).mul e).mono (by eprice [b.yr.pos])

end Seen

/-! ### Setting up a local resonating series -/

abbrev hum (b : Book) := Rung.freq * b.d
abbrev humPlus (b : Book) := hum b + 3 * b.d

def tube : Tube := ⟨(q.X, q.p₀), 0.75 * hum b, b.i 20⟩
abbrev center := q.tube.center
abbrev pad := disc q.tube.x q.X

def freq := o.a.freq (Latch.node q.d q.p)

theorem freq_price (t : o.a.Tariff) :
    Price (-hum b - b.i 19) q.freq :=
  t.base.price.mul (t.boost_price _)

theorem freq_low (t : o.a.Tariff) :
    Low (-hum b) q.freq :=
  (t.base.low.mul (t.boost_low _)).mono (by simp)

def carrier : KC := KC.I * ↑(q.freq / (o.a.paneUnit q.c * o.a.lamp.D))

/-- Local data in a coherent exposed slot, using Cartesian space
`X` as independent variable; the chosen pocket representative
`rep X` is close to the cell. `k` covectors in Pen,
`Kcart` the corresponding slowed Cartesian covectors.
`Y` is the metric in Pen **including** the oscillation.
`coal` per-leg leading responses (also with oscillation).
-/
structure Station (_q : Query o) where
  raw : Transport.Series Part
  rep : K4 → K4
  k : K4 → Finset Part → K4
  strip : Finset Part → Row
  Y : K4 → Finset Part → KM
  coal : Part → KC

namespace Station

variable {q} (t : q.Station)

abbrev frame (X) := q.frame (t.rep X)
abbrev Kcart (I X) := (t.frame X).kick (t.k X I)

def scale : Scale Part where
  pair := splitPair
  tube := q.tube
  c := q.carrier
  k I z := t.Kcart I z.1
  rate I z := (t.frame z.1).gap z.2 (t.k z.1 I)
  strip := t.strip
  ε := error b
  d := b.d
  T := humPlus b
  fee := q.fee

abbrev fire (I : Finset Part) := ∏ i ∈ I, t.coal i

/-- Hypotheses for the slot-level pole model. -/
structure Sound : Prop where
  seen {z} : z ∈ q.tube.set → q.Seen (t.rep z.1) z.2 (t.k z.1)
  curve {X} : X ∈ q.pad → Nonempty ((t.frame X).Curve (t.Y X) t.raw.H X)
  priceY {X} : X ∈ q.pad → ∀ {I : Finset Part}, I.Nonempty →
    Price (q.faceSum I - b.i 40) (t.Y X I)
  slice {X} : X ∈ q.pad → ∀ {I : Finset Part}, I.Nonempty → splitPair.Simple I →
    ∀ j, t.Y X I 0 j = 0 ∧ t.Y X I j 0 = 0
  coal (i) : Price (face q.d q.q i) (t.coal i)
  halfY (i) :
    Price (q.faceSum (half i) + b.i 11)
      (t.Y q.X (half i) 0 0 + (q.fuse i : KC) * t.fire (half i))
  phase {I} : Proper I → Transport.Strip q.tube q.carrier (t.scale.k I) (t.strip I)
  holK {I} : Proper I → Hol (t.Kcart I) q.pad
  ground : Hol (t.raw.H ∅) q.tube.set
  twistH {I} : Proper I → Hol (fun z => t.strip I z * t.raw.H I z) q.tube.set
  twistG {I} : Proper I → ∀ ℓ, Hol (fun z => t.strip I z * t.raw.G I ℓ z) q.tube.set
  bound {I} : Proper I → ∀ ℓ, ∃ x, q.tube.Costs x (t.raw.G I ℓ)
  equation {z} : z ∈ q.tube.set → t.raw.Carries z

theorem rate_poke [ArcTheory] (I J z) :
    poke (t.scale.rate I) z (t.scale.k J z) =
      ↑((t.frame z.1).gap (t.Kcart J z.1) (t.k z.1 I)) :=
  Ruler.gap_poke _ (fun _ => rfl) _

namespace Sound

variable {t} (h : t.Sound)
include h

local notation "X₀" => Shot.X q.toShot
local notation "p₀" => p₀ q

theorem atCenter : q.Seen (t.rep X₀) p₀ (t.k X₀) := h.seen q.tube.mem

theorem carrier :
    Price (-humPlus b - error b) q.carrier ∧ Low (-humPlus b + error b) q.carrier := by
  have n := h.atCenter
  have hi := n.pane.unit_price q.c
  have lo := n.pane.unit_low q.c
  rw [n.ready.width] at hi lo
  unfold Query.carrier
  constructor
  · exact (ExactPrice.I.price.mul ((q.freq_price n.tariff).div (lo.mul n.size.low)).ofK).mono
      (by unfold Book.fare; eprice [b.yr.pos])
  · exact (ExactPrice.I.low.mul ((q.freq_low n.tariff).div (hi.mul n.size.price)
      (lo.mul n.size.low).ne_zero).ofK).mono
      (by unfold Book.fare; eprice [b.yr.pos])

omit h [E.Size] in
theorem widths :
    0 < error b ∧ 1000 * error b ≤ b.d ∧
      0.75 * hum b + 30 * b.d ≤ humPlus b ∧ b.i 20 ≤ error b :=
  ⟨by eprice [b.yr.pos], by eprice [b.yr.pos], by xpay b.yr.pos [], by eprice [b.yr.pos]⟩

theorem pen {z} (hz : z ∈ q.tube.set) :
    (t.frame z.1).Perused splitPair b.d (error b) q.fee (t.Y z.1) t.raw.H z :=
  let n := h.seen hz
  have cheap : -error b ≤ 0 := neg_nonpos.mpr widths.1.le
  { good := n.good
    curve := h.curve hz.1
    pos := widths.1
    gap := widths.2.1
    size := n.size.low
    add := q.fee_add
    pen := n.price.mono cheap
    inv := n.price_inv.mono cheap
    vel := n.priceW.mono cheap
    tail hn := (n.priceWT hn).mono (by eprice [b.yr.pos])
    price i := (h.priceY hz.1 i).mono (q.cheap i)
    slice := h.slice hz.1 }

theorem resonance [ArcTheory] : Resonates t.scale t.raw where
  positive := widths.1
  gap := widths.2.1
  width := widths.2.2.1
  momentum := widths.2.2.2
  add := q.fee_add
  carrier := h.carrier.1
  low := h.carrier.2
  covector i hz := (h.seen hz).covector i
  ident _ hz := (h.pen hz).ident _
  speed i hz := ((h.seen hz).speed i).ofK
  fast i n hz := ((h.seen hz).swift i n).ofK
  ground := h.ground
  phase := h.phase
  twistH := h.twistH
  twistG := h.twistG
  bound := h.bound
  equation := h.equation
  base := fun _ hz => (h.pen hz).base
  rough i := fun _ hz => (h.pen hz).rough i
  simple i w := fun _ hz => (h.pen hz).simple i w
  pokeH i j _ := (h.pen q.tube.mem).pokeH i.proper.1
    ((h.atCenter.sharp j.proper).mono (neg_nonpos.mpr widths.1.le))
  pokeD i j _ := by
    rw [t.rate_poke]
    rcases i with rfl | rfl <;> rcases j with rfl | rfl
    · exact (h.atCenter.pokeD 0 0).ofK
    · exact (h.atCenter.pokeD 1 0).ofK
    · exact (h.atCenter.pokeD 0 1).ofK
    · exact (h.atCenter.pokeD 1 1).ofK
  holD {I} i := by
    have k : Hol (t.scale.k I) q.tube.set :=
      (h.holK i.proper).comp Hol.id.fst (fun _ hz => hz.1)
    exact ((h.ground.hol_difZ q.tube.wide).comp (.pair .id (.pair (.const 0) k))
      (fun _ hz => ⟨hz, trivial⟩)).congr fun _ hz => (h.pen hz).ident _

end Sound

/-!
### Normalizing the residue

Rescale each ordered product to cancel the balance factor and
pair it with its approximation (EE.MatchPrice, through i 11):
signal per half from the sandwich contraction, speed divisor
ratio, and cross-pairing. Restore balance only at the end.
-/

abbrev strength (i) := (o.a.lamp.D : KC) ^ 2 * t.raw.H (half i) q.center
abbrev leading (i) :=
  ↑(q.gain) ^ 2 * ((q.fuse i : KC) * t.fire (half i))

variable {t}

section Compare

omit [Request] [Design] [Forecast] [E.Size]

private abbrev Match (w v : ℝ) (x x' : KC) := EE.MatchPrice w v x x'

variable {w v d : ℝ} {x x' y y' : KC}

private theorem mkMatch (nw : 0 ≤ w) (p : Price v x') (e : Price (v + w) (x - x')) :
    Match w v x x' :=
  ⟨by simpa using (e.mono (le_add_of_nonneg_right nw)).add p, p, e⟩

private theorem Match.mul (hx : Match w v x x') (hy : Match w d y y') :
    Match w (v + d) (x * y) (x' * y') :=
  ⟨hx.left.mul hy.left, hx.right.mul hy.right, Price.sub_trans (b := x' * y)
    (by rw [← sub_mul, add_right_comm]; exact hx.diff.mul hy.left)
    (by rw [← mul_sub, add_assoc]; exact hx.right.mul hy.diff)⟩

private theorem Match.inv (hx : Match w 0 x x') (l : Low 0 x) (l' : Low 0 x') :
    Match w 0 x⁻¹ x'⁻¹ where
  left := by simpa using l.inv
  right := by simpa using l'.inv
  diff := by
    rw [inv_sub_inv l.ne_zero l'.ne_zero]
    simpa using hx.diff.sub_symm.div (l.mul l')

private theorem Match.square (hx : Match w 0 x x') :
    Match w 0 (x ^ 2) (x' ^ 2) := by simpa only [sq, add_zero] using hx.mul hx

private theorem Match.cast {x x' : K} (nw : 0 ≤ w)
    (p : Price 0 x') (e : Price w (x - x')) :
    Match w 0 (x : KC) (x' : KC) :=
  mkMatch nw p.ofK (by simpa using e.ofK)

end Compare

namespace Sound

variable (h : t.Sound)
include h

local notation "z₀" => q.center
local notation "p₀" => p₀ q
local notation "X₀" => Shot.X q.toShot
local notation "R" => t.frame X₀

omit h [E.Size] in
private theorem nw : 0 ≤ b.i 11 := by eprice [b.yr.pos]

private theorem signal (i) :
    Match (b.i 11) (q.faceSum (half i) + -b.i 9) (t.strength i) (t.leading i) := by
  have fc : Price (q.faceSum (half i)) (t.fire (half i)) :=
    Price.prod fun j _ => h.coal j
  have y := mkMatch nw (v := q.faceSum (half i) + -b.i 9)
    (x := -t.Y X₀ (half i) 0 0)
    (((q.filament.voltage i).1.ofK.mul fc).mono (by rw [add_comm])) (by
      rw [← neg_add']
      exact (h.halfY i).neg.mono (by
        gcongr; apply add_le_of_nonpos_right; eprice [b.yr.pos]))
  have n := h.atCenter
  have v := Match.cast (nw (b := b)) q.gain_exact.price (n.lead.mono (by eprice [b.yr.pos]))
  have z := v.square.mul y
  rw [zero_add] at z
  refine mkMatch nw z.right (Price.sub_trans ?_ z.diff)
  rw [mul_neg, sub_neg_eq_add, mul_comm _ (t.Y _ _ 0 0)]
  apply ((h.pen q.tube.mem).half (split_half i)).mono
  calc
    _ ≤ (q.fee (half i) + 0.01 * b.d + -b.i 9 + b.i 11) := by
      gcongr; exact sub_le_iff_le_add.mp (q.fees _)
    _ ≤ _ := by
      rw [add_assoc, add_assoc]; gcongr
      exact le_trans (add_le_add le_rfl (le_trans (add_le_of_nonpos_left (by eprice [b.yr.pos]))
        (show b.i 11 ≤ 0.1 * b.d by eprice [b.yr.pos]))) (by xpay b.yr.pos [])

local notation "π" => b.dial.pi

omit h [Request] [Design] [Forecast] [E.Size] in
private theorem normalize (pi d c H U V : KC) (n : pi ≠ 0) :
    -4 * (pi ^ 2 * ((d / pi) ^ 4 / 2)) * (U * V * (2 * d ^ 2 * c) / H ^ 2) =
      (d ^ 2 * U) * (d ^ 2 * V) * (-c) * ((H / (2 * (d / pi))) ^ 2)⁻¹ := by
  rw [div_pow, div_pow, inv_div]
  simp only [div_eq_mul_inv]
  field_simp
  ring

private theorem exactEq [ArcTheory] (i j) :
    -4 * ↑(π ^ 2 * balance o.a) * product t.scale t.raw (half i) (half j) =
      t.strength i * t.strength j *
        ↑(-((R).sharp (t.k X₀ (half i)) ⬝ᵥ t.k X₀ (half j))) *
        ((↑(q.ratio (t.rep X₀) p₀ (t.k X₀) j) : KC) ^ 2)⁻¹ := by
  rw [product, t.rate_poke]
  have e := h.atCenter.good.gap_kick (t.k X₀ (half i)) (t.k X₀ (half j))
  change (R).gap (t.Kcart (half i) X₀) _ = _ at e
  erw [e]
  unfold balance ratio Atlas.scale
  push_cast
  exact normalize _ _ _ _ _ _ (by simpa using (exact_pi b).low.ne_zero)

omit h [E.Size] [Forecast] [Zoom] in
private theorem dis {i j} (n : i ≠ j) :
    Disjoint (half i) (half j) ∧ half i ∪ half j = Finset.univ := by
  fin_cases i <;> fin_cases j
  · exact (n rfl).elim
  · exact ⟨splitPair.disj, splitPair.left_union⟩
  · rw [Finset.union_comm]
    exact ⟨splitPair.disj.symm, splitPair.left_union⟩
  · exact (n rfl).elim

omit h in
private theorem field (i j : Fin 2) (n : i ≠ j) :
    t.leading i * t.leading j * ↑(q.norm2) * ((↑(wing j * q.den) : KC) ^ 2)⁻¹ =
      4 * ↑(q.field q.r₁ q.r₂) * t.fire Finset.univ := by
  have eq : q.field q.r₁ q.r₂ =
      q.gain ^ 4 * q.norm2 * (q.fuse 0 * q.fuse 1) / 4 / q.den ^ 2 := by
    unfold Shot.field Reserve.field Display.field Display.column
    rw [q.chest.solvent.beta, ← mul_assoc]
  have s : q.fuse 0 * q.fuse 1 = q.fuse i * q.fuse j := by
    fin_cases i <;> fin_cases j
    · exact (n rfl).elim
    · rfl
    · exact mul_comm ..
    · exact (n rfl).elim
  have p : t.fire Finset.univ = t.fire (half i) * t.fire (half j) := by
    rw [← (dis n).2]; exact Finset.prod_union (dis n).1
  have sq : (↑(wing j * q.den) : KC) ^ 2 = (q.den : KC) ^ 2 := by
    exact_mod_cast show (wing j * q.den) ^ 2 = q.den ^ 2 from by rw [mul_pow, wing_sq, one_mul]
  rw [leading, leading, p, eq, s, sq]
  push_cast
  ring

private theorem ordered [ArcTheory] (i j) (n : i ≠ j) :
    Price (q.q + 0.5 * b.i 10)
      (↑(π ^ 2) * product t.scale t.raw (half i) (half j) +
        (q.field q.r₁ q.r₂ / q.r.purse) • t.fire Finset.univ) := by
  have a := h.atCenter
  have nw := nw (b := b)
  have d := (wing_exact j).mul q.den_exact
  rw [zero_add] at d
  have rr := Match.cast nw d.price (a.ratio_near j)
  have x := ((((h.signal i).mul (h.signal j)).mul
    (Match.cast nw q.norm_price (a.cross n))).mul
      (rr.square.inv
        (by simpa using (a.ratio_exact j).low.ofK.pow 2)
        (by simpa using d.low.ofK.pow 2))).diff
  rw [← h.exactEq, field i j n] at x
  have four : Low 0 (-4 : KC) := by
    fprice
  have bal := (balance_exact _ a.tariff).low.ofK
  have y := x.div (four.mul bal)
  rw [q.chest.solvent.purse, KC.smul_def]
  refine (congrArg (Price _) ?_).mp (y.mono ?_)
  · have nz := bal.ne_zero
    generalize balance o.a = B at nz ⊢
    push_cast
    field_simp
    ring
  · rw [add_zero, add_zero, add_add_add_comm (q.faceSum _) (-_) (q.faceSum _),
      show q.faceSum (half i) + q.faceSum (half j) = q.faceSum Finset.univ by
        rw [← (dis n).2]; exact (Finset.sum_union (dis n).1).symm, q.total]
    have g : 0.5 * b.i 10 ≤ -0.01 * b.i 10 + (-b.i 9 + -b.i 9) + b.i 11 := by
      eprice [b.yr.pos]
    linarith only [g, loss_le a.tariff.f]

/-- Pole model for one slot in the queries. -/
theorem model [ArcTheory] :
    Price (q.q + 0.5 * b.i 10)
      (π ^ 2 • t.raw.load z₀ -
        (q.field q.r₁ q.r₂ / q.r.purse) • t.fire Finset.univ) := by
  let err := product t.scale t.raw (half 0) (half 1) / 2 +
    product t.scale t.raw (half 1) (half 0) / 2
  rw [KC.smul_def,
    show _ - _ = ↑(π ^ 2) * (t.raw.load z₀ + err) -
      (↑(π ^ 2) * err + (q.field q.r₁ q.r₂ / q.r.purse) • t.fire Finset.univ) by
        rw [mul_add]; abel]
  refine Price.sub (((((exact_pi b).price.pow 2).ofK).mul h.resonance.pole).mono ?_) ?_
  · change _ ≤ _ + (q.fee _ - 3 * b.d)
    have t := q.fees Finset.univ
    rw [q.total] at t
    push_cast
    have g : 0.5 * b.i 10 + 0.01 * b.i 10 ≤ 0.01 * b.d := by eprice [b.yr.pos]
    have k : 0.01 * b.d ≤ 2 * pitch b + 4 * Q b - 0.01 * b.d - 3 * b.d := by xpay b.yr.pos []
    linarith only [t, g, k, loss_le h.atCenter.tariff.f]
  · have z := ((h.ordered 0 1 (by decide)).add (h.ordered 1 0 (by decide))).div
      (show Low 0 (2 : KC) by fprice)
    rw [sub_zero] at z
    refine (congrArg (Price _) ?_).mp z
    dsimp only [err]
    ring

end Sound
end Station
end Query

end Detune

/-! ## Flight: Speed separation at the star packet -/

section Flight

open Place Transport Velocity

variable [Request] [Design] [Forecast] [Zoom] {b : Book} [E.Size] {o : Office b}

namespace Shot

variable (s : Shot o)
abbrev slate := roll s.d s.p s.x
abbrev leg := Latch.ray s.d s.p
abbrev chit (i) := Latch.lid s.d s.p i s.x
abbrev node := Latch.node s.d s.p
abbrev code (I) := wire (o.a.lane s.c s.job) (s.slate I)
/-- The seat label expected on the product of this subset. -/
abbrev tag (I : Finset Part) : Engine.Label b.page := (s.code I, 0)
abbrev head : Index b.page := (s.d, .head)

theorem head_eq : s.x s.head = 1 := s.plus.2

theorem owned I : Slate.Owned (s.slate I) s.job := roll_owned _ _ _ _

theorem visible I : Slate.Visible (s.slate I) :=
  Slate.Visible.sum _ _ fun _ _ => Ray.visible_put _ _

theorem cluster I : Atlas.Cluster (s.slate I) s.job Set.univ := by
  refine .inl ⟨s.node, rfl, trivial, fun r n => ?_⟩
  obtain ⟨_, _, rfl⟩ := roll_ne _ _ _ _ n
  exact .inl rfl

theorem chit_int i : CartInt (s.chit i) := (s.enabled i).permit.1.1
theorem cheap i : Price (-b.i 2) (s.chit i) := Reserve.digit_price s.chest.pane (s.enabled i)

theorem priceX : Price (-b.i 4) s.x := by
  intro j
  by_cases h : ¬ s.node.Live j
  · rw [s.plus.1 j h]; exact .zero
  obtain ⟨i, hi⟩ : ∃ i : Part, held i (tagAt s.d j) := by
    cases tagAt s.d j with
    | none => exact ⟨dims.mark, trivial⟩
    | some t => exact ⟨_, dims.sees_badge t⟩
  have sees : (s.leg i).Sees j := ⟨not_not.mp h, hi⟩
  have p := s.cheap i j
  rw [chit, Latch.lid, Ray.cap_at, ite_eq_left sees] at p
  exact p.mono (by eprice [b.yr.pos])

theorem small : Bazaar.Small b s.x :=
  fun j => ⟨cartInt_k.mp (cartInt_pi.mp s.int j), s.priceX j⟩

theorem backs I : (Fund.fixed _ (-b.i 3)).Backs (s.slate I) := by
  intro r
  by_cases n : s.slate I r = 0
  · rw [n]; exact fun _ => zero_mem _
  obtain ⟨i, m, rfl⟩ := roll_ne _ _ _ _ n
  rw [slate, roll_ray _ _ _ _ m]
  exact Fund.fixed_has.mpr fun j => ⟨cartInt_k.mp (cartInt_pi.mp (s.chit_int i) j),
    (s.cheap i j).mono (by eprice [b.yr.pos])⟩

theorem slate_price I : Price (-b.i 4) (s.slate I) :=
  fun r j => ((Fund.fixed_has.mp (s.backs I r)) j).2.mono (by eprice [b.yr.pos])

theorem page_eq (i) : (s.key i).page = (s.leg i).put s.x := by
  funext r
  change (s.leg i).put ((s.leg i).cap s.x) r = _
  simp only [Ray.put_apply, ((s.leg i).visible s.x).eq]

theorem pages (I) : ∑ i ∈ I, (s.key i).page = s.slate I := by
  simp only [s.page_eq]
  rfl

variable [Wire]

theorem token I : CartInt (s.tag I) := by
  refine cartInt_prod.mpr ⟨Wire.law.int_wire (s.chest.pane.venue.int _ _) ?_, .zero⟩
  exact (Wire.law.int_slate _).mpr fun r j => ((Fund.fixed_has.mp (s.backs I r)) j).1

theorem page_copy i : Slate.copy (s.key i).page = 0 := by
  have e := s.pages {i}
  rw [Finset.sum_singleton] at e
  rw [e]
  exact roll_copy ..

theorem tags I : ∑ i ∈ I, (s.key i).word = s.tag I := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    change ∑ i ∈ I, wire (o.a.lane s.c s.job) (s.key i).page = _
    rw [← map_sum, s.pages]
  · rw [Prod.snd_sum]
    exact Finset.sum_eq_zero fun i _ => s.page_copy i

theorem rect_all : rect (s.slate Finset.univ) = 0 := by
  rw [slate, roll_all, Wire.law.rect_invoice]

theorem tag_all : s.tag Finset.univ = 0 :=
  Prod.ext (wire_eq_zero.mpr s.rect_all) rfl

theorem edge {I} (i : Proper I) :
    (s.code I).1 ≠ 0 ∧ ((s.code I).Pole ↔ splitPair.Half I) := by
  have c : Iᶜ.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun e =>
    i.2 (by simpa using congrArg (·ᶜ) e))
  have z : s.x s.head ≠ 0 := s.head_eq.symm ▸ one_ne_zero
  obtain ⟨e, -, p⟩ := Wire.law.piece_edge (Kiln.moon s.d s.p) s.x s.plus.1 z I i.1 c
    (e := s.code I) rfl
  exact ⟨e, p.trans (and_iff_right rfl)⟩

theorem tag_ne {I} (i : Proper I) : s.tag I ≠ 0 :=
  fun e => (s.edge i).1 (congrArg (fun x => x.1.1) e)

end Shot

namespace Query

variable (q : Query o)

abbrev blade I := o.a.blade q.c (q.slate I)
abbrev turn i := o.a.line q.c (q.leg i)
abbrev mass i := q.x ⬝ᵥ (q.turn i).level

/-! ### The vane test
First obtain Flight at vane (the normalized blade for the
encounter subset).

* longitudinal test gives generic separation via leg_low;
* half calibration: compare with ray and use charge law at
  the much smaller axial component. slate vs rect errors paid by
  remnant, full vane vanishes to sufficient precision.

Then perturb to the covectors actually used for stripping.
-/

def vane (I : Finset Part) :=
  ∑ i ∈ I, q.mass i • (q.turn i).momentum

/-- Angular scale of the bell at a Pen point. -/
def pitchPen (p) I := q.freq⁻¹ • o.a.bell q.c (q.slate I) p

abbrev light := Glass.back (o.a.lensAt q.c)

theorem front : q.vane (half 0) = Bazaar.half q.node (o.a.lines q.c q.node) q.x := by
  change _ = ∑ i, if i ∈ half 0 then q.mass i • (q.turn i).momentum else 0
  simp [vane]

theorem pilot : q.ray = ∑ i ∈ half 0, (q.turn i).pilot • (q.turn i).momentum := by
  change (∑ i, if i ∈ half 0 then (q.turn i).pilot • (q.turn i).momentum else 0) = _
  simp

theorem tone : Bazaar.tone q.node o.a.charge q.x = q.charge := by
  change q.x q.head + (∑ t, o.a.charge t * Latch.foil q.d q.x t) = _
  rw [q.head_eq, Shot.x, Latch.pack_foil]
  simp only [charge, Reserve.charge, Stencil.charge, mul_comm]

theorem second : q.vane (half 1) = q.vane Finset.univ - q.vane (half 0) :=
  eq_sub_of_add_eq (by
    rw [add_comm]
    exact splitPair.left_union ▸ (Finset.sum_union splitPair.disj).symm)

theorem turn_price (i) : Price 0 (q.turn i).momentum := by
  have l : o.a.LineOK q.c (q.leg i) :=
    (q.chest.pane.venue.turf q.works).line rfl
  have z := l.z.mono q.r.rates.narrow
  intro j
  fin_cases j
  · exact .one
  · exact z.neg
  · exact l.x.neg
  · exact (((z.pow 2).add (l.x.pow 2)).div exact_two.low).mono (by simp)

section
variable [FrameTheory] {r} {s : Sprite b r} {a : Assay} {tests}
    (h : o.a.Credential s a tests)
include h

theorem mass_near (i) :
    Price (b.i 12) (q.mass i - (q.turn i).pilot) := by
  let lead := fun j => if j = q.head then (q.turn i).pilot else 0
  have e : q.x ⬝ᵥ lead = (q.turn i).pilot := by
    simp [dotProduct, lead, q.head_eq]
  rw [← e, mass, ← dotProduct_sub]
  exact Price.sum fun j _ =>
    ((q.priceX j).mul ((h.line (q.leg i) q.works).close j)).mono (by eprice [b.yr.pos])

theorem mass_price (i) : Price 0 (q.mass i) := by
  rw [← sub_add_cancel (q.mass i) (q.turn i).pilot]
  exact ((q.mass_near h i).mono (by eprice [b.yr.pos])).add (h.line _ q.works).pilot

theorem vane_price I : Price 0 (q.vane I) :=
  Price.sum fun i _ => ((q.mass_price h i).smul (q.turn_price i)).mono (by simp)

theorem vane_half : Price (b.i 12) (q.vane (half 0) - q.ray) := by
  rw [vane, q.pilot, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [← sub_smul]
  exact ((q.mass_near h i).smul (q.turn_price i)).mono (by simp)

theorem optic : Price (b.i 12) (q.vane (half 0) 0 / o.a.scale - q.charge) := by
  rw [q.front, ← q.tone]
  exact ((h.prepared q.node q.works).optic rfl).chargeLaw q.x q.small

theorem mass_unit (i) : o.a.weight q.c (q.leg i) (q.chit i) = q.mass i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  change (q.leg i).cap q.x j * _ = _
  rw [Ray.cap_at]
  split
  · rfl
  · rename_i n
    have v := ((h.line (q.leg i) q.works).visible j n).1
    rw [turn, v, mul_zero, mul_zero]

theorem blade_eq I : q.blade I = b.boost q.d • q.vane I := by
  let t r y := (b.boost r.node.date * o.a.weight q.c r y) • (o.a.line q.c r).momentum
  refine (roll_fold q.d q.p q.x I t (by simp [t, Atlas.weight])).trans ?_
  rw [vane, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, ← q.mass_unit h]
  rfl

theorem rev I : q.vane I = (b.boost q.d)⁻¹ • q.blade I := by
  rw [q.blade_eq h, inv_smul_smul₀ (h.tariff.boost_low q.d).ne_zero]

theorem clear I : o.a.ClearTone q.c (q.slate I) :=
  (h.receipt q.works).clear (q.owned I) (q.slate_price I)

theorem pitch_near {p} (m : p ∈ Glass.patch) I :
    Price (0.1 * b.d) (q.pitchPen p I - q.vane I) ∧
    Price (2 * b.d) (q.pitchPen p I 0 - q.vane I 0) := by
  rw [q.rev h, pitchPen, show q.freq = o.a.base * b.boost q.d from rfl,
    mul_inv_rev, ← smul_smul, ← smul_sub]
  have w := (h.tariff.boost_low q.d).inv
  refine ⟨(w.smul ((q.clear h I).bell m)).mono (by simp), ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, smul_eq_mul (α := K)]
  have z := (q.clear h I).longitude m
  rw [div_eq_inv_mul] at z
  exact (w.mul z).mono (by xpay b.yr.pos [])

variable [Wire]

omit [Wire] in
theorem residue I :
    Price (2 * b.d) (q.vane I - (b.boost q.d)⁻¹ • o.a.blade q.c (rect (q.slate I))) := by
  rw [q.rev h, ← smul_sub]
  exact ((h.tariff.boost_low q.d).inv.smul
    (h.remnant q.works (q.owned I) (q.slate_price I))).mono (by xpay b.yr.pos [])

theorem residue_all : Price (2 * b.d) (q.vane Finset.univ) := by
  have t := q.residue h Finset.univ
  rw [q.rect_all, show o.a.blade q.c 0 = 0 by simp [Atlas.blade, Atlas.weight],
    smul_zero, sub_zero] at t
  exact t

theorem leg_low {I} (i : Proper I) (n : ¬ splitPair.Half I) :
    Low (b.i 29) (q.vane I 0) := by
  have x := (h.blades q.works).sharp (q.slate I) (q.code I) (q.cluster I)
    (q.visible I) (q.backs I) rfl (q.edge i).1
  have low := (x.long (fun t => n ((q.edge i).2.mp t))).div
    (h.tariff.boost_price q.d) (h.tariff.boost_low q.d).ne_zero
  rw [div_eq_inv_mul] at low
  let k := ((b.boost q.d)⁻¹ • o.a.blade q.c (rect (q.slate I))) 0
  rw [← add_sub_cancel k (q.vane I 0)]
  exact (low.mono (by eprice [b.yr.pos])).add ((q.residue h I 0).high (by eprice [b.yr.pos]))

omit [Wire] [E.Size] [FrameTheory] h in
private theorem atten : b.i 12 ≤ 2 * b.d - (b.d - Depth.pitch b.yr.x) :=
  le_trans (show b.i 12 ≤ b.d by eprice [b.yr.pos]) (by xpay b.yr.pos [])

theorem flight : q.Flight q.vane where
  price _ := q.vane_price h _
  low := q.leg_low h
  half i := by
    rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> simp) with rfl | rfl
    · simp only [wing, Matrix.cons_val_zero, one_mul]
      exact ⟨q.optic h, q.vane_half h 1, q.vane_half h 2⟩
    · simp only [q.second, wing, Pi.sub_apply, sub_div]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_one_mul, sub_neg_eq_add,
        sub_add]
      refine ⟨.sub (((q.residue_all h 0).div h.tariff.scale.low).mono atten) (q.optic h),
        .sub ((q.residue_all h 1).mono ?_) (q.vane_half h 1),
        .sub ((q.residue_all h 2).mono ?_) (q.vane_half h 2)⟩ <;> eprice [b.yr.pos]

end

theorem Flight.vary {q : Query o} {v w}
    (f : q.Flight v) (t : o.a.Tariff)
    (d : ∀ I, Proper I → Price (0.1 * b.d) (w I - v I) ∧
      Price (2 * b.d) (w I 0 - v I 0)) :
    q.Flight w where
  price {I} i := by
    rw [← add_sub_cancel (v I) (w I)]
    exact (f.price i).add ((d _ i).1.mono (by eprice [b.yr.pos]))
  low {I} i n := by
    rw [← add_sub_cancel (v I 0) (w I 0)]
    exact (f.low i n).add ((d _ i).2.high (by eprice [b.yr.pos]))
  half i := by
    obtain ⟨x, z⟩ := d _ (split_half i).proper
    obtain ⟨u, y, h⟩ := f.half i
    refine ⟨Price.sub_trans ?_ u,
      Price.sub_trans ((x 1).mono (by eprice [b.yr.pos])) y,
      Price.sub_trans ((x 2).mono (by eprice [b.yr.pos])) h⟩
    rw [← sub_div]
    exact (z.div t.scale.low).mono atten

/-!
Anchor the actual bell gradient at the window representative and
use a linear phase. pitchPen is from the actual bell after scaling.
Follow keeps this anchored pitch as seen in Cart; we check flight
even when viewed back from nearby Pen frames.
-/

abbrev jac := o.a.paneJac q.c
abbrev angle x := q.pitchPen (q.light x)
abbrev baseAngle := q.angle q.u'
def follow (u) I := (q.jac u)ᵀ *ᵥ ((q.jac q.u')⁻¹)ᵀ *ᵥ q.baseAngle I

def kick (I) :=
  (o.a.paneUnit q.c * o.a.lamp.D) • (((q.jac q.u')⁻¹)ᵀ *ᵥ q.baseAngle I)

def mpd (I) := ((q.jac q.u')⁻¹)ᵀ *ᵥ o.a.bell q.c (q.slate I) (q.light q.u')

def strip (I) (z : Z) := KC.phase (-(q.mpd I ⬝ᵥ (z.1 - q.X)))

theorem kick_follow {u} (h : Here o.a q.c u) (I) :
    (q.frame u).kick (q.follow u I) = q.kick I := by
  dsimp only [Ruler.kick, frame, ruler, follow, kick, jac]
  rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ (h.pane.here h.win).det_ne.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec, smul_smul, mul_comm]

theorem phase [ArcTheory] [ElemTheory] (h : Here o.a q.c q.u') (I) {k : Z → K4}
    (e : ∀ z ∈ q.tube.set, k z = q.kick I) :
    Transport.Strip q.tube q.carrier k (q.strip I) := by
  let f : K4 →ₗ[K] K :=
    ⟨⟨fun x => q.mpd I ⬝ᵥ x, fun _ _ => dotProduct_add ..⟩,
      fun r x => dotProduct_smul r (q.mpd I) x⟩
  refine ⟨fun {z} _ =>
    (show HolAt KC.phase _ from ⟨_, hol_phase _⟩).comp
      (((HolAt.id.fst.sub (.const q.X)).linear f).neg),
    fun _ => .phase _, fun {z} hz v => ?_⟩
  have hv : HasDifZ (fun w => w.1 - q.X) z v v.1 := by
    simpa using ((HasDifZ.id (x := z) (v := v)).fst.sub (.const q.X))
  refine ((hv.linear f).neg.phase).difZ.trans ?_
  rw [e z hz]
  let r := q.freq / (o.a.paneUnit q.c * o.a.lamp.D)
  have eq : q.mpd I = r • q.kick I := by
    dsimp only [r, kick, baseAngle, angle, pitchPen]
    rw [smul_smul, div_mul_cancel₀ _ (mul_ne_zero h.unit_ne h.size.low.ne_zero),
      Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ (q.freq_low h.tariff).ne_zero, one_smul]
    rfl
  have u : f v.1 = r * (q.kick I ⬝ᵥ v.1) := by
    change q.mpd I ⬝ᵥ v.1 = _
    rw [eq, smul_dotProduct, smul_eq_mul]
  change q.strip I z * _ * _ = - (KC.I * (r : KC)) * _ * _
  rw [u]
  push_cast
  ring

omit [E.Size] in
private theorem width_le (h : b.Ready) (i) :
    Atlas.paneWidth b i ≤ 3 * b.d := by
  unfold Atlas.paneWidth
  have w : 10000 * b.w ≤ b.d := by rw [h.width]; unfold Book.fare; eprice [b.yr.pos]
  have d : 0 < b.d := by eprice [b.yr.pos]
  fin_cases i <;> simp <;> linarith only [w, d]

theorem carried [Wire] [FrameTheory] [ArcTheory]
    {r} {s : Sprite b r} {a : Assay} {tests}
    (h : o.a.Credential s a tests)
    (h₀ : Here o.a q.c q.u') (u)
    (near : Price (100 * b.d) (u - q.u')) :
    q.Flight (q.follow u) := by
  have f : q.Flight q.baseAngle := (q.flight h).vary h.tariff
    fun I _ => q.pitch_near h h₀.patch I
  have d := h₀.pane.here h₀.win
  have hol : Hol q.jac (disc (3 * b.d) q.u') :=
    d.hol.mono fun _ hz i => (High.apply hz i).mono (width_le h.ready i)
  have pr (x) (hx : x ∈ disc (3 * b.d) q.u') : Price (-b.d) (q.jac x) :=
    (h₀.pane.here (win_near h₀ hx)).price
  have z := hol.price_sub_disc pr (near.high (by xpay b.yr.pos []))
    mem_disc_self near
  apply f.vary h.tariff
  intro I i
  suffices t : Price (2 * b.d) (q.follow u I - q.baseAngle I) from
    ⟨t.mono (by xpay b.yr.pos []), t 0⟩
  let p := ((q.jac q.u')⁻¹)ᵀ *ᵥ q.baseAngle I
  have pp : Price (-(20 * b.d)) p := by
    have a : Price (-(20 * b.d)) (((q.jac q.u')⁻¹)ᵀ) := fun i j => d.inv_price j i
    exact (a.mulVec (f.price i)).mono (by simp)
  have det : IsUnit (q.jac q.u').det := d.det_ne.isUnit
  have e : (q.jac q.u')ᵀ *ᵥ p = q.baseAngle I := by
    unfold p
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ det,
      Matrix.transpose_one, Matrix.one_mulVec]
  rw [← e]
  change Price _ ((q.jac u)ᵀ *ᵥ p - _)
  rw [← Matrix.sub_mulVec]
  have m : Price (50 * b.d) ((q.jac u)ᵀ - (q.jac q.u')ᵀ) :=
    fun i j => (z j i).mono (by xpay b.yr.pos [])
  exact (m.mulVec pp).mono (by xpay b.yr.pos [])

end Query

end Flight

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Microwave
