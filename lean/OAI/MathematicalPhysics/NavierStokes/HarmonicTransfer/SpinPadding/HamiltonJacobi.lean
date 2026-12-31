module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PropagatingRegionalPairEstimates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Mechanics
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HamiltonJacobi.Potential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic


open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack

variable [Scale]

def VPale (w : Width) (x : V) (k : ℝ) : Prop :=
  Pale w x.1 k ∧ Pale w x.2 k

/-- The iteration fixes p (a function of q). `s` is p⁻¹.
There can be a normalized speed bias in the bed (very far out). -/
structure Wind where
  profile : TrigonometricField qSlab
  s : Qpkt
  bias : Qpkt

def inland : Set (((𝓡 × 𝓡) × 𝓡) × 𝓡) := {x | ‖Frame.z x‖ < ‖L0‖}

namespace Wind
variable (u : Wind)

def p : Qpkt := Pack.single 0 u.profile

def ret := InverseSweeps.op u.profile
def retV := u.ret.prodMap u.ret
def sweep : Sweep := ⟨u.p, u.profile, axial 1⟩

def N := u.sweep.N

def Ndiv (v : V) : Qpkt :=
  (u.N v.1).1 + (u.N v.2).2

structure Fair : Prop where
  inv : u.p * u.s = 1
  p : Pale .narrow u.p ‖P‖
  s : Pale .narrow u.s 1
  bias : Pale .narrow u.bias 1
  speed : InverseSweeps.Speed u.profile
  fast : ∀ x ∈ qSlab.dom, 1 ≤ ‖u.profile x‖
  static : ∀ x ∈ qSlab.dom, ∀ y ∈ qSlab.dom, x.2 = y.2 → u.profile x = u.profile y
  far : Agree inland u.bias 0

end Wind

/-- Bed data: area, shift and mass. We use tuples so the analytic,
topological and linear API is available immediately. -/
abbrev Root := Qpkt × Qpkt × Qpkt

/-- Input: bed and graph and force changes. -/
abbrev Seed := Root × Qpkt × V

/-- Trial momentum change (normalized) and mass change. -/
abbrev Vertex := V × Qpkt

end HarmonicTransfer.SpinPadding

namespace HarmonicTransfer.FastCache
open Analysis.AsymptoticField
open scoped FastPack
variable [Scale]
fast_stage SpinPadding.Seed
end HarmonicTransfer.FastCache

namespace HarmonicTransfer.SpinPadding
open Analysis.AsymptoticField Set Filter HamiltonJacobi Packet
open scoped FastPack FastCache
variable [Scale]

namespace Root
variable (r : Root)

/-- Area at bed. -/
abbrev Y := r.1

/-- x + (shift, 0) is material for the bed. -/
abbrev shift := r.2.1

/-- Mass (with an arbitrary weight constant in t, z, angle). -/
abbrev m := r.2.2

def J := 1 + dz r.shift
def v := axial (-dt r.shift * Ring.inverse r.J)
def k := mom r.Y r.v

variable (u : Wind)
def v' : V := u.s • r.v
def k' : V := u.s • r.k

end Root

namespace Seed
variable (a : Seed)

abbrev root := a.1
abbrev Z := a.2.1

/-- Applied force increment relative to the bed. -/
abbrev force := a.2.2

def Y := a.root.Y + a.Z
def m (b : Qpkt) := a.root.m + b

variable (u : Wind)

def k (h : V) := a.root.k + u.p • h
def v (h : V) := vel a.Y (a.k u h)
def v' (h : V) := u.s • a.v u h

/-- Normalized Hamiltonian change less axial part of normalized
momentum change. Thus the momentum update sweeps with p. -/
def energy (h : V) :=
  u.s ^ 2 * (ham a.Y (a.k u h) - ham a.root.Y a.root.k) - h.1

/-- Similarly, mass-current change less free sweep current on
mass change (normalized). -/
def flux (h : V) (b : Qpkt) :=
  a.m b • (a.v' u h - axial 1) - a.root.m • (a.root.v' u - axial 1)

def drive := u.retV (u.s • a.force)

/-- Update (h, b), applying an optional mask to both increments. -/
def step (cut : Qpkt) (x : Vertex) : Vertex :=
  (cut • (a.drive u - u.N (a.energy u x.1)), -(cut * u.Ndiv (a.flux u x.1 x.2)))

def vertex (cut : Qpkt) : Vertex :=
  limUnder atTop (fun n => (a.step u cut)^[n] 0)

end Seed

/-! ## Inputs

Much precision is available on the beds that we use here. We insist
on tiny normalized speed deviations and horizontal area derivatives.
-/

abbrev areaSize := Real.exp (-0.38)
abbrev speck := Real.exp (-1e14)

structure Conservative (w : Width) (F : V) : Prop where
  good : VGood w F
  closed : Closed F
  mean : mean F.2 = 0

structure Root.Calm (r : Root) (u : Wind) : Prop where
  area : Pale .narrow (r.Y - halfQ) areaSize
  sole_area : Sole r.Y
  dz_area : Pale .narrow (dz r.Y) speck
  time : Pale .narrow (u.s * dt r.Y) speck
  shift : Pale .narrow r.shift (‖P‖ * ‖emissionTimescale‖)
  sole_shift : Sole r.shift
  dz_shift : Pale .narrow (dz r.shift) speck
  speed : Pale .narrow (-(u.s * dt r.shift) - 1 - u.bias) speck
  mass : Pale .narrow r.m 1

namespace Seed

/-- Basic dry conditions on an input.
The force is a pressure gradient (we state only the closedness
and azimuthal-mean conditions). -/
structure Sound (a : Seed) (u : Wind) (w : Width) : Prop where
  calm : a.root.Calm u
  Z : Pale w a.Z areaSize
  silent : Silent a.Z
  force : Conservative w a.force

end Seed

/-!
## Normalization of the fast iteration
-/

section
variable {w : Width} {x y : V} {f g : Qpkt} {a b : ℝ}

lemma rm (h : Pale w f a) : RMacro w f := ⟨h.macro, h.real⟩

lemma inverse (h : Pale w f 1) (hn : ‖f - 1‖ < 1) : Pale w (Ring.inverse f) 1 :=
  ⟨h.bound.inverse hn (by cost_le) (by cost_le),
   h.macro.inverse hn, by rw [← Ring.inverse_star, h.real]⟩

lemma cancel (hn : ‖f - 1‖ < 1) : f * Ring.inverse f = 1 :=
  Ring.mul_inverse_cancel _ (near_unit hn)

namespace VPale

lemma mono (hx : VPale w x a) (h : a ≤ b) : VPale w x b := ⟨hx.1.mono h, hx.2.mono h⟩

lemma norm (hx : VPale w x a) : ‖x‖ ≤ a := max_le hx.1.norm hx.2.norm

lemma rm (hx : VPale w x a) : VMacro w x := ⟨SpinPadding.rm hx.1, SpinPadding.rm hx.2⟩

lemma axial (hf : Pale w f a) : VPale w (axial f) a := ⟨hf, .mono .zero hf.nonneg⟩

lemma add (hx : VPale w x a) (hy : VPale w y b) : VPale w (x + y) (max a b) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

lemma sub (hx : VPale w x a) (hy : VPale w y b) : VPale w (x - y) (max a b) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

lemma smul (hx : VPale w x a) (c : 𝓡) : VPale w (c • x) (‖c‖ * a) :=
  ⟨hx.1.smul _, hx.2.smul _⟩

lemma mul (hx : VPale w x a) (hf : Pale w f b) : VPale w (f • x) (b * a) :=
  ⟨hf.mul hx.1, hf.mul hx.2⟩

lemma dot (hx : VPale w x a) (hy : VPale w y b) : Pale w (dot x y) (a * b) :=
  ((hx.1.mul hy.1).add (hx.2.mul hy.2)).mono (max_le le_rfl le_rfl)

lemma widen (hx : VPale .narrow x a) : VPale w x a := ⟨hx.1.widen, hx.2.widen⟩

end VPale

lemma half : Pale w halfQ 1 := by
  apply (Pale.one.smul _).mono
  simp

/-- Charges and qualitative properties of geometric coefficients. -/
def Graph (w : Width) (f : Qpkt) : Prop := Pale w (f - halfQ) areaSize

namespace Graph
variable (h : Graph w f)
include h

lemma pale : Pale w f 1 :=
  sub_add_cancel f halfQ ▸ (h.add half).mono (by tfast)

lemma error : Pale w (2 * f - 1) areaSize := by
  rw [← two_mul_halfQ, ← mul_sub, two_mul]
  exact (h.add h).mono (by tfast)

lemma near : Near f := (mul_le_mul_of_nonneg_right h.error.norm (norm_nonneg _)).trans_lt (by tfast)

lemma gi : Pale w (chart f).gi 1 :=
  inverse (by
    rw [two_mul]
    exact (h.pale.add h.pale).mono (by simp))
    (h.error.norm.trans_lt (by tfast))

lemma sharp (hx : VPale w x a) : VPale w ((chart f).sharp x) a :=
  ⟨hx.1, (h.gi.mul hx.2).mono (by simp)⟩

lemma grad : VPale w (HamiltonJacobi.grad f) (Real.exp (-0.24)) := by
  have : HamiltonJacobi.grad f = HamiltonJacobi.grad
    (f - halfQ) := by rw [map_sub, grad_halfQ, sub_zero]
  rw [this]
  exact ⟨h.dz.mono (by tfast), h.da.mono (by tfast)⟩

lemma coeff : Pale w (chart f).a 1 := by
  let d := 2 * f + dot (HamiltonJacobi.grad f) ((chart f).sharp (HamiltonJacobi.grad f))
  have h1 : Pale w (d - 1) areaSize := by
    unfold d
    rw [add_sub_right_comm]
    exact (h.error.add (h.grad.dot (h.sharp h.grad))).mono (by tfast)
  exact inverse (f := d)
    (sub_add_cancel d 1 ▸ (h1.add .one).mono (by tfast))
    (h1.norm.trans_lt (by tfast))

end Graph

namespace Wind.Fair
variable {u : Wind} (hu : u.Fair)
include hu

lemma inv' : u.s * u.p = 1 := (mul_comm ..).trans hu.inv
lemma cancel (f) : u.p * (u.s * f) = f := by rw [← mul_assoc, hu.inv, one_mul]
lemma cancel' (f) : u.s * (u.p * f) = f := by rw [← mul_assoc, hu.inv', one_mul]
lemma cancelV (x : V) : u.p • (u.s • x) = x := by rw [smul_smul, hu.inv, one_smul]
lemma cancelV' (x : V) : u.s • (u.p • x) = x := by rw [smul_smul, hu.inv', one_smul]

lemma dt_p : dt u.p = 0 := by rw [Wind.p, pd_single, hu.speed.dt]; simp
lemma dz_p : dz u.p = 0 := by rw [Wind.p, pd_single, hu.speed.dz]; simp
omit hu in
lemma da_p : da u.p = 0 := by rw [Wind.p, da_single]; simp

lemma grad_p : grad u.p = 0 := Prod.ext hu.dz_p Fair.da_p

lemma grad_s : grad u.s = 0 := by
  have := grad_mul u.p u.s
  rw [hu.inv, grad_one, hu.grad_p, smul_zero, zero_add] at this
  rw [← hu.cancelV' (grad u.s), ← this, smul_zero]

end Wind.Fair

namespace Root
variable {r : Root} {u : Wind}

lemma k'_eq : r.k' u = ((chart r.Y).atSpeed u.s).mom (r.v' u) :=
  (Chart.mom_atSpeed ..).symm

namespace Calm
variable (h : r.Calm u)
include h

lemma graph (w) : Graph w r.Y := h.area.widen

lemma near : Near r.Y := (h.graph .narrow).near

lemma Jsmall : ‖r.J - 1‖ < 1 := by
  rw [J, add_sub_cancel_left]
  exact h.dz_shift.norm.trans_lt (by tfast)

lemma inv : Pale .narrow (Ring.inverse r.J) 1 :=
  inverse ((Pale.one.add h.dz_shift).mono (by tfast)) h.Jsmall

lemma vJ : r.v.1 * r.J = -dt r.shift := by
  change -dt _ * _ * _ = _
  rw [mul_assoc, mul_comm _ r.J, cancel h.Jsmall, mul_one]

lemma material : Material r.v (axial r.shift) := by
  apply Prod.ext
  · change along r.v r.shift = -r.v.1
    have := h.vJ
    rw [J, mul_add, mul_one] at this
    simp only [along_apply, dot, grad_fst, grad_snd, h.sole_shift.da_eq, mul_zero, add_zero]
    rw [add_comm] at this
    exact eq_neg_of_add_eq_zero_left (by rw [add_assoc, this, add_neg_cancel])
  · change along r.v 0 = -0
    rw [map_zero, neg_zero]

lemma snd : r.k.2 = 0 := by
  change _ * 0 + _ * da r.Y = _
  rw [h.sole_area.da_eq, mul_zero, mul_zero, add_zero]

lemma closed : Closed r.k := by
  have s := h.sole_shift
  have y := h.sole_area
  have v : Sole r.v.1 := s.dt.neg.mul (Sole.one.add s.dz).inverse
  have i := ((Sole.ofNat 2).mul y).inverse
  have dy : Sole (da r.Y) := y.da_eq.symm ▸ Sole.zero
  have k : Sole r.k.1 := v.add
    ((i.mul (y.dt.add ((y.dz.mul v).add (dy.mul .zero)))).mul y.dz)
  rw [Closed, h.snd, map_zero, k.da_eq]

lemma snd' : (r.k' u).2 = 0 := by
  change _ * r.k.2 = _
  rw [h.snd, mul_zero]

lemma slopes : VPale .narrow (grad r.Y) speck :=
  ⟨h.dz_area, by rw [grad_snd, h.sole_area.da_eq]; exact Pale.zero.mono (by tfast)⟩

variable (hu : u.Fair)
include hu

lemma v_err : VPale .narrow (r.v' u - axial (1 + u.bias)) speck := by
  have heq : (r.v' u).1 - (1 + u.bias) =
      ((-(u.s * dt r.shift) - 1 - u.bias) - (1 + u.bias) * dz r.shift) * Ring.inverse r.J := by
    have hz := (cancel h.Jsmall)
    change u.s * (-dt _ * _) - _ = _
    unfold J at hz ⊢
    linear_combination (1 + u.bias) * hz
  constructor
  · change Pale _ ((r.v' u).1 - (1 + u.bias)) _
    rw [heq]
    exact ((h.speed.sub ((Pale.one.add hu.bias).mul h.dz_shift)).mul h.inv).mono (by tfast)
  · change Pale _ (u.s * 0 - 0) _
    rw [mul_zero, sub_zero]
    exact Pale.zero.mono (by tfast)

lemma v_bound : VPale .narrow (r.v' u) 1 :=
  sub_add_cancel (r.v' u) (axial (1 + u.bias)) ▸
    ((h.v_err hu).add (.axial (Pale.one.add hu.bias))).mono (by tfast)

lemma k_err : VPale .narrow (r.k' u - axial (1 + u.bias)) speck := by
  constructor
  · rw [Prod.fst_sub, k'_eq]
    change Pale _ ((r.v' u).1 + Ring.inverse (2 * r.Y) *
      (u.s * dt r.Y + dot (grad r.Y) (r.v' u)) * dz r.Y - _) _
    rw [add_sub_right_comm]
    exact ((h.v_err hu).1.add (((h.graph _).gi.mul
      (h.time.add (h.slopes.dot (h.v_bound hu)))).mul h.dz_area)).mono (by tfast)
  · change Pale _ ((r.k' u).2 - 0) _
    rw [h.snd', sub_zero]
    exact Pale.zero.mono (by tfast)

lemma k_bound : VPale .narrow (r.k' u) 1 :=
  sub_add_cancel (r.k' u) (axial (1 + u.bias)) ▸
    ((h.k_err hu).add (.axial (Pale.one.add hu.bias))).mono (by tfast)

lemma k : VPale .narrow r.k ‖P‖ :=
  hu.cancelV r.k ▸ ((h.k_bound hu).mul hu.p).mono (by simp)

end Calm
end Root
end

variable {w : Width} {u : Wind} {a : Seed}

namespace Seed.Sound
variable (ha : a.Sound u w)
include ha

lemma graph : Graph w a.Y := by
  rw [Graph, Y, add_sub_right_comm]
  exact ((ha.calm.graph w).add ha.Z).mono (max_le le_rfl le_rfl)

lemma near : Near a.Y := ha.graph.near

end Seed.Sound

namespace Seed

lemma flux_eq (a : Seed) (u : Wind) (h : V) (b) :
    a.flux u h b =
      a.root.m • (a.v' u h - a.root.v' u) + b • (a.v' u h - axial 1) := by
  rw [flux, m, add_smul, add_sub_right_comm, ← smul_sub, sub_sub_sub_cancel_right]

end Seed

/-! ### Local prices

We do the same estimates for both the pure and masked solves. We
charge on an axial patch; d bounds axial (and normalized time)
slopes there, e bounds angular slopes, with d ≤ e ≤ 1.
Normalized momentum deviations may run to d*e (this is also the
velocity deviation that we get). -/

/-- Patch estimate shorthands. -/
abbrev On (z : 𝓡) (f : Qpkt) (c : ℝ) :=
  WOver f tWeight (ZPatch z) (.const c)

def VOn (z : 𝓡) (x : V) (c : ℝ) := On z x.1 c ∧ On z x.2 c

variable {d e : ℝ} {z : 𝓡}

lemma on {f : Qpkt} (h : Pale w f d) (z) : On z f d :=
  h.bound.restrict (subset_univ _)

def Wind.target (u : Wind) := 1 + u.bias
def Wind.aim (u : Wind) := axial u.target

lemma Wind.Fair.target (hu : u.Fair) : Pale .narrow u.target 1 :=
  (Pale.one.add hu.bias).mono (by simp)

structure Tilt (u : Wind) (z : 𝓡) (d e : ℝ) (Y : Qpkt) : Prop where
  dz : On z (dz Y) d
  da : On z (da Y) e
  time : On z (u.s * dt Y) d

structure Fit (a : Seed) (u : Wind) (z : 𝓡) (d e : ℝ) : Prop where
  nn : 0 ≤ d
  le : d ≤ e
  one : e ≤ 1
  root : Tilt u z d e a.root.Y
  momentum : VOn z (a.root.k' u - u.aim) (d * e)
  change : Tilt u z d e a.Z

structure Bill (a : Seed) (u : Wind) (z : 𝓡) (d e : ℝ) (x : Vertex) : Prop where
  energy : On z (a.energy u x.1 - u.bias * x.1.1) (d ^ 2)
  flux : VOn z (a.flux u x.1 x.2 - axial (u.bias * x.2)) (d * e)
  drift : VOn z (a.v' u x.1 - u.aim) (d * e)

namespace Fit
variable (g : Fit a u z d e)
include g

lemma nn' : 0 ≤ e := g.nn.trans g.le

lemma nonneg : 0 ≤ d * e := mul_nonneg g.nn g.nn'

local macro "rate " g:ident : tactic =>
  `(tactic| cost_le [($g).nn, ($g).nn', ($g).le, ($g).one])

lemma total : Tilt u z d e a.Y :=
  ⟨by rw [Seed.Y, map_add]; exact g.root.dz.add_same g.change.dz,
   by rw [Seed.Y, map_add]; exact g.root.da.add_same g.change.da,
   by rw [Seed.Y, map_add, mul_add]; exact g.root.time.add_same g.change.time⟩

/-- Normalized Hamiltonian, less a tangent about the target drift
(i.e. the tangent of the horizontal energy there). -/
private def excess (u : Wind) (Y : Qpkt) (k : V) :=
  u.s ^ 2 * ham Y k - u.target * (u.s • k).1 + halfQ * u.target ^ 2

variable {Y : Qpkt} {k : V}
omit g in
private lemma square :
    let p := u.s • k
    let c := (chart Y).atSpeed u.s
    excess u Y k =
      halfQ * ((p.1 - u.target) ^ 2 + c.gi * p.2 ^ 2 - c.a * (c.phase p) ^ 2) := by
  intro p c
  rw [excess, ham, ← Chart.ham_atSpeed]
  change halfQ * (p.1 * p.1 + p.2 * (c.gi * p.2) - c.a * c.phase p ^ 2)
     - u.target * p.1 + _ = _
  linear_combination u.target * p.1 * two_mul_halfQ

private lemma price (hu : u.Fair) (b : Graph w Y) (l : Tilt u z d e Y)
    (v : VOn z (u.s • k - u.aim) (d * e)) :
    On z (excess u Y k) (d ^ 2) ∧ VOn z (u.s • vel Y k - u.aim) (d * e) := by
  let p := u.s • k
  let c := (chart Y).atSpeed u.s
  have ax : On z (p.1 - u.target) (d * e) := v.1
  have ag : On z p.2 (d * e) := sub_zero p.2 ▸ v.2
  have i : On z c.gi 1 := on b.gi z
  have j : On z c.a 1 := on b.coeff z
  have bp : On z p.1 1 :=
    sub_add_cancel p.1 u.target ▸ (ax.cadd (on hu.target z)).le (by rate g)
  have phase : On z (c.phase p) d :=
    (l.time.cadd ((l.dz.cmul bp).cadd ((i.cmul l.da).cmul ag))).le (by rate g)
  constructor
  · rw [square]
    exact ((on (half (w := w)) z).cmul (((ax.cpow 2).cadd (i.cmul (ag.cpow 2))).csub
      (j.cmul (phase.cpow 2)))).le (by rate g)
  · rw [vel, ← Chart.vel_atSpeed, Chart.vel, sub_right_comm]
    exact ⟨(ax.csub ((j.cmul phase).cmul l.dz)).le (by rate g), by
      change On _ (_ - 0 - _) _
      rw [sub_zero]
      exact ((i.cmul ag).csub ((j.cmul phase).cmul (i.cmul l.da))).le (by rate g)⟩

/-- Energy is quadratic *even at a patch with an extra axial gain*. -/
lemma bill (hu : u.Fair) (ha : a.Sound u w) {x : Vertex}
    (h : VOn z x.1 (d * e)) (m : On z x.2 1) : Bill a u z d e x := by
  obtain ⟨eb, vb⟩ := g.price hu (ha.calm.graph w) g.root g.momentum
  have root : VOn z (a.root.v' u - u.aim) (d * e) := by
    rwa [Root.k, ha.calm.near.vel_mom] at vb
  have k : u.s • a.k u x.1 = u.s • a.root.k + x.1 := by rw [Seed.k, smul_add, hu.cancelV']
  have dk : VOn z (u.s • a.k u x.1 - u.aim) (d * e) := by
    rw [k, add_sub_right_comm]
    exact ⟨g.momentum.1.add_same h.1, g.momentum.2.add_same h.2⟩
  obtain ⟨ey, v⟩ := g.price hu ha.graph g.total dk
  refine ⟨?_, ?_, v⟩
  · have id : a.energy u x.1 - u.bias * x.1.1 =
        excess u a.Y (a.k u x.1) - excess u a.root.Y a.root.k := by
      rw [Seed.energy, excess, excess, k, Prod.fst_add, Wind.target]
      ring
    rw [id]
    exact ey.sub_same eb
  · have δ : VOn z (a.v' u x.1 - a.root.v' u) (d * e) :=
      sub_sub_sub_cancel_right _ _ u.aim ▸ ⟨v.1.sub_same root.1, v.2.sub_same root.2⟩
    have c : axial 1 + axial u.bias = u.aim := Prod.ext rfl (zero_add _)
    have β : axial (u.bias * x.2) = x.2 • axial u.bias :=
      Prod.ext (mul_comm ..) (mul_zero _).symm
    rw [Seed.flux_eq, β, add_sub_assoc, ← smul_sub, sub_sub, c]
    have m₀ := on ha.calm.mass z
    exact ⟨((m₀.cmul δ.1).cadd (m.cmul v.1)).le (by simp),
      ((m₀.cmul δ.2).cadd (m.cmul v.2)).le (by simp)⟩

end Fit

end HarmonicTransfer.SpinPadding

end

end OAI.MathematicalPhysics.NavierStokes
