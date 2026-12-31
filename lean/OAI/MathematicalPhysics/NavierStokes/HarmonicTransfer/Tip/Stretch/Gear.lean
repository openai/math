module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Stretch.Duet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.DirectionalDerivative

/-!
# Generating-function stretch gears

Two scalar channels `a`, `b` and the generating function
`x*y + time*a(x)*b(y)` define area-preserving maps from
`(x + time*a*b', y)` to `(x, y + time*a'*b)` as long as the
mixed derivative is positive. Here `time` is a smooth cut of a
time parameter, to obtain a smooth isotopy constant for early and
late times.

With localized channels this device gives a localized implementation
of arbitrary-range scalar transitions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Tip.Stretch
open Analysis.AsymptoticField ScalarLine Set Filter Topology
open scoped FastCol
variable [Scale]

open Function
open Meridian (jac)

def throttle (t : 𝓡) := cstep (-1 + 3 * t)

theorem regular_throttle : Regular throttle := by unfold throttle; fun_prop
theorem jet_throttle (x) : JetBound (dirs 1) throttle x 1 :=
  jet_aff (t := -1) (k := 3) (cjet_cstep _) (by trop)

/-- One scalar channel. -/
structure Reed where
  f : 𝓡 → 𝓡
  d : 𝓡 → 𝓡

structure Reed.Good (a : Reed) : Prop extends Line a.f a.d where
  jet : ∀ x, JetBound (dirs 1) a.f x 1

theorem Reed.Good.jet_d {a : Reed} (h : a.Good) (x) : JetBound (dirs 1) a.d x 1 := by
  simpa using h.toLine.jetNorm_d (h.jet x) zero_lt_one

/-- Gear: the mixed derivative `mixed` determines invertibility for
both the forward `run` and backward `back` equations. Reverse gear
`rev`: channels exchanged, hence forward and backward exchanged
(with coordinates transposed). -/
structure Gear where
  a : Reed
  b : Reed

namespace Gear
variable (g : Gear)

def push (t y x : 𝓡) : 𝓡 :=
  x + throttle t * g.a.f x * g.b.d y

def mixed (t y x : 𝓡) : 𝓡 :=
  1 + throttle t * g.a.d x * g.b.d y

def pick (t : 𝓡) (p : 𝓡 × 𝓡) : 𝓡 :=
  invFun (g.push t p.2) p.1

def rev : Gear := ⟨g.b, g.a⟩

def run (t : 𝓡) (p : 𝓡 × 𝓡) : 𝓡 × 𝓡 :=
  (g.pick t p, g.rev.push t (g.pick t p) p.2)

def back (t : 𝓡) (p : 𝓡 × 𝓡) : 𝓡 × 𝓡 :=
  (g.rev.run t p.swap).swap

theorem mixed_rev (t x y) : g.rev.mixed t x y = g.mixed t y x := by
  simp only [mixed, rev]
  ring

structure Good : Prop where
  first : g.a.Good
  second : g.b.Good
  pos : ∀ t y x, 0 < g.mixed t y x

namespace Good
variable {g : Gear} (h : g.Good)
include h

theorem reverse : g.rev.Good :=
  ⟨h.second, h.first, fun t x y => by rw [mixed_rev]; exact h.pos ..⟩

theorem road (t y) : Road (g.push t y) (g.mixed t y) := by
  refine Line.road ⟨RegularOn.id.add (((RegularOn.const _).mul h.first.reg).mul (.const _)),
    fun x => (hasDerivAt_id' x).add (((h.first.hd x).const_mul _).mul_const _)⟩
    (h.pos t y) (fun x => ?_)
  rw [push, add_sub_cancel_left]
  trop [(jet_throttle t).norm, (h.first.jet x).norm, (h.second.jet_d y).norm]

/-- Defining formula. -/
theorem act (t x y) :
    g.run t (g.push t y x, y) = (x, g.rev.push t x y) := by
  simp [run, pick, (h.road t y).left]

theorem undo (t x y) :
    g.back t (x, g.rev.push t x y) = (g.push t y x, y) :=
  congrArg Prod.swap (h.reverse.act t y x)

theorem left (t) : LeftInverse (g.back t) (g.run t) := by
  rintro ⟨x, y⟩
  obtain ⟨u, rfl⟩ := (h.road t y).bij.2 x
  rw [h.act, h.undo]

theorem right (t) : RightInverse (g.back t) (g.run t) := by
  rintro ⟨x, y⟩
  obtain ⟨v, rfl⟩ := (h.reverse.road t x).bij.2 y
  rw [h.undo, h.act]

theorem still {t} (ht : throttle t = 0) (p) :
    g.run t p = p := by
  rcases p with ⟨x, y⟩
  simpa [push, ht] using h.act t x y

theorem idle (t) {p : 𝓡 × 𝓡}
    (hp : g.a.f p.1 = 0 ∧ g.a.d p.1 = 0 ∨ g.b.f p.2 = 0 ∧ g.b.d p.2 = 0) :
    g.run t p = p := by
  have := h.act t p.1 p.2
  rcases hp with e | e <;> simpa [push, rev, e] using this

theorem vertical_line {z} (hz : g.a.f z = 0) (t p) :
    (g.run t p).1 = z ↔ p.1 = z := by
  rcases p with ⟨x, y⟩
  have hr := h.road t y
  obtain ⟨w, rfl⟩ := hr.bij.2 x
  have e : g.push t y z = z := by simp [Gear.push, hz]
  rw [h.act]
  exact hr.bij.1.eq_iff.symm.trans (iff_of_eq (congrArg (g.push t y w = ·) e))

theorem horizontal_line {z} (hz : g.b.f z = 0) (t p) :
    (g.run t p).2 = z ↔ p.2 = z := by
  have e : (g.back t (g.run t p)).2 = z ↔ (g.run t p).2 = z :=
    h.reverse.vertical_line hz t (g.run t p).swap
  rw [h.left t p] at e
  exact e.symm

end Good

theorem plateau {t s} (ht : throttle t = throttle s) :
    g.run t = g.run s := by
  have e (g : Gear) : g.push t = g.push s := by funext y x; simp [push, ht]
  funext p
  simp only [run, pick, e]

section

variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

/-- Regular family of gears. -/
structure Family (k : X → Gear) : Prop where
  good : ∀ x, (k x).Good
  af : Regular fun p : X × 𝓡 => (k p.1).a.f p.2
  bf : Regular fun p : X × 𝓡 => (k p.1).b.f p.2

theorem Good.const {g : Gear} (h : g.Good) : Family (fun _ : X => g) :=
  ⟨fun _ => h, h.first.reg.after RegularOn.id.snd, h.second.reg.after RegularOn.id.snd⟩

namespace Family
variable {k : X → Gear}

theorem reverse (h : Family k) : Family (fun x => (k x).rev) :=
  ⟨fun _ => (h.good _).reverse, h.bf, h.af⟩

variable {Y : Type} {Y₀ : ℕ → Type}
  [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

theorem bd (h : Family k) : Regular fun p : X × 𝓡 => (k p.1).b.d p.2 :=
  line_joint (fun x => (h.good x).second.toLine) h.bf

theorem regular_push (h : Family k) {f : Y → X} {t y x : Y → 𝓡}
    (hf : Regular f) (ht : Regular t) (hy : Regular y) (hx : Regular x) :
    Regular fun p => (k (f p)).push (t p) (y p) (x p) :=
  hx.add (((regular_throttle.after ht).mul (h.af.after (hf.prod hx))).mul
    (h.bd.after (hf.prod hy)))

variable [ModelVectorSpace X X₀] {t : X → 𝓡} {p : X → 𝓡 × 𝓡}

theorem regular_pick (h : Family k) (ht : Regular t) (hp : Regular p) :
    Regular fun x => (k x).pick (t x) (p x) :=
  Road.regular_solve (F := fun x => (k x).push (t x) (p x).2)
    (h.regular_push RegularOn.id.fst (ht.after RegularOn.id.fst)
      (hp.snd.after RegularOn.id.fst) RegularOn.id.snd)
    (D := fun x => (k x).mixed (t x) (p x).2) (fun x => (h.good x).road ..) hp.fst

theorem regular_run (h : Family k) (ht : Regular t) (hp : Regular p) :
    Regular fun x => (k x).run (t x) (p x) :=
  (h.regular_pick ht hp).prod (h.reverse.regular_push .id ht (h.regular_pick ht hp) hp.snd)

theorem regular_back (h : Family k) (ht : Regular t) (hp : Regular p) :
    Regular fun x => (k x).back (t x) (p x) := by
  have r := h.reverse.regular_run ht (hp.snd.prod hp.fst)
  exact r.snd.prod r.fst

end Family

end

namespace Good

variable {g : Gear} (h : g.Good)
include h

theorem regular_run (t) : Regular (g.run t) := h.const.regular_run (.const _) .id
theorem regular_back (t) : Regular (g.back t) := h.const.regular_back (.const _) .id

/-- The generating function equations give
`run ∘ A = B`, and equal positive Jacobians for A and B since
both are the mixed derivative. -/
theorem jac_run (t p) : jac (g.run t) p = 1 := by
  rcases p with ⟨x', y⟩
  obtain ⟨x, rfl⟩ := (h.road t y).bij.2 x'
  let z := (x, y)
  let A (p : 𝓡 × 𝓡) := (g.push t p.2 p.1, p.2)
  let B (p : 𝓡 × 𝓡) := (p.1, g.rev.push t p.1 p.2)
  let F := uncurry (g.push t)
  let G := uncurry (g.rev.push t)
  have rf : Regular F := h.const.regular_push .id (.const _) RegularOn.id.fst RegularOn.id.snd
  have rg : Regular G := h.reverse.const.regular_push .id (.const _) RegularOn.id.fst RegularOn.id.snd
  have a v : HasRegularDerivAlongAt z v A (dirDerivWithin univ v.swap F (y, x), v.2) :=
    ((HasRegularDerivAlongAt.id.snd.prod HasRegularDerivAlongAt.id.fst).after F
      (rf.regAt univ_mem)).prod HasRegularDerivAlongAt.id.snd
  have b v : HasRegularDerivAlongAt z v B (v.1, dirDerivWithin univ v G z) :=
    HasRegularDerivAlongAt.id.fst.prod ((rg.regAt univ_mem).cdat _)
  have ja : jac A z = g.mixed t y x := by
    rw [jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ A, (a _).eqn, (a _).eqn]
    simp only [Meridian.wedge, mul_one, zero_mul, sub_zero]
    exact ((h.road t y).dirDerivWithin_right rf x 1).trans (one_mul _)
  have jb : jac B z = g.mixed t y x := by
    rw [jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ B, (b _).eqn, (b _).eqn, ← mixed_rev]
    simp only [Meridian.wedge, one_mul, mul_zero, sub_zero]
    exact ((h.reverse.road t x).dirDerivWithin_right rg y 1).trans (one_mul _)
  have eq : (fun p => g.run t (A p)) = B := funext fun _ => h.act ..
  change jac (g.run t) (A z) = _
  refine mul_right_cancel₀ (h.pos t y x).ne' ?_
  nth_rw 1 [← ja]
  rw [← Meridian.jac_comp ((h.regular_run t).regAt univ_mem).diff (a 0).reg.diff, eq, jb, one_mul]

theorem jac_back (t p) : jac (g.back t) p = 1 := by
  have eq : (fun p => g.run t (g.back t p)) = (fun p => p) := funext (h.right t)
  have j := Meridian.jac_comp (x := p) ((h.regular_run t).regAt univ_mem).diff
    ((h.regular_back t).regAt univ_mem).diff
  rw [eq, Meridian.jac_id, h.jac_run, one_mul] at j
  exact j.symm

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {x : X} {P : Set X} {t y v : X → 𝓡}

theorem jet_push (ht : CJetOffset P t x 1) (hy : CJetOffset P y x 1)
    (hv : CJetOffset P v x 1) :
    CJetOffset P (fun p => g.push (t p) (y p) (v p)) x 1 :=
  (hv.add ((((jet_throttle _).comp_offset ht).mul
    ((h.first.jet _).comp_offset hv)).mul
    ((h.second.jet_d _).comp_offset hy)).toOffset).mono (by simp)

end

variable {e : ℝ} (pos : 0 < e) (le : e ≤ 1) (bound : ∀ t y x, e ≤ ‖g.mixed t y x‖)
include pos le bound

/-- In costing the isotopy, an inverse-function estimate spends
`e²` on directional width. Here `e` is a lower bound on the sharp
norm of the mixed derivative. -/
theorem jet_pick (p) : CJetOffset (dirs (e ^ 2)) (uncurry g.pick) p 1 := by
  let q (p : 𝓡 × 𝓡) := g.push p.1 p.2
  let i := uncurry g.pick
  have ri : Regular i := h.const.regular_pick RegularOn.id.fst RegularOn.id.snd
  let j (u : 𝓡 × 𝓡 × 𝓡) := (u.1, u.2.2)
  have jm : CJetOffset (dirs 1) j p 1 :=
    (varJet p).fst.prod_same (varJet p).snd.snd
  let z := (j p, i p)
  have zjet : CJetOffset (dirs 1) (uncurry q) z 1 :=
    h.jet_push (varJet z).fst.fst (varJet z).fst.snd (varJet z).snd
  have eq : (fun u => uncurry q (j u, i u)) = (fun u => u.2.1) :=
    funext fun _ => (h.road _ _).right _
  have rq : Regular (uncurry q) :=
    h.const.regular_push .id RegularOn.id.fst.fst RegularOn.id.fst.snd RegularOn.id.snd
  have k := PositiveOrderJetBound.implicit_ball (i := i) (x := p) (K := e⁻¹)
    (ri.regAt univ_mem) jm.toMap zjet.toMap
    (eq.symm ▸ (varJet p).snd.fst.toMap)
    (fun v => by
      rw [Road.dirDerivWithin_right rq (show Road (q (j p)) _ from h.road _ _)]
      trop [pos, bound (j p).1 (j p).2 (i p)])
    zero_le_one (inv_nonneg.mpr pos.le) pos le (by trop [pos])
  rw [mul_one, mul_one] at k
  exact (k.toOffset pos.le).mono le

theorem jet_run (p) : CJetOffset (dirs (e ^ 2)) (uncurry g.run) p 1 := by
  have i := (varJet p).mono_set (show dirs (e ^ 2) ⊆ dirs 1 from
    fun _ hv => le_trans hv (pow_le_one₀ pos.le le))
  have a := h.jet_pick pos le bound p
  exact a.prod_same (h.reverse.jet_push i.fst a i.snd.snd)

theorem jet_back (p) : CJetOffset (dirs (e ^ 2)) (uncurry g.back) p 1 := by
  let s (p : 𝓡 × 𝓡 × 𝓡) := (p.1, p.2.swap)
  have i := CJetOffset.id_box p (sq_nonneg e)
  have j : CJetOffset (dirs (e ^ 2)) s p (e ^ 2) :=
    i.fst.prod_same (i.snd.snd.prod_same i.snd.fst)
  have b := (h.reverse.jet_run pos le (fun t x y => by rw [mixed_rev]; apply bound)
    (s p)).comp_ball j
  exact b.snd.prod_same b.fst

end Good
end Gear

/-!
## Choosing the two generating-function factors

Operationally they come as a stretch channel (determined by a
Duet) and a cutoff linear channel (here called a collar). The
mixed partial estimate is the compatibility requirement on the two.
We may use them in either order, using the backwards gear map if
stretching in the second direction.
-/

namespace Reed

def translate (r : Reed) (c : 𝓡) : Reed where
  f x := r.f (x - c)
  d x := r.d (x - c)

theorem Good.shift {r : Reed} (h : r.Good) (c) : (r.translate c).Good where
  reg := h.reg.after (RegularOn.id.sub (.const c))
  hd x := ((h.hd _).comp x ((hasDerivAt_id' _).sub_const c)).congr_deriv (mul_one _)
  jet x := (h.jet _).comp (f := fun x => x - c)
    ((PositiveOrderJetBound.id (by simp [dirs]) subset_rfl).sub_const c)

def add (r s : Reed) : Reed where
  f x := r.f x + s.f x
  d x := r.d x + s.d x

theorem Good.add {r s : Reed} (h : r.Good) (k : s.Good) : (r.add s).Good where
  reg := h.reg.add k.reg
  hd x := (h.hd x).add (k.hd _)
  jet x := ((h.jet x).add (k.jet _)).mono (max_self _).le

end Reed

/-- A collar with a core on which its displacement channel agrees
with identity, and a flank of prescribed width. -/
structure Collar where
  a : 𝓡
  b : 𝓡

namespace Collar
open Window

structure OK (c : Collar) : Prop extends Window.OK c.a c.b where
  ac : ‖c.a‖ ≤ 1
  bc : ‖c.b‖ = 1

def reed (c : Collar) : Reed where
  f x := pane c.a c.b x * x
  d x := pane c.a c.b x - bell c.a c.b x * |x|

def pair (c : Collar) (z : Bool → 𝓡) : Reed :=
  (c.reed.translate (z true)).add (c.reed.translate (z false))

namespace OK
variable {c : Collar} {x : 𝓡} (h : c.OK)
include h

theorem core (hx : |x| ≤ c.a) : c.reed.f x = x ∧ c.reed.d x = 1 := by
  simp [reed, h.toOK.inner hx]

theorem out (hx : c.a + c.b ≤ |x|) : c.reed.f x = 0 ∧ c.reed.d x = 0 := by
  simp [reed, h.toOK.pane_zero hx, h.toOK.bell_zero hx]

theorem good : c.reed.Good where
  reg := (pane_line ..).reg.mul .id
  hd x := (((pane_line ..).hd x).mul (hasDerivAt_id' x)).congr_deriv (by
    rw [(h.toOK.sides _).2.2]
    simp only [reed]
    ring)
  jet x := by
    rcases le_or_gt |x| (c.a + c.b) with le | gt
    · have j := jet_pane c.a c.b x
      rw [h.bc] at j
      have hx : ‖x‖ ≤ 1 := by ctrop (mode := fine) [le, h.ac, h.bc]
      exact (j.mul (.id hx (fun _ hv => hv))).mono (by simp)
    apply JetBound.congr ((JetBound.const 0).mono (by simp))
    exact (continuous_abs.continuousAt.eventually (lt_mem_nhds gt)).mono
      (fun _ hy => (h.out (le_of_lt hy)).1)

theorem slope {W} (n : 0 ≤ W) (lo : W * (c.a + c.b) ≤ c.b) (x) :
    -(3 / 4) ≤ W / 2 * c.reed.d x ∧ c.reed.d x ≤ 1 := by
  rcases le_total (c.a + c.b) |x| with hx | hx
  · rw [(h.out hx).2]
    norm_num
  have low := (mul_le_mul_of_nonneg_left hx n).trans lo
  refine ⟨?_, (sub_le_self _ (mul_nonneg (h.toOK.bell_mem x).1 (abs_nonneg x))).trans
    (h.toOK.pane_mem x).2⟩
  simp only [reed, mul_sub]
  have fee := (mul_le_mul_of_nonneg_left low (h.toOK.bell_mem x).1).trans
    ((le_div_iff₀ h.pos).mp (h.toOK.bell_mem x).2)
  linarith only [fee, mul_nonneg n (h.toOK.pane_mem x).1]

theorem good_pair (z) : (c.pair z).Good :=
  (h.good.shift _).add (h.good.shift _)

variable {z : Bool → 𝓡}

theorem pair_eq (i : Bool) (hx : c.a + c.b ≤ |x - z (!i)|) :
    (c.pair z).f x = c.reed.f (x - z i) ∧ (c.pair z).d x = c.reed.d (x - z i) := by
  cases i <;> simp only [Bool.not_true, Bool.not_false] at hx <;>
    simp [pair, Reed.add, Reed.translate, h.out hx]

end OK
end Collar

namespace Duet

def reed (p : Duet) (E F : 𝓡) : Reed where
  f x := p.back E F x - x
  d x := p.rate E F x - 1

theorem Good.good_reed {p : Duet} (h : p.Good) {E F} (hE : 1 ≤ E) (hF : E ≤ F) :
    (p.reed E F).Good where
  reg := (h.back_road hE (hE.trans hF)).reg.sub .id
  hd x := ((h.back_road hE (hE.trans hF)).hd x).sub (hasDerivAt_id' x)
  jet x := h.jet_back_sub hE hF x

end Duet

/-- A stretch mechanism with a Duet and some collar-like second reed. -/
structure Drive where
  p : Duet
  c : Reed

namespace Drive
variable (d : Drive)

def gear (E F : 𝓡) : Gear := ⟨d.p.reed E F, d.c⟩

structure Good : Prop where
  duet : d.p.Good
  collar : d.c.Good
  /-- Allows a steep negative slope on narrow stretches
  (`W` times slope at least -1.5). -/
  slope : ∀ y, -(3 / 4) ≤ d.p.r.W / 2 * d.c.d y ∧ d.c.d y ≤ 1

namespace Good

private theorem compatible {t r k a : 𝓡}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (slope : -(3 / 4) ≤ a * k ∧ k ≤ 1) (r1 : r ≤ 1 + a) :
    min r (1 / 4) ≤ 1 + t * (r - 1) * k := by
  rcases le_total r 1 with low | high
  · have u : t * k ≤ 1 := (mul_le_of_le_one_right ht slope.2).trans ht'
    apply (min_le_left ..).trans
    linear_combination mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr u)
  apply (min_le_right ..).trans
  have tp := mul_nonneg ht (sub_nonneg.mpr high)
  rcases le_total 0 k with k0 | k0
  · linarith only [mul_nonneg tp k0]
  have v := (mul_le_of_le_one_left (sub_nonneg.mpr high) ht').trans (sub_le_iff_le_add'.mpr r1)
  linarith only [slope.1.trans (mul_le_mul_of_nonpos_right v k0)]

variable {d : Drive} (h : d.Good) {E F : 𝓡} (hE : 1 ≤ E) (hF : E ≤ F)
include h hE hF

private theorem floor (t y x) :
    min (d.p.rate E F x) (1 / 4) ≤ (d.gear E F).mixed t y x :=
  compatible (cstep_nonneg _) (cstep_le_one _) (h.slope y) (h.duet.rate_le hE hF x)

theorem good : (d.gear E F).Good where
  first := h.duet.good_reed hE hF
  second := h.collar
  pos t y x := (lt_min ((h.duet.back_road hE (hE.trans hF)).pos x)
    (by norm_num)).trans_le (h.floor hE hF t y x)

theorem mixed (t y x) : ‖E / F‖ ≤ ‖(d.gear E F).mixed t y x‖ := by
  ctrop (mode := fine) [h.floor hE hF t y x, h.duet.rate_lo hE hF x,
    (h.duet.back_road hE (hE.trans hF)).pos x, hE, hF]

/-- When the collar is linear with slope one. -/
theorem run_core (x) {y} (hy : d.c.d y = 1) :
    (d.gear E F).run 1 (d.p.back E F x, y) =
      (x, y + (d.p.rate E F x - 1) * d.c.f y) := by
  have e := (h.good hE hF).act 1 x y
  have t : throttle 1 = 1 := cstep_one_of_one_le (by norm_num)
  simpa [Gear.push, gear, Duet.reed, Gear.rev, t, hy, mul_comm] using e

theorem run_out (t x y)
    (off : (∀ b, d.p.r.W ≤ |x - d.p.c b|) ∨ d.c.f y = 0 ∧ d.c.d y = 0) :
    (d.gear E F).run t (x, y) = (x, y) := by
  apply (h.good hE hF).idle
  rcases off with far | off
  · exact .inl ⟨sub_eq_zero.mpr (h.duet.back_out hE (hE.trans hF) far),
      sub_eq_zero.mpr (h.duet.rate_out _ (hE.trans hF) far)⟩
  exact .inr off

omit hF in
theorem run_same (t q) : (d.gear E E).run t q = q :=
  (h.good hE le_rfl).idle t (.inl ⟨sub_eq_zero.mpr (h.duet.back_same hE _),
    sub_eq_zero.mpr (h.duet.rate_same hE _)⟩)

omit hE hF in
theorem family {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
      [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {e f : X → 𝓡} (re : Regular e) (rf : Regular f) (ge : ∀ x, 1 ≤ e x) (gf : ∀ x, e x ≤ f x) :
    Gear.Family (fun x => d.gear (e x) (f x)) where
  good x := h.good (ge x) (gf x)
  af := (h.duet.regular_back re rf ge (fun _ => (ge _).trans (gf _))).sub RegularOn.id.snd
  bf := h.collar.reg.after RegularOn.id.snd

end Good
end Drive

end HarmonicTransfer.Tip.Stretch

end

end OAI.MathematicalPhysics.NavierStokes
