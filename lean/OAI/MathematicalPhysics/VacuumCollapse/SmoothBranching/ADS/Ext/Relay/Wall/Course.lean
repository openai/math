module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Limit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDefs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZRead.Builtin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcLimits
import Mathlib.Tactic.LinearCombination

/-!
# The wall chart: leading formulas

This file sets up the chart model (`orbit`) and also the
concept of trajectories with estimates (`Course.Ready`, at the end).
For the model we give the basic calculus here: rendering, analyticity
and derivatives; the angular frame and the meridian determinant.

Use colatitude `a` and angular time `t` since the turn. `ϕ` and `u` are longitude
and physical date at the turn. Work on the northern chart; the southern
copies are its reversal.

As well as describing a limit of the rulings, we'll use these predicted
positions to actually launch them (at a suitable value of `t`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc

open Ops

abbrev Vec (A : Type) := Fin 3 → A
abbrev Pt (A : Type) := Fin 4 → A
abbrev Param (A : Type) := Vec A × A

variable {A : Type} [Field A] [Ops A]

/-- `true` on the south. -/
def flip (b : Bool) (x : Pt A) : Pt A :=
  if b then ![-x 0, x 1, -x 2, -x 3] else x

def polar (ϕ a : A) : Vec A :=
  ![sin a * cos ϕ, sin a * sin ϕ, cos a]

def east (ϕ : A) : Vec A :=
  ![-sin ϕ, cos ϕ, 0]

/-- Great circle at angular time `t`. -/
def unit (w : Copy) (ϕ a t : A) : Vec A :=
  cos t • polar ϕ a - (w.sign * sin t) • east ϕ

def unitDot (w : Copy) (ϕ a t : A) : Vec A :=
  (-sin t) • polar ϕ a - (w.sign * cos t) • east ϕ

/-- Leading angular/radial variables of a ruling, and date.
The parameter is `((ϕ,a,u), t)`. -/
def orbit (p : A) (w : Copy) (b : Param A) : A × Vec A × A :=
  let x := b.1
  let t := b.2
  (x 2 + sqrt 27 * t, unit w (x 0) (x 1) t, radial p w (x 1) t)

def orbitDot (p : A) (w : Copy) (b : Param A) : A × Vec A × A :=
  let x := b.1
  let t := b.2
  (sqrt 27, unitDot w (x 0) (x 1) t, radialDot p w (x 1) t)

/-- Cartesian version. -/
def predict (p s : A) (w : Copy) (b : Param A) : Pt A :=
  let x := orbit p w b
  Matrix.vecCons x.1 ((3 + s * x.2.2) • x.2.1)

def predictDot (p s : A) (w : Copy) (b : Param A) : Pt A :=
  let x := orbit p w b
  let dx := orbitDot p w b
  Matrix.vecCons dx.1 ((s * dx.2.2) • x.2.1 + (3 + s * x.2.2) • dx.2.1)

end

/-!
## Rendering the wall launch
-/

section
open scoped ZoomCalc.ZRead
open Ultra ZoomCalc

open Ops
variable [Zoom] {p : K} {P : Hy ℝ}

section
variable {x : K} {y : Hy ℝ}

theorem decimal_read (m : ℕ) (s : Bool) (e : ℕ) :
    Reads (OfScientific.ofScientific m s e : K) (OfScientific.ofScientific m s e) := by
  have h := Reads.real ((OfScientific.ofScientific m s e : ℚ) : ℝ)
  rw [map_ratCast] at h
  simpa only [Rat.cast_ofScientific] using h

theorem sin_read (h : Reads x y) : Reads (sin x) (sin y) := h.sin
theorem cos_read (h : Reads x y) : Reads (cos x) (cos y) := h.cos
theorem sqrt_read (h : Reads x y) : Reads (sqrt x) (sqrt y) := h.sqrt
theorem rise_read (h : Reads x y) : Reads (rise x) (rise y) := h.smoothTransition

theorem sh_read (h : Reads x y) (g : ExpOK x) (l : ExpOK (-x)) :
    Reads (sh x) (sh y) :=
  (((h.exp g).sub (h.neg.exp l)).div (.ofNat 2) (by norm_num)).congr
    (.of_forall (Real.sinh_eq _).symm)

theorem ch_read (h : Reads x y) (g : ExpOK x) (l : ExpOK (-x)) :
    Reads (ch x) (ch y) :=
  (((h.exp g).add (h.neg.exp l)).div (.ofNat 2) (by norm_num)).congr
    (.of_forall (Real.cosh_eq _).symm)

end

attribute [local zread] decimal_read sin_read cos_read sqrt_read rise_read sh_read ch_read

@[local zread]
theorem sign_read (w : Copy) : Reads (w.sign : K) w.sign := by
  cases w
  · exact Reads.one
  · exact Reads.one.neg

theorem low_read (w : Copy) (hp : Reads p P) :
    Reads (low p w) (low P w) := by
  unfold low
  split <;> zread [hp]

theorem high_read (w : Copy) (hp : Reads p P) :
    Reads (high p w) (high P w) := by
  unfold high
  split <;> zread [hp]

theorem tip_read (w : Copy) (hp : Reads p P) :
    Reads (tip p w) (tip P w) := by
  unfold tip
  split <;> zread [hp]

variable {a : K} {A : Hy ℝ}

theorem hoist_read (w : Copy) (hp : Reads p P) (pn : p ≠ 0) (ha : Reads a A) :
    Reads (hoist p w a) (hoist P w A) := by
  unfold hoist
  zread [hp, ha]
  exact pn

attribute [local zread] tip_read

@[local zread]
theorem vel_read (hp : Reads p P) (pp : 0 < p) (ha : Reads a A) :
    Reads (vel p a) (vel P A) := by
  unfold vel
  zread [hp, ha]
  exact (K.sqrt_pos.mpr pp).ne'

@[local zread]
theorem center_read (w : Copy) (ha : Reads a A) :
    Reads (center w a) (center w A) := by
  unfold center
  zread [ha]

variable {t : K} {T : Hy ℝ}

@[local zread]
theorem radial_read (hp : Reads p P) (pp : 0 < p) (w : Copy)
    (ha : Reads a A) (ht : Reads t T) (g : ExpOK t) (l : ExpOK (-t)) :
    Reads (radial p w a t) (radial P w A T) := by
  unfold radial
  zread [hp, ha, ht] <;> assumption

@[local zread]
theorem radialDot_read (hp : Reads p P) (pp : 0 < p) (w : Copy)
    (ha : Reads a A) (ht : Reads t T) (g : ExpOK t) (l : ExpOK (-t)) :
    Reads (radialDot p w a t) (radialDot P w A T) := by
  unfold radialDot
  zread [hp, ha, ht] <;> assumption

@[local zread]
theorem unit_read (w : Copy) {z : K} {Z : Hy ℝ}
    (hz : Reads z Z) (ha : Reads a A) (ht : Reads t T) :
    Reads (unit w z a t) (unit w Z A T) := by
  unfold unit polar east
  zread [hz, ha, ht]

@[local zread]
theorem unitDot_read (w : Copy) {z : K} {Z : Hy ℝ}
    (hz : Reads z Z) (ha : Reads a A) (ht : Reads t T) :
    Reads (unitDot w z a t) (unitDot w Z A T) := by
  unfold unitDot polar east
  zread [hz, ha, ht]

theorem flip_read (f : Bool) {x : Pt K} {X : Hy (Pt ℝ)} (hx : Reads x X) :
    Reads (flip f x) (flip f X) := by
  unfold flip
  split <;> zread [hx]

variable {b : Param K} {B : Hy (Param ℝ)}

@[local zread]
theorem orbit_read (hp : Reads p P) (pp : 0 < p) (w : Copy)
    (hb : Reads b B) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    Reads (orbit p w b) (orbit P w B) := by
  dsimp only [orbit]
  zread [hp, hb] <;> assumption

@[local zread]
theorem orbitDot_read (hp : Reads p P) (pp : 0 < p) (w : Copy)
    (hb : Reads b B) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    Reads (orbitDot p w b) (orbitDot P w B) := by
  dsimp only [orbitDot]
  zread [hp, hb] <;> assumption

variable {s : K} {S : Hy ℝ}

theorem predict_read (hp : Reads p P) (pp : 0 < p) (hs : Reads s S) (w : Copy)
    (hb : Reads b B) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    Reads (predict p s w b) (predict P S w B) := by
  dsimp only [predict]
  zread [hp, hs, hb] <;> assumption

theorem predictDot_read (hp : Reads p P) (pp : 0 < p) (hs : Reads s S) (w : Copy)
    (hb : Reads b B) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    Reads (predictDot p s w b) (predictDot P S w B) := by
  dsimp only [predictDot]
  zread [hp, hs, hb] <;> assumption

end

/-!
## Analyticity of leading rulings
-/

section
open scoped ZoomCalc.ZMove
open Ultra ZoomCalc

open Ops Set

variable [Zoom] [ElemTheory] {a ϕ t : K → K} {a₀ ϕ₀ t₀ : K}

section

variable (ha : Arc a) (hϕ : Arc ϕ) (ht : Arc t)
variable (wa : MapsTo a delta (disc 0 a₀)) (wϕ : MapsTo ϕ delta (disc 0 ϕ₀))
  (wt : MapsTo t delta (disc 0 t₀))

include ha wa
private theorem sinArc : Arc (fun x => sin (a x)) := hol_sin _ ha wa

private theorem cosArc : Arc (fun x => cos (a x)) := hol_cos _ ha wa

include hϕ wϕ
private theorem polarArc : Arc (fun x => polar (ϕ x) (a x)) := by
  unfold polar
  zmove [sinArc ha wa, cosArc ha wa, sinArc hϕ wϕ, cosArc hϕ wϕ]

omit ha wa in
private theorem eastArc : Arc (fun x => east (ϕ x)) := by
  unfold east
  zmove [sinArc hϕ wϕ, cosArc hϕ wϕ]

include ht wt

theorem unitArc (w : Copy) : Arc (fun x => unit w (ϕ x) (a x) (t x)) := by
  unfold unit
  zmove [polarArc ha hϕ wa wϕ, eastArc hϕ wϕ, sinArc ht wt, cosArc ht wt]

theorem unitDotArc (w : Copy) : Arc (fun x => unitDot w (ϕ x) (a x) (t x)) := by
  unfold unitDot
  zmove [polarArc ha hϕ wa wϕ, eastArc hϕ wϕ, sinArc ht wt, cosArc ht wt]

omit hϕ wϕ ha wa
variable (g : ExpOK t₀) (l : ExpOK (-t₀))

include l
private theorem negExp : Arc (fun x => (-t x).exp) := by
  apply hol_exp l ht.neg
  intro x hx
  show High 0 (-t x - -t₀)
  rw [neg_sub_neg]
  exact (mem_disc.mp (wt hx)).sub_symm

include g

theorem shArc : Arc (fun x => sh (t x)) := by
  change Arc (fun x => ((t x).exp - (-t x).exp) / 2)
  have e : Arc (fun x => (t x).exp) := hol_exp g ht wt
  zmove [e, negExp ht wt l]

theorem chArc : Arc (fun x => ch (t x)) := by
  change Arc (fun x => ((t x).exp + (-t x).exp) / 2)
  have e : Arc (fun x => (t x).exp) := hol_exp g ht wt
  zmove [e, negExp ht wt l]

include ha wa

theorem radialArc (p : K) (w : Copy) : Arc (fun x => radial p w (a x) (t x)) := by
  unfold radial center vel
  zmove [sinArc ha wa, shArc ht wt g l, chArc ht wt g l, ha]

theorem radialDotArc (p : K) (w : Copy) : Arc (fun x => radialDot p w (a x) (t x)) := by
  unfold radialDot center vel
  zmove [sinArc ha wa, shArc ht wt g l, chArc ht wt g l, ha]

end

section

variable (p : K) (w : Copy) {b : Param K} (g : ExpOK b.2) (l : ExpOK (-b.2))
include g l

theorem orbitHol : Hol (orbit p w) (disc 0 b) := by
  intro h hh wh
  have c (i) : MapsTo (fun t => (h t).1 i) delta (disc 0 (b.1 i)) :=
    fun _ ht => (mem_disc.mp (wh ht)).fst.apply i
  have d : MapsTo (fun t => (h t).2) delta (disc 0 b.2) :=
    fun _ ht => (mem_disc.mp (wh ht)).snd
  dsimp only [orbit]
  refine Arc.pair ?_ (.pair ?_ ?_)
  · zmove [hh]
  · exact unitArc (hh.fst.apply 1) (hh.fst.apply 0) hh.snd (c _) (c _) d w
  · exact radialArc (hh.fst.apply 1) hh.snd (c _) d g l p w

theorem orbitDotHol : Hol (orbitDot p w) (disc 0 b) := by
  intro h hh wh
  have c (i) : MapsTo (fun t => (h t).1 i) delta (disc 0 (b.1 i)) :=
    fun _ ht => (mem_disc.mp (wh ht)).fst.apply i
  have d : MapsTo (fun t => (h t).2) delta (disc 0 b.2) :=
    fun _ ht => (mem_disc.mp (wh ht)).snd
  dsimp only [orbitDot]
  refine Arc.pair ?_ (.pair ?_ ?_)
  · zmove [hh]
  · exact unitDotArc (hh.fst.apply 1) (hh.fst.apply 0) hh.snd (c _) (c _) d w
  · exact radialDotArc (hh.fst.apply 1) hh.snd (c _) d g l p w

theorem predictHol (s : K) : Hol (predict p s w) (disc 0 b) := by
  intro h hh wh
  dsimp only [predict]
  have a : Arc (fun t => orbit p w (h t)) := orbitHol p w g l hh wh
  zmove [a]

theorem predictDotHol (s : K) : Hol (predictDot p s w) (disc 0 b) := by
  intro h hh wh
  dsimp only [predictDot]
  have a : Arc (fun t => orbit p w (h t)) := orbitHol p w g l hh wh
  have d : Arc (fun t => orbitDot p w (h t)) := orbitDotHol p w g l hh wh
  zmove [a, d]

end

theorem hoistHol {p : K} (hp : Low 0 p) (w : Copy) (b : K) :
    Hol (hoist p w) (disc 0 b) := by
  intro h hh wh
  have A : Arc (fun t => h t / p) := by zmove [hh]
  have a (t) (ht : t ∈ delta) : High 0 (h t / p - b / p) := by
    rw [← sub_div]
    simpa using (mem_disc.mp (wh ht)).div hp
  dsimp only [hoist]
  refine (Arc.const _).mul (.sub ?_ ?_)
  · refine hol_smoothTransition (10 * (b / p - 0.75))
      ((Arc.const 10).mul (A.sub (.const 0.75))) ?_
    intro t ht
    simp only [mem_disc, ← mul_sub, sub_sub_sub_cancel_right]
    simpa using (Price.ofNat 10).mul_high (a t ht)
  · refine hol_smoothTransition (50 * (0.38 - b / p))
      ((Arc.const 50).mul ((Arc.const 0.38).sub A)) ?_
    intro t ht
    simp only [mem_disc, ← mul_sub, sub_sub_sub_cancel_left]
    simpa using (Price.ofNat 50).mul_high (a t ht).sub_symm

omit [ElemTheory] in
theorem flipArc {h : K → Pt K} (hh : Arc h) (s : Bool) :
    Arc (fun t => flip s (h t)) := by
  unfold flip
  split <;> zmove [hh]

end

/-!
## Tangent to a leading ruling

We give first variations (including the radial one in aperture).
-/

section
open Ultra ZoomCalc

open Ops

section
variable {A : Type} [Field A] [Ops A]

def slope (p : A) (w : Copy) (a t : A) :=
  w.sign * cos a * (1 - ch t) - sh t / sqrt p

def slopeDot (p : A) (w : Copy) (a t : A) :=
  -(w.sign * cos a * sh t) - ch t / sqrt p

def south (ϕ a : A) : Vec A :=
  ![cos a * cos ϕ, cos a * sin ϕ, -sin a]

def spin (x : Vec A) : Vec A :=
  ![-x 1, x 0, 0]
end

variable [Zoom] {X : Type} [Add X] [SMul K X] {x v : X}

theorem difCons {n : ℕ} {f : X → K} {g : X → Fin n → K} {df dg}
    (hf : HasDifZ f x v df) (hg : HasDifZ g x v dg) :
    HasDifZ (fun y => Matrix.vecCons (f y) (g y)) x v (Matrix.vecCons df dg) := by
  refine hasDifZ_pi_iff.mpr ?_
  intro j
  cases j using Fin.cases
  · exact hf
  · rename_i j
    simpa only [Matrix.cons_val_succ] using hg.apply j

theorem difEmpty :
    HasDifZ (fun _ => ![] : X → Fin 0 → K) x v ![] :=
  hasDifZ_pi_iff.mpr (fun j => Fin.elim0 j)

private theorem divC {f : X → K} {df} (hf : HasDifZ f x v df) (c : K) :
    HasDifZ (fun y => f y / c) x v (df / c) := by
  simpa only [div_eq_mul_inv, mul_zero, add_zero] using hf.mul (.const c⁻¹)

private theorem cMul (c : K) {f : X → K} {df} (hf : HasDifZ f x v df) :
    HasDifZ (fun y => c * f y) x v (c * df) := hf.const_smul c

variable [ElemTheory]
variable (p : K) (w : Copy)
variable {ϕ a t : X → K} {dϕ da dt : K}

private theorem difSin (ht : HasDifZ t x v dt) :
    HasDifZ (fun y => sin (t y)) x v (cos (t x) * dt) := ht.sin

private theorem difCos (ht : HasDifZ t x v dt) :
    HasDifZ (fun y => cos (t y)) x v (-sin (t x) * dt) := ht.cos

theorem dif_sh (ht : HasDifZ t x v dt) (g : ExpOK (t x)) (l : ExpOK (-t x)) :
    HasDifZ (fun y => sh (t y)) x v (ch (t x) * dt) := by
  apply (divC ((ht.exp g).sub (ht.neg.exp l)) 2).congr_value
  change _ = ((t x).exp + (-t x).exp) / 2 * dt
  ring

theorem dif_ch (ht : HasDifZ t x v dt) (g : ExpOK (t x)) (l : ExpOK (-t x)) :
    HasDifZ (fun y => ch (t y)) x v (sh (t x) * dt) := by
  apply (divC ((ht.exp g).add (ht.neg.exp l)) 2).congr_value
  change _ = ((t x).exp - (-t x).exp) / 2 * dt
  ring

private theorem difCenter (ha : HasDifZ a x v da) :
    HasDifZ (fun y => center w (a y)) x v (w.sign * (cos (a x) * da)) :=
  cMul _ (difSin ha)

omit [ElemTheory] in
private theorem difVel (ha : HasDifZ a x v da) :
    HasDifZ (fun y => vel p (a y)) x v (0 - da / sqrt p) :=
  (HasDifZ.const 0.0001).sub (divC ha _)

theorem dif_radial (ha : HasDifZ a x v da) (ht : HasDifZ t x v dt)
    (g : ExpOK (t x)) (l : ExpOK (-t x)) :
    HasDifZ (fun y => radial p w (a y) (t y)) x v
      (slope p w (a x) (t x) * da + radialDot p w (a x) (t x) * dt) := by
  have c := difCenter w ha
  apply ((c.add (((HasDifZ.const (tip p w)).sub c).mul (dif_ch ht g l))).add
    ((difVel p ha).mul (dif_sh ht g l))).congr_value
  unfold slope radialDot
  ring

theorem dif_radialDot (ha : HasDifZ a x v da) (ht : HasDifZ t x v dt)
    (g : ExpOK (t x)) (l : ExpOK (-t x)) :
    HasDifZ (fun y => radialDot p w (a y) (t y)) x v
      (slopeDot p w (a x) (t x) * da + (radial p w (a x) (t x) - center w (a x)) * dt) := by
  have c := difCenter w ha
  apply ((((HasDifZ.const (tip p w)).sub c).mul (dif_sh ht g l)).add
    ((difVel p ha).mul (dif_ch ht g l))).congr_value
  unfold slopeDot radial
  ring

theorem dif_polar (hϕ : HasDifZ ϕ x v dϕ) (ha : HasDifZ a x v da) :
    HasDifZ (fun y => polar (ϕ y) (a y)) x v
      (dϕ • spin (polar (ϕ x) (a x)) + da • south (ϕ x) (a x)) := by
  apply (difCons ((difSin ha).mul (difCos hϕ))
    (difCons ((difSin ha).mul (difSin hϕ)) (difCons (difCos ha) difEmpty))).congr_value
  ext j
  fin_cases j <;> simp [spin, polar, south] <;> ring

theorem dif_east (hϕ : HasDifZ ϕ x v dϕ) :
    HasDifZ (fun y => east (ϕ y)) x v (dϕ • spin (east (ϕ x))) := by
  apply (difCons (difSin hϕ).neg (difCons (difCos hϕ)
    (difCons (.const 0) difEmpty))).congr_value
  ext j
  fin_cases j <;> simp [spin, east] <;> ring

omit [ElemTheory] in
private theorem spin_sub (a b : K) (P Q : Vec K) :
    spin (a • P - b • Q) = a • spin P - b • spin Q := by
  ext j
  fin_cases j <;> simp [spin]
  ring

theorem dif_unit (hϕ : HasDifZ ϕ x v dϕ) (ha : HasDifZ a x v da)
    (ht : HasDifZ t x v dt) :
    HasDifZ (fun y => unit w (ϕ y) (a y) (t y)) x v
      (dϕ • spin (unit w (ϕ x) (a x) (t x))
        + (cos (t x) * da) • south (ϕ x) (a x)
        + dt • unitDot w (ϕ x) (a x) (t x)) := by
  apply (((difCos ht).smul (dif_polar hϕ ha)).sub
    ((cMul w.sign (difSin ht)).smul (dif_east hϕ))).congr_value
  unfold unit unitDot
  rw [spin_sub]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem dif_unitDot (hϕ : HasDifZ ϕ x v dϕ) (ha : HasDifZ a x v da)
    (ht : HasDifZ t x v dt) :
    HasDifZ (fun y => unitDot w (ϕ y) (a y) (t y)) x v
      (dϕ • spin (unitDot w (ϕ x) (a x) (t x))
        + (-sin (t x) * da) • south (ϕ x) (a x)
        - dt • unit w (ϕ x) (a x) (t x)) := by
  apply (((difSin ht).neg.smul (dif_polar hϕ ha)).sub
    ((cMul w.sign (difCos ht)).smul (dif_east hϕ))).congr_value
  unfold unit unitDot
  rw [spin_sub]
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

section
variable {A : Type} [Field A] [Ops A]

def orbitVar (p : A) (w : Copy) (b k : Param A) : A × Vec A × A :=
  let ϕ := b.1 0
  let a := b.1 1
  let t := b.2
  let dϕ := k.1 0
  let da := k.1 1
  let dt := k.2
  (k.1 2 + sqrt 27 * dt,
    dϕ • spin (unit w ϕ a t) + (cos t * da) • south ϕ a + dt • unitDot w ϕ a t,
    slope p w a t * da + radialDot p w a t * dt)

def orbitVarDot (p : A) (w : Copy) (b k : Param A) : A × Vec A × A :=
  let ϕ := b.1 0
  let a := b.1 1
  let t := b.2
  let dϕ := k.1 0
  let da := k.1 1
  let dt := k.2
  (0,
    dϕ • spin (unitDot w ϕ a t) + (-sin t * da) • south ϕ a - dt • unit w ϕ a t,
    slopeDot p w a t * da + (radial p w a t - center w a) * dt)

def packVar (s : A) (q r : A × Vec A × A) : Pt A :=
  Matrix.vecCons r.1 ((s * r.2.2) • q.2.1 + (3 + s * q.2.2) • r.2.1)

def predictVar (p s : A) (w : Copy) (b k : Param A) :=
  packVar s (orbit p w b) (orbitVar p w b k)
end

variable {b : X → Param K} {k : Param K}

theorem dif_orbit (hb : HasDifZ b x v k)
    (g : ExpOK (b x).2) (l : ExpOK (-(b x).2)) :
    HasDifZ (fun y => orbit p w (b y)) x v (orbitVar p w (b x) k) :=
  ((hb.fst.apply 2).add (cMul (sqrt 27) hb.snd)).pair <|
    (dif_unit w (hb.fst.apply 0) (hb.fst.apply 1) hb.snd).pair <|
      dif_radial p w (hb.fst.apply 1) hb.snd g l

theorem dif_orbitDot (hb : HasDifZ b x v k)
    (g : ExpOK (b x).2) (l : ExpOK (-(b x).2)) :
    HasDifZ (fun y => orbitDot p w (b y)) x v (orbitVarDot p w (b x) k) :=
  (HasDifZ.const (sqrt (27 : K))).pair <|
    (dif_unitDot w (hb.fst.apply 0) (hb.fst.apply 1) hb.snd).pair <|
      dif_radialDot p w (hb.fst.apply 1) hb.snd g l

theorem dif_predict (s : K) (hb : HasDifZ b x v k)
    (g : ExpOK (b x).2) (l : ExpOK (-(b x).2)) :
    HasDifZ (fun y => predict p s w (b y)) x v (predictVar p s w (b x) k) := by
  have h := dif_orbit p w hb g l
  have e := (HasDifZ.const 3).add (cMul s h.snd.snd)
  rw [zero_add] at e
  exact difCons h.fst (e.smul h.snd.fst)

def predictVarDot {A : Type} [Field A] [Ops A] (p s : A) (w : Copy)
    (b k : Param A) : Pt A :=
  let q := orbit p w b
  let r := orbitDot p w b
  let dq := orbitVar p w b k
  let dr := orbitVarDot p w b k
  Matrix.vecCons dr.1 <|
    ((s * dr.2.2) • q.2.1 + (s * r.2.2) • dq.2.1)
    + ((s * dq.2.2) • r.2.1 + (3 + s * q.2.2) • dr.2.1)

theorem dif_predictDot (s : K) (hb : HasDifZ b x v k)
    (g : ExpOK (b x).2) (l : ExpOK (-(b x).2)) :
    HasDifZ (fun y => predictDot p s w (b y)) x v (predictVarDot p s w (b x) k) := by
  have h := dif_orbit p w hb g l
  have d := dif_orbitDot p w hb g l
  have e := (HasDifZ.const 3).add (cMul s h.snd.snd)
  rw [zero_add] at e
  exact difCons d.fst <| ((cMul s d.snd.snd).smul h.snd.fst).add (e.smul d.snd.fst)

section
variable {A : Type} [Field A] [Ops A]

omit [Zoom] [ElemTheory]

theorem orbitVar_time (p : A) (w : Copy) (b : Param A) :
    orbitVar p w b (0,1) = orbitDot p w b := by simp [orbitVar, orbitDot]

theorem predictVar_time (p s : A) (w : Copy) (b : Param A) :
    predictVar p s w b (0,1) = predictDot p s w b := by
  unfold predictVar
  rw [orbitVar_time]
  rfl
end

theorem dif_orbit_time (b : Param K) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    HasDifZ (orbit p w) b (0,1) (orbitDot p w b) := by
  rw [← orbitVar_time]
  exact dif_orbit p w .id g l

theorem dif_predict_time (s : K) (b : Param K) (g : ExpOK b.2) (l : ExpOK (-b.2)) :
    HasDifZ (predict p s w) b (0,1) (predictDot p s w b) := by
  rw [← predictVar_time]
  exact dif_predict p w s .id g l

end

/-!
## The turn basis along a ruling
-/

section
open Ultra ZoomCalc

theorem Copy.sign_sq {A : Type} [Field A] (w : Copy) : (w.sign : A)^2 = 1 := by
  unfold Copy.sign
  split <;> simp

theorem Copy.sign_ne {A : Type} [Field A] (w : Copy) : (w.sign : A) ≠ 0 := by
  unfold Copy.sign
  split <;> simp

open Ops
variable [Zoom] (w : Copy) (ϕ a t : K)

private theorem sc (x : K) : sin x ^ 2 + cos x ^ 2 = 1 := K.sin_sq_add_cos_sq _

local notation "P" => polar ϕ a
local notation "S" => south ϕ a
local notation "E" => east ϕ
local notation "N" => unit w ϕ a t
local notation "V" => unitDot w ϕ a t

@[local simp] theorem polar_polar : P ⬝ᵥ P = 1 := by
  simp [polar, dotProduct, Fin.sum_univ_three]
  linear_combination sin a ^ 2 * sc ϕ + sc a

@[local simp] theorem south_south : S ⬝ᵥ S = 1 := by
  simp [south, dotProduct, Fin.sum_univ_three]
  linear_combination cos a ^ 2 * sc ϕ + sc a

@[local simp] theorem east_east : E ⬝ᵥ E = 1 := by
  simp [east, dotProduct, Fin.sum_univ_three]
  linear_combination sc ϕ

@[local simp] theorem polar_south : P ⬝ᵥ S = 0 := by
  simp [polar, south, dotProduct, Fin.sum_univ_three]
  linear_combination sin a * cos a * sc ϕ

@[local simp] theorem south_polar : S ⬝ᵥ P = 0 := by
  rw [dotProduct_comm, polar_south]

@[local simp] theorem polar_east : P ⬝ᵥ E = 0 := by
  simp [polar, east, dotProduct, Fin.sum_univ_three]
  ring

@[local simp] theorem east_polar : E ⬝ᵥ P = 0 := by
  rw [dotProduct_comm, polar_east]

@[local simp] theorem south_east : S ⬝ᵥ E = 0 := by
  simp [south, east, dotProduct, Fin.sum_univ_three]
  ring

@[local simp] theorem east_south : E ⬝ᵥ S = 0 := by
  rw [dotProduct_comm, south_east]

@[local simp] theorem south_unit : S ⬝ᵥ N = 0 := by
  simp [unit, dotProduct_sub, dotProduct_smul]

@[local simp] theorem unit_south : N ⬝ᵥ S = 0 := by
  rw [dotProduct_comm, south_unit]

@[local simp] theorem south_unitDot : S ⬝ᵥ V = 0 := by
  simp [unitDot, dotProduct_sub, dotProduct_smul]

@[local simp] theorem unitDot_south : V ⬝ᵥ S = 0 := by
  rw [dotProduct_comm, south_unitDot]

@[local simp] theorem unit_unit : N ⬝ᵥ N = 1 := by
  simp [unit, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul]
  linear_combination sc t + sin t ^ 2 * (w.sign_sq (A := K))

@[local simp] theorem unitDot_unitDot : V ⬝ᵥ V = 1 := by
  simp [unitDot, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul]
  linear_combination sc t + cos t ^ 2 * (w.sign_sq (A := K))

@[local simp] theorem unit_unitDot : N ⬝ᵥ V = 0 := by
  simp [unit, unitDot, dotProduct_sub, sub_dotProduct, smul_dotProduct, dotProduct_smul]
  linear_combination sin t * cos t * (w.sign_sq (A := K))

@[local simp] theorem unitDot_unit : V ⬝ᵥ N = 0 := by
  rw [dotProduct_comm, unit_unitDot]

theorem spin_unit :
    spin N = (w.sign * sin t * cos a) • S - (w.sign * sin a) • V := by
  funext j
  have hs := w.sign_sq (A := K)
  fin_cases j <;> simp [spin, unit, unitDot, south, polar, east]
  · linear_combination -(w.sign * sin t * cos ϕ) * sc a + sin a * cos t * sin ϕ * hs
  · linear_combination -(w.sign * sin t * sin ϕ) * sc a - sin a * cos t * cos ϕ * hs
  · ring

theorem unit_spin : N ⬝ᵥ spin N = 0 := by
  simp [spin_unit, dotProduct_sub, dotProduct_smul]

theorem south_spin : S ⬝ᵥ spin N = w.sign * sin t * cos a := by
  simp [spin_unit, dotProduct_sub, dotProduct_smul]

theorem unitDot_spin : V ⬝ᵥ spin N = -(w.sign * sin a) := by
  simp [spin_unit, dotProduct_sub, dotProduct_smul]

theorem circle_det :
    (Matrix.of ![S,V,N]).det = -w.sign := by
  rw [Matrix.det_fin_three]
  simp [south, unit, unitDot, east, polar]
  linear_combination -w.sign * (sin t ^ 2 + cos t ^ 2) * (sin a ^ 2 + cos a ^ 2) * sc ϕ
    - w.sign * (sin t ^ 2 + cos t ^ 2) * sc a - w.sign * sc t

theorem unit_last : N 2 = cos a * cos t := by
  simp [unit, polar, east, mul_comm]

theorem unitDot_last : V 2 = -(cos a * sin t) := by
  simp [unitDot, polar, east, mul_comm]

end

/-!
## Slant and Jacobian

The physical (thin) Jacobian is governed, after normalization,
by the determinant of the meridian map.
-/

section
open Ultra ZoomCalc

open Ops Matrix
abbrev State (A : Type) := A × Vec A × A

section
variable {A : Type} [Field A]

/-- Parameter basis; longitude, aperture, date, angular time. -/
def axis : Fin 4 → Param A :=
  ![(![1,0,0],0), (![0,1,0],0), (![0,0,1],0), (0,1)]

def jacobian (f : Param A → Pt A) : Matrix (Fin 4) (Fin 4) A :=
  of (fun i j => f (axis j) i)

/-- Variation in a latitude frame with radial component normalized. -/
def slant (s : A) (u v : Vec A) (q r : State A) : Pt A :=
  let dx := (s * r.2.2) • q.2.1 + (3 + s * q.2.2) • r.2.1
  ![r.1, u ⬝ᵥ dx, v ⬝ᵥ dx, r.2.2]

private def basis (u v n : Vec A) :=
  of ![![1,0,0,0], vecCons 0 u, vecCons 0 v, vecCons 0 n]

private theorem det_basis (u v n : Vec A) :
    (basis u v n).det = (of ![u,v,n]).det := by
  rw [det_succ_column_zero]
  simp [Fin.sum_univ_four, basis]
  congr 1
  ext i j
  fin_cases i <;> simp

private theorem basis_dot (u v n x : Vec A) (d : A) (i : Fin 4) :
    basis u v n i ⬝ᵥ vecCons d x = ![d, u ⬝ᵥ x, v ⬝ᵥ x, n ⬝ᵥ x] i := by
  rw [dotProduct, Fin.sum_univ_succ]
  fin_cases i <;> simp [basis, dotProduct]
  simp [Fin.sum_univ_three]

theorem slant_det (s : A) (u v : Vec A) (q : State A) (r : Param A → State A)
    (norm : q.2.1 ⬝ᵥ q.2.1 = 1) (tan : ∀ k, q.2.1 ⬝ᵥ (r k).2.1 = 0) :
    (of ![u,v,q.2.1]).det * (jacobian (fun k => packVar s q (r k))).det =
      s * (jacobian (fun k => slant s u v q (r k))).det := by
  have d : (diagonal ![1,1,1,s]).det = s := by simp [Fin.prod_univ_four]
  rw [← det_basis, ← det_mul]
  conv => rhs; lhs; rw [← d]
  rw [← det_mul]
  congr 1
  ext i j
  rw [diagonal_mul]
  change basis u v q.2.1 i ⬝ᵥ packVar s q (r (axis j)) =
    _ * slant s u v q (r (axis j)) i
  rw [packVar, basis_dot]
  fin_cases i <;> simp [slant, dotProduct_add, dotProduct_smul, norm, tan]
end

section
variable {A : Type} [Field A]

private def grid (r d a b c h g : A) (k : Param A) : Pt A :=
  ![k.1 2 + d * k.2,
    r * (k.1 0 * a + b * k.1 1),
    r * (k.1 0 * c + k.2),
    h * k.1 1 + g * k.2]

private theorem grid_det (r d a b c h g : A) :
    (jacobian (grid r d a b c h g)).det = -(r^2 * (a*h + b*c*g)) := by
  have m : jacobian (grid r d a b c h g) =
      (!![0,r*a,r*c,0; 0,r*b,0,h; 1,0,0,0; d,0,r,g]).transpose := by
    ext i j
    simp only [jacobian, grid, axis, transpose_apply, of_apply]
    fin_cases j <;> simp
  rw [m, det_succ_column _ 2, Fin.sum_univ_four]
  simp
  rw [det_fin_three]
  simp [show Fin.succAbove (2 : Fin 4) 1 = 1 from rfl,
    show Fin.succAbove (2 : Fin 4) 2 = 3 from rfl]
  ring

def meridianDet [Ops A] (p : A) (w : Copy) (a t : A) :=
  sin a * cos t * radialDot p w a t - cos a * sin t * slope p w a t
end

variable [Zoom] (p s : K) (w : Copy) (b : Param K)

local notation "a" => Prod.fst b 1
local notation "t" => Prod.snd b
local notation "S" => south (Prod.fst b 0) a
local notation "V" => unitDot w (Prod.fst b 0) a t
local notation "r" => (3 + s * radial p w a t)

theorem orbit_tan (k : Param K) :
    (orbit p w b).2.1 ⬝ᵥ (orbitVar p w b k).2.1 = 0 := by
  simp [orbitVar, orbit, dotProduct_add, dotProduct_smul,
    unit_south, unit_spin, unit_unitDot]

private theorem orbit_slant :
    (fun k => slant s S V (orbit p w b) (orbitVar p w b k)) =
      grid r (sqrt 27) (w.sign * sin t * cos a) (cos t) (-(w.sign * sin a))
        (slope p w a t) (radialDot p w a t) := by
  funext k
  simp only [slant, orbit, orbitVar, dotProduct_add, dotProduct_smul,
    south_unit, south_unitDot, south_south, south_spin,
    unitDot_unit, unitDot_unitDot, unitDot_south, unitDot_spin,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  rfl

theorem orbit_slant_det :
    (jacobian (fun k => slant s S V (orbit p w b) (orbitVar p w b k))).det =
      w.sign * r^2 * meridianDet p w a t := by
  rw [orbit_slant, grid_det]
  unfold meridianDet
  ring

theorem predictVar_det :
    (jacobian (predictVar p s w b)).det =
      -s * r^2 * meridianDet p w a t := by
  have h := slant_det s S V (orbit p w b) (orbitVar p w b) (unit_unit ..) (orbit_tan p w b)
  rw [orbit_slant_det, orbit, circle_det] at h
  apply mul_left_cancel₀ (neg_ne_zero.mpr w.sign_ne)
  refine h.trans ?_
  ring

end

/-!
## A chart on a wall strip

We isolate the geometric estimates we'll need even when the meridian
picture doesn't hold exactly (for instance for the actual pencils
in a nonstationary nomination). We work with trajectories near the
predicted ones, controlling **first** derivatives as well as positions.

There's a twist for use at the pole. On one hand, we want a derivative
even of an aperture normal, so that we can use it in letting a
winding pencil cross the wall. On the other, controlling an arbitrary
second difference of trajectories could require more curvature regularity
than we have. But we can reach certain mixed second derivatives, including
ones where one differentiation is along an approximate symmetry.
Later we'll make a judicious choice of normal.
-/

open Ultra ZoomCalc

/-- A trajectory chart, in the normalized coordinates of `orbit`.
Thus for the south-facing copy, positions are already reversed. -/
abbrev Course (A : Type) := Param A → State A

section
variable {A : Type} [Field A] [Ops A]

/-- To Cartesian (`s` is photon width). -/
def cart (s : A) (x : State A) : Pt A :=
  Matrix.vecCons x.1 ((3 + s * x.2.2) • x.2.1)

/-- Physical position on the chart in an actual wing. -/
def Course.place (c : Course A) (s : A) (b : Bool) (z : Param A) : Pt A :=
  flip b (cart s (c z))
end

variable [Zoom]

/-- Largest needed angle band and travel. -/
def band (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Set.Icc (0.05*p) (1.15*p) ∧ |z.2| ≤ 1.159}

def shift (z : Param K) (θ : K) : Param K := z + θ • axis 0

def decked (x y : Param K) : Prop :=
  ∃ k, IntK k ∧ y = shift x (k*(2*K.pi))

namespace Course
variable (c : Course K)
open ZoomCalc.Cart (size)

def speed (z : Param K) : State K := difZ c z (0, 1)

def yawError (z : Param K) : State K :=
  difZ c z (axis 0) - (0, spin (c z).2.1, 0)

def timeError (z : Param K) : State K :=
  difZ c z (axis 2) - (1, 0, 0)

/-- Trajectory chart with its two tiers of accuracy. -/
structure Ready (p : K) (w : Copy) (err tiny : K) : Prop where
  temper : ∃ r : ℝ, ∀ z ∈ band p, Hol c (disc r z)
  lifts : LiftsOn c (band p)
  unit (z) : z ∈ band p → (c z).2.1 ⬝ᵥ (c z).2.1 = 1
  periodic {x y} : x ∈ band p → decked x y → c y = c x
  launch (z) : z ∈ band p → z.2 = hoist p w (z.1 1) → c z = orbit p w z
  pos (z) : z ∈ band p → size (c z - orbit p w z) ≤ err
  var (z d) : z ∈ band p → size d ≤ 1 →
    size (difZ c z d - orbitVar p w z d) ≤ err
  varDot (z d) : z ∈ band p → size d ≤ 1 →
    size (difZ c.speed z d - orbitVarDot p w z d) ≤ err
  yaw (z) : z ∈ band p → size (c.yawError z) ≤ tiny
  time (z) : z ∈ band p → size (c.timeError z) ≤ tiny
  d_yaw (z d) : z ∈ band p → size d ≤ 1 → size (difZ c.yawError z d) ≤ tiny
  d_time (z d) : z ∈ band p → size d ≤ 1 → size (difZ c.timeError z d) ≤ tiny

def Link (p : K) (r : Hy (Course ℝ)) : Prop :=
  ModelsOn c r (band p)

/-- Size of change of charts, e.g. across a spectator variation. -/
structure Dist (p : K) (b : Course K) (d : K) : Prop where
  pos (z) : z ∈ band p → size (c z - b z) ≤ d
  var (z v) : z ∈ band p → size v ≤ 1 → size (difZ c z v - difZ b z v) ≤ d

/-- Price of change of charts, e.g. comparing different years. -/
structure Close (p : K) (b : Course K) (rate : ℝ) : Prop where
  pos (z) : z ∈ band p → Price rate (c z - b z)
  var (z v) : z ∈ band p → size v ≤ 1 → Price rate (difZ c z v - difZ b z v)

/-- Slightly inset band. -/
def sheet (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Set.Icc (0.06*p) (1.14*p) ∧ |z.2| ≤ 1.158}

/-- A few important consequences, for use even in completing
the pencils. -/
structure Sound (p s : K) : Prop where
  inj {x y} (g) : x ∈ sheet p → y ∈ sheet p →
    c.place s g y = c.place s g x → decked x y
  jac (g z) : z ∈ sheet p →
    |(jacobian (difZ (c.place s g) z)).det| ∈ Set.Icc (s*p^2) (s/p^2)

end Course

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall
