module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeWireExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ReaderExec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.RibbonHinge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Cost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Spec.Pilot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.PolyBudget
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write.Glow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Quad.Kernel

/-!
# Writing: coordinates, stencil and calibration

For Cr–Cs, adapted as follows:

* Use polynomial coordinates, so the substitutions for generating
  replay can be done to sufficient accuracy with feasible coefficients.
* Make use of a **short** launch (so time dependence of geometry can
  also be treated polynomially, except factors like scalar amplitude).
* The angular synthesis shift is arranged to return (essentially) the
  aligned angular coordinates at the emission; no nonlinear angular
  correction of the tapes is necessary.

Here are contracts supplying the preparations for this, for writing at
any active stack and lane.

The coordinate systems at a writing mark:

* x (Euler, relative to the mark, time difference `x 0`);
* p = (T,V,Y) (interaction coordinates). We use a polynomial map
  `tvy` x giving p and also an inverse substitution `back`;
* aligned coordinates of a replay packet on the red ray. In particular
  `observe` gives the three spatial coordinates scaled up to the
  destination stack, and `zoom` is a polynomial for returning to p.

The `stencil` represents the local linear wave operator in the p-coordinates.
We include commutation with time cutoffs, needed at the launch ramp.

The calibration uses the mixed coefficient on the red ray, as the replay
columns are defined after division by this coefficient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ultra Code Stab Param Cal Feas EAlg WJ
open Low Bridge
open Ultra.Budget (level)
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
open scoped Topology

sb_fix_matrix

variable [Device] [WriterMap] [Ribbons] [Bench] [Stock] [Annual] [Colors]

/-! ## The mark (does not use the playback) -/

structure MarkKnown (k : Hy ℤ) (l : Hy Lane) : Prop where
  canvas_mark : Ev ((jobCanvas k l).mark = gateMark k l)
  write : Ev (jobCanvas k l).write
  a_pos : Ev (0 < (jobCanvas k l).a)
  a : (jobCanvas k l).a ≐[level YY] 1
  a_red : Ev ((jobCanvas k l).a = (jobRed k l).a)
  time_lim : Lim (gateTime k l - start k)

structure MarkComp [Session] (W : Work) (k : Var ℤ) (l : Hy Lane) : Prop where
  mark : Comp (plan .low) W (gateMark k l - tx (start k) 0)
  time : Comp (plan .low) W (gateTime k l - start k)
  a : Comp (plan .low) W (jobCanvas k l).a

class MarkReady : Prop where
  known [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → MarkKnown k l
  comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W k b s → ∀ {l : Hy Lane}, Ev (l ∈ active) → MarkComp W k l

variable [Playback] [RedRead]

/-! ## Input from the station -/

/-- Aligned chart recentered at the writing mark. -/
def slot : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x =>
    RedRead.chart (cal.labelStack k) (tx (gateTime k l + x 0) (sp x)) - gateMark k l

def gateMixed : Hy (ℤ → Lane → ℝ → ℝ) :=
  fun k l Δ => RedRead.mixed (cal.labelStack k) (gateTime k l + Δ)

/-- The longitudinal and angular labels see the calibrated aligned coordinates.
Only the pure angular Taylor vanishing and low-order statements are needed. -/
structure AlignedLabel (d : ℕ) (v : V 3 → ℝ) (y : V 3 → V 2) (r : V 3) : Prop where
  longitudinal : deriv (fun z => v (tx z 0)) 0 = r 0
  pure : jnorm d (fun z => v (tx 0 z)) 0 = 0
  zero : y 0 = 0
  angular (θ : V 2) : fderiv ℝ (fun z => y (tx 0 z)) 0 θ = sp r * θ

structure SlotAligned (k : Hy ℤ) (l : Hy Lane) : Prop where
  center : Ev (gateMark k l =
    RedRead.chart (cal.labelStack k) (tx (gateTime k l) 0))
  label : Ev (∀ t : ℝ,
    let s := cal.labelStack k
    let c := fun z => RedRead.chart s (tx t z)
    AlignedLabel invHalf ((jobRed k l).V ∘ c) ((jobRed k l).Y ∘ c)
      ((rates s).dil (gateTime k l - t)))

structure SlotComp [Session] (W : Work) (k : Var ℤ) (l : Hy Lane) : Prop where
  pos {x : Var (V 4)} : Comp (plan .low) W x →
    (∀ [Point], Active W → ‖x‖ ≺[level YY] 1) →
    Comp (plan .low) W (slot k l x)
  mixed {Δ : Var ℝ} : Comp (plan .low) W Δ →
    (∀ [Point], Active W → Δ ≺[level YY] 1) →
    Comp (plan .low) W (gateMixed k l Δ)

class ArenaSlot : Prop where
  aligned [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → SlotAligned k l
  comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W k b s → ∀ {l : Hy Lane}, Ev (l ∈ active) → SlotComp W k l

/-! ## Substitutions -/

def tvy : Hy (ℤ → Lane → V 4 → V 4) :=
  fun k l x =>
    let w := jobCanvas k l
    tx (w.T x) (tx (w.V x) (w.Y x))

/-- Stack dilation **from mark time**. -/
def stackDil : Hy (ℤ → Lane → V 3) :=
  fun k l => (rates (cal.labelStack k)).dil (origin k - gateTime k l)

/-- Where we are in aligned coordinates, in destination stack units.
Here X, unlike x, is **absolute**, not relative to the writing mark. -/
def observe : Hy (ℤ → V 4 → V 3) :=
  fun k X =>
    let s := cal.labelStack k
    (rates s).dil (origin k - X 0) * sp (RedRead.unchart s X)

class Arena where
  /-- Polynomial approximation to the inverse of tvy. -/
  back : Hy (ℤ → Lane → V 4 → V 4)
  /-- Polynomial approximation to p = tvy x in variables
  `tx (x 0) (observe ...)`. -/
  zoom : Hy (ℤ → Lane → V 4 → V 4)

export Arena (back zoom)
variable [Arena] [Angular]

/-- Phase polynomial as a function of p. -/
def sendU : Hy (ℤ → Lane → Fin 4 → V 4 → ℝ) :=
  fun k l i p => (jobCanvas k l).U i (back k l p)

/-- Angular adjustment before detuning. -/
def rayOffset : Hy (ℤ → Lane → V 4 → V 2) :=
  fun k l p => shear k l *ᵥ ![sendU k l 1 p, sendU k l 2 p] - offset k l (p 0)

/-- Where to synthesize the angular Fourier series after detuning. -/
def screen : Hy (ℤ → Lane → V 4 → V 2) :=
  fun k l p =>
    rayOffset k l p + ((jobCanvas k l).a * p 0 * p 1 / h k) • slope k

section
variable [Scale]

/-- Neighborhood for the polynomial substitutions. -/
abbrev Patch (x : Hy (V 4)) := Cost (0.1 * ρ) x

/-- Box on which to compare the polynomials in aligned coordinates
to the originals. -/
structure Box (z : Hy (V 3)) : Prop where
  longitudinal : Cost (-0.90 * α) (z 0)
  angular : Cost (-0.01 * α^2) (sp z)

/-- In stack units this box sees near-identity geometry. -/
structure Sees (k : Hy ℤ) (l : Hy Lane) (z : Hy (V 3)) (p : Hy (V 4)) : Prop where
  size : Cost ρ p
  coord : Cost (0.04 * α) (stackDil k l * sp p - z)
  angle {t : Hy ℝ} : Cost (0.18 * α) t →
    Cost (0.04 * α) (sp (stackDil k l) * screen k l (tx t (sp p)) - sp z)

structure InFocus (k : Hy ℤ) (l : Hy Lane) (x : Hy (V 4)) (z : Hy (V 3)) : Prop where
  size : Cost ρ x
  zoom_err : Cost (100 * A) (zoom k l (tx (x 0) z) - tvy k l x)
  tvy : Sees k l z (tvy k l x)

/-- Dilation bounds used for the box geometry. Descriptor independent
of which dilation is used. -/
structure PitchSize (d : Hy (V 3)) : Prop where
  long : Cost (-1 + 0.193 * α) (d 0)
  unlong : Cost (1 - 0.207 * α) (d 0)⁻¹
  angle : Cost (-α + 0.192 * α^2) (sp d)
  unangle : Cost (α - 0.208 * α^2) (sp d)⁻¹

local notation "pol" => PolyBound 1241 sub

structure ArenaLaws (k : Hy ℤ) (l : Hy Lane) : Prop where
  U_poly (i : Fin 4) : pol ((jobCanvas k l).U i) 1
  B_poly : pol (jobCanvas k l).B 1
  T_poly : pol (jobCanvas k l).T 1
  V_poly : pol (jobCanvas k l).V 1
  Y_poly : pol (jobCanvas k l).Y 1
  tvy_poly : pol (tvy k l) 1
  back_poly : pol (back k l) 1
  send_poly (i : Fin 4) : pol (sendU k l i) 1
  zoom_poly : pol (zoom k l) 1
  U_zero : Ev (∀ i, (jobCanvas k l).U i 0 = 0)
  tvy_zero : Ev (tvy k l 0 = 0)
  back_zero : Ev (back k l 0 = 0)
  offset_eq : Ev (∀ t, offset k l t =
    shear k l *ᵥ ![sendU k l 1 (tx t 0), sendU k l 2 (tx t 0)])
  red {x : Hy (V 4)} : Patch x →
    Cost (100 * A) (tvy k l x - (jobRed k l).chart (gateMark k l + x))
  signed {x : Hy (V 4)} : Patch x →
    Cost (100 * A)
      (let w := jobCanvas k l; (∑ i, Hb.sign i * w.U i x) - w.a * w.V x * w.T x)
  left {x : Hy (V 4)} : Patch x → Cost (100 * A) (back k l (tvy k l x) - x)
  right {p : Hy (V 4)} : Patch p → Cost (100 * A) (tvy k l (back k l p) - p)
  size {x : Hy (V 4)} : Patch x → ‖x‖ ≲[sub] ‖tvy k l x‖
  time : ∃ u : Hy ℝ, Ev (0 < u) ∧ u ≐[level YY] 1 ∧
    ∀ {x : Hy (V 4)}, Patch x →
    (tvy k l x 0 - u * (x 0) ≲[sub] (x 0)^2 + ‖sp (tvy k l x)‖)

  ray {p : Hy (V 4)} : Patch p →
    ‖rayOffset k l p - sp (sp p)‖ ≲[sub]
      |p 1| + ‖sp (sp p)‖^2 + |p 0| * ‖sp (sp p)‖
  by_sockets {p : Hy (V 4)} : Patch p →
    ‖p‖ ≲[sub] |sendU k l 1 p| + |sendU k l 2 p| + |p 0| + |p 1|

  pitch : PitchSize (stackDil k l)
  zoom_sees {Δ : Hy ℝ} {z : Hy (V 3)} :
    Cost ρ Δ → Box z → Sees k l z (zoom k l (tx Δ z))
  focus {x : Hy (V 4)} :
    Cost ρ (x 0) → Box (observe k (gateMark k l + x)) →
    InFocus k l x (observe k (gateMark k l + x))
  capture {x : Hy (V 4)} :
    Patch x → Cost ρ (x 0) →
    Cost (-0.86 * α) (stackDil k l 0 * tvy k l x 1) →
    Cost (-0.005 * α^2) (sp (stackDil k l) * sp (sp (tvy k l x))) →
    Box (observe k (gateMark k l + x))
  capture_screen {x : Hy (V 4)} {t : Hy ℝ} :
    Patch x → Cost ρ (x 0) → Cost (0.18 * α) t →
    Cost (-0.86 * α) (stackDil k l 0 * tvy k l x 1) →
    Cost (-0.003 * α^2) (sp (stackDil k l) * screen k l (tx t (sp (tvy k l x)))) →
    Box (observe k (gateMark k l + x))
end

structure ArenaComp [Session] (W : Work) (k : Var ℤ) (l : Hy Lane) : Prop where
  dil : Comp (plan .low) W (stackDil k l)
  dil_inv : Comp (plan .low) W (stackDil k l)⁻¹
  U (i : Fin 4) {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W ((jobCanvas k l).U i x)
  B {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W ((jobCanvas k l).B x)
  T {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W ((jobCanvas k l).T x)
  Y {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W ((jobCanvas k l).Y x)
  tvy {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W (tvy k l x)
  back {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W (back k l x)
  zoom {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W (zoom k l x)
  send (i : Fin 4) {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W (sendU k l i x)
  V {x : Var (V 4)} : Comp (plan .low) W x →
    Comp (plan .low) W ((jobCanvas k l).V x)

class ArenaOK : Prop where
  laws [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → ArenaLaws k l
  comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W k b s → ∀ {l : Hy Lane}, Ev (l ∈ active) → ArenaComp W k l

/-! ## The wave operator -/

/-- Coefficients in interaction coordinates, plus those for commuting with
a function of time. Signed directly (so `act` negates `resid`). -/
abbrev Stencil := LC SymIx ℝ × V 4 × Matrix SymIx SymIx ℝ × ℝ

namespace Stencil

variable (s : Stencil)

abbrev a := s.1.a
abbrev b := s.1.b
abbrev c := s.1.c
abbrev m := s.2.1
abbrev low := s.2.2.1
abbrev d := s.2.2.2

/-- `a ∂∂ + b ∂ + c`. -/
def act (j : Jet2 (Ten ℂ)) : Ten ℂ :=
  -(s.1.toComplex.resid j)

/-- Coefficient multiplying one derivative of the time factor. -/
def com (j : Jet2 (Ten ℂ)) : Ten ℂ :=
  (∑ i, s.m i • j.1.2 i) + (s.low.map Complex.ofReal) *ᵥ j.1.1

/-- Expression with commutator. -/
def run (χ : ℝ → ℝ) (t : ℝ) (j : Jet2 (Ten ℂ)) : Ten ℂ :=
  χ t • s.act j + deriv χ t • s.com j + iteratedDeriv 2 χ t • s.d • j.1.1

end Stencil

class Projector where
  stencil : Hy (ℤ → Lane → Fld → V 4 → Stencil)
  /-- Leading mixed coefficient (both terms together). -/
  pmark : Hy (ℤ → Lane → ℝ)
  /-- Leading mixed commutator coefficient. -/
  rmark : Hy (ℤ → Lane → ℝ)

export Projector (stencil pmark rmark)
variable [Projector]

def real2 (v : Ten ℂ) : Ten ℝ := fun i => 2 * (v i).re

structure StencilLaws [Scale] (k : Hy ℤ) (l : Hy Lane) : Prop where
  pmark_unit : pmark k l ≐[level YY] 1
  rmark_unit : rmark k l ≐[level YY] 1
  arc : ReadPoly (stencil k l)
  poly {m : Hy Fld} : ReadCost 0 m → PolyBound 1241 sub (stencil k l m) 1
  weak {m : Hy Fld} : ReadCost 0 m →
    ∀ {p : Hy (V 4)}, Cost 0 p → ∀ i : Fin 4, i ≠ 0 →
    Cost 1 ((stencil k l m p).a 1 i) ∧ Cost 1 ((stencil k l m p).a i 1)
  principal {m : Hy Fld} : ReadCost 0 m →
    Cost 1 ((stencil k l m 0).a 0 1 + (stencil k l m 0).a 1 0 - pmark k l)
  mixed {m : Hy Fld} : ReadCost 0 m →
    Cost 1 ((stencil k l m 0).m 1 - rmark k l)

structure StencilComp [Session] (W : Work) (k : Var ℤ) (l : Hy Lane) : Prop where
  pmark : Comp (plan .low) W (pmark k l)
  rmark : Comp (plan .low) W (rmark k l)
  stencil {m : Var Fld} : ReadExec .low W (start k) m →
    ∀ {p : Var (V 4)}, Comp (plan .low) W p → Comp (plan .low) W (stencil k l m p)

class StencilOK : Prop where
  laws [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l → StencilLaws k l
  comp [Session] {W : Work} {k : Var ℤ} {b : Hy Bool} {s : Hy ℕ} :
    WriteHere W k b s → ∀ {l : Hy Lane}, Ev (l ∈ active) → StencilComp W k l

/-- Compatibility of the reader with the actual field on the needed region;
here spelled out. -/
def ReadsJob (k : Hy ℤ) (l : Hy Lane) (m n : Hy Fld) : Prop :=
  ∀ X : Hy (V 4), Lim (X 0 - gateTime k l) → Ev (rad (sp X) ≤ 0.131) →
    Ev (n =ᶠ[𝓝 X] h k • m)

/-- Agrees with the physical wave (`lc.resid`, i.e. `lWave`). -/
class StencilAccurate [Clock] [Drum] : Prop where
  agrees [Scale] {k : Hy ℤ} {l : Hy Lane} : Job k l →
    ∀ {m n : Hy Fld}, ReadCost 0 m → ValidN n → ReadsJob k l m n →
    ∀ {F : Hy Fld} {χ : Hy (ℝ → ℝ)} {g : Hy CFld} {X : Hy (V 4)},
    Patch (X - gateMark k l) →
    Ev (F =ᶠ[𝓝 X] fun y => real2 (χ (y 0) • g (tvy k l (y - gateMark k l)))) →
    Jet 2 0 (-1000) χ (X 0) →
    Jet 2 0 (-1000) g (tvy k l (X - gateMark k l)) →
    Cost (1.98 * A)
      (let p := tvy k l (X - gateMark k l)
       (lc n X).resid (j2 F X) - real2 ((stencil k l m p).run χ (X 0) (j2 g p)))

/-! ## Calibration -/

variable [Scope] [Ink] [Spec.Shapes] [Spec.Pilot]
open scoped ComplexConjugate

/-- Leading factor in the boundary source of the soft parametrix. -/
def hingeD : Hy (ℤ → Lane → ℂ) :=
  fun k l => Complex.I * (jobCanvas k l).a * pmark k l

/-- Factor after converting the kicked amplitude to the launch column. -/
def hingeZ : Hy (ℤ → Lane → ℂ) :=
  fun k l => (hingeD k l)⁻¹ * rmark k l / gateMixed k l 0

/-- Ideal tags at sending, including the ink factor and (for dark lanes)
the dark constant. -/
def swatches : Hy (ℤ → Lane → Fin 4 → Ten ℂ) :=
  fun k l i c =>
    let v := Spec.tagVec (cal.write k) ⟨jobGate k l, i⟩ c
    let r := if l.2 = none then 1 else Complex.I * Spec.ratio
    if i = 0 then ink k l * v else if i = 1 then r * v else conj v

/-- Leading normalization at the mark; the receiving axes
are common to a stack. -/
class InkCalibrated : Prop where
  columns [Scale] {k : Hy ℤ} : AliveStack k →
    ∃ U V : Hy (Matrix TT TT ℝ), Lim ‖U‖ ∧ Lim ‖V‖ ∧ Ev (V * U = 1) ∧
      ∀ l : Hy Lane, Job k l →
      Ev (let s := cal.labelStack k
          let y := Quad.kick (ticket s) (jobGate k l) (swatches k l)
          Bridge.proj s (origin k) (gateTime k l) *ᵥ real2 (hingeZ k l • y)
            = (fun i => U i l.a))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Write
