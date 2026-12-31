module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.Press
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BDictMintLicense
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.SynthesisLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program.SynthesisBeacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Solo.Wage

/-!
# Synthesis for ordinary pens

ADS bchirp: payment by slope waveforms; offset differences and
physical calibration; optical calibration.

This API works on **one Riemannian screen field at a time** in ruling
coordinates, through the aperture of the pen. Simultaneously it deals with
*cases* (different screens, etc.), preserving a predicate on signals
through the working area. One can program any stipulated batch/lane
group (one physical offset pair or one optical line at one node).

* Signals are specified per ruling, not assumed to agree on decks.
  The calibration estimates apply whenever in fact hired (realized
  by ink at chart centers).
* Calibration is for pure consumption of a word of waves, with the
  positive phase. On the input side of this calibration the tuning
  is exact: carrier and Legendre phases and samples are the actual
  ones. On the output side we get price estimates; for instance the
  canceling pair used to buy physical moments agrees to high accuracy
  on scalar receipts.

Contract: `ProgramTheory`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Pen Solo Mint ZoomCalc
open Pen.Print
open scoped Matrix

namespace Program

variable [Zoom] {ι : Type} {s : Staff}

/-! ## Allowed predicate -/

/-- Canvas fade in the weaving recipe. -/
def fade (x : K) : K :=
  SlotAperture.ramp (K.real 0.27) (K.real 0.31) x

/-- Allowed operations, including frame support at line `(1,d)`. -/
structure Weaver (k : Key) (u : Sleeve s ι) (P : View ι → Prop) (d : K) : Prop where
  wide {f} : P f → u.Wide (k.w 2) f
  congr {f g} : P f → (∀ ⦃r t⦄, u.V r t → f r t = g r t) → P g
  zero : P 0
  add {f g} : P f → P g → P (f + g)
  smul {f} (z : KC) : P f → P (z • f)
  dot {f} : P f → P (dot f)
  stretch : Acts P (fun r t => u.stretch r t)
  g' : Acts P (fun r t => u.g' r t)
  inv_sqrt : Acts P (fun r t => ↑((K.sqrt (u.g' r t))⁻¹))
  canvas : Acts P (fun r t => fade (u.canvas r t))
  G (i j) : Acts P (fun r t => u.G r t i j)
  pol (i j) : Acts P (fun r t => u.pol r t i j)
  quad : Acts P (fun r t => ↑((Gen.stretch (u.G r t) ![1,d])⁻¹))

/-! ## Both calibrations -/

abbrev Dye := Bool → K × K4 → KC

section
variable (u : Sleeve s ι)

/-- Single-lane wage at the pose. -/
def single (r : Ray ι) (t : K) (i : s.Lane) (ink : Dye) (v : K) : KC :=
  wage (u.snap r.i) (u.e r.i) i (plot i r.z (r.l,t) v) false (ink (u.e r.i))

/-- Its scalar wash receipt. -/
def scalar (r : Ray ι) (t : K) (i : s.Lane) (ink : Dye) : KC :=
  wash (single u r t i ink)

/-- Its moment wash receipt. -/
def moment (r : Ray ι) (t : K) (i : s.Lane) (ink : Dye) : Mat KC :=
  wash fun v => single u r t i ink v •
    ((u.snap r.i).mix (u.e r.i) i (plot i r.z (r.l,t) v)).map (algebraMap K KC)

/-- Program signal conditions. -/
structure Stitch (k : Key) (P : View ι → Prop) (g : View ι) : Prop where
  mem : P g
  paid : u.Paid (-k.w 1700) g
  guard : u.Guarded g

/-- Matrix `Q` we pay modulo. -/
def Q (r : Ray ι) : Mat KC :=
  ((u.wing r.i).q r.l).map (algebraMap K KC)

/-- Physical calibration factor at a lane. -/
def kappa (r : Ray ι) (t : K) (i : s.Lane) (w : Pols) : KC :=
  let col := (u.snap r.i).mill.paint i
  let φ := algebraMap K KC
  KC.I / 2 * φ ((u.area r t)⁻¹) ^ 22 *
    Gen.row ((u.γ r t).map φ) ((u.G r t).map φ) ((u.pol r t).map φ)
      (fun j => φ ∘ col.t j) (φ ∘ col.wt) Finset.univ w

/-- Optical coefficient, at the given snapshot and line (direction
`(1,d)`). It uses the central weights, not shimmed by the node displacement. -/
def wy [Press] (p : Snap s K) (e : Bool) (z : K) (a : DSL.Coord K) (d : K) : Pols → K :=
  let t := (Press.family true).velocities (yaw p.mill.ζ d)
  let wt := algebraMap ℝ K ∘ (Press.family true).wt
  let Γ := (p.wing e).screen p.nom 0 z a
  Synth.opticPay Press.left Γ Γ⁻¹ ((p.wing e).pol z a)
    t wt (∑ j ∈ Press.left, wt j • t j)

end

variable [Request] [Design] [Forecast]

/-- Sleeve settings. -/
structure Setup [Press] (k : Key) {m : Menu} (u : Sleeve (staff m) ι)
    (knobs : ℕ → K) : Prop where
  license : u.Licensed k
  mill (i) : (u.snap i).mill = build m knobs
  setting (w) : Setting (k.w w) (knobs w)

/-! ## Physical calibration -/

/-- True for the requested lane, false for the comparison. -/
def phys (m : Menu) (b : Fin (size m)) (d : Fin 4) (w : Pols) (x : Bool) :
    (staff m).Lane :=
  lane m b (.phys (if x then d else 0) w)

variable (k : Key) {m : Menu} (u : Sleeve (staff m) ι)

/-- Calibration estimate for physical lanes, at one pose. -/
structure Receipt (b : Fin (size m)) (d : Fin 4)
    (r : Ray ι) (t : K) (ink : Pols → Bool → Dye) (target : KC) : Prop where
  scalar (w : Pols) : Price (k.w 10000)
    (scalar u r t (phys m b d w true) (ink w true) -
      scalar u r t (phys m b d w false) (ink w false))
  moment : ∃ z : KC, Price (k.w 50)
    ((∑ w, kappa u r t (phys m b d w true) w •
        (moment u r t (phys m b d w true) (ink w true) -
          moment u r t (phys m b d w false) (ink w false))) -
      target • (offset 1 d : Mat KC) - z • Q u r)

structure Physical (P : View ι → Prop) (b : Fin (size m)) (d : Fin 4)
    (f : View ι) (g : Pols → Bool → View ι) : Prop where
  stitch (w x) : Stitch u k P (g w x)
  receipt {r t} : u.V r t → 0.4 ≤ u.canvas r t → ∀ (ink : Pols → Bool → Dye),
    (∀ w x, u.Hired r.i (g w x) (ink w x)) →
    Receipt k u b d r t ink (f r t)

/-! ## Optical calibration -/

/-- We may pay at any fixed node (e.g., the first). -/
structure Optical [Press] (P : View ι → Prop) (b : Fin (size m))
    (line : Fin (lines m)) (node : Fin (samples m))
    (f : View ι) (g : Pols → View ι) : Prop where
  stitch (w) : Stitch u k P (g w)
  receipt {r t} : u.V r t → 0.4 ≤ u.canvas r t → ∀ (ink : Pols → Dye),
    (∀ w, u.Hired r.i (g w) (ink w)) →
    Price (k.w 80) ((∑ w, (wy (u.snap r.i) (u.e r.i) r.z (r.l,t) line.val w : KC) *
      scalar u r t (lane m b (.optic line node w)) (ink w)) - f r t)

end Program

/-! ## Contract -/

open Program

class ProgramTheory [Request] [Design] [Forecast] [Press] : Prop where
  beacon_pos [Zoom] : 0 < beacon
  beacon_exact [Zoom] : ExactPrice 0 beacon

  pulse_sq [Zoom] {s : Staff} {k : Key} {r : Stave.Gear} {p : Snap s K}
      (h : p.mill.Badged k r) (e i z a) :
    Price (k.w 99990)
      (wash (fun v => (p.badge e i (plot i z a v)).glow ^ 2) - beacon)

  physical [Zoom] {ι : Type} {k : Key} {m : Menu} {u : Sleeve (staff m) ι}
      {knobs} (h : Setup k u knobs) {P} (hp : u.Terrain (k.w 2) P)
      (b : Fin (size m)) (d : Fin 4) {f} (mem : P f) (paid : u.Paid 0 f) :
    ∃ g, Physical k u P b d f g

  optical [Zoom] {ι : Type} {k : Key} {m : Menu} {u : Sleeve (staff m) ι}
      {knobs} (h : Setup k u knobs)
      (b : Fin (size m)) (line : Fin (lines m)) (node : Fin (samples m))
      {P} (hp : Weaver k u P line.val)
      {f} (mem : P f) (paid : u.Paid 0 f) :
    ∃ g, Optical k u P b line node f g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
