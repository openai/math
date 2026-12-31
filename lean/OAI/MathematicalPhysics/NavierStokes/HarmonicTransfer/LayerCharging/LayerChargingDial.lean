module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PacketFieldsAndMoments
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Rate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldIntegral
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MemoryEstimates
import OAI.Analysis.AsymptoticField.Tropical.NormRules


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.LayerCharging
open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] [Params] [FarApart]

theorem t_end : 3 / 4 ≤ 1 - Slot.t0 / 2 := by
  rw [le_sub_comm, show (1 : 𝓡) - 3 / 4 = 1 / 4 by norm_num]
  exact (col_lt (by positivity) (by trop [])).le

/-- Time band of the charging + quiet solve. -/
def hours : Band where
  lo := 0.4
  hi := 1 - Slot.t0 / 2
  lo_le := le_trans (by norm_num) t_end
  margin := scalePowerNorm (-10)
  radius := scalePowerNorm (-10)
  radius_pos := Real.exp_pos _
  radius_le := le_rfl
  margin_lt := by trop []
  norm_lo := by
    rw [show (0.4 : 𝓡) = 2 / 5 by norm_num]
    trop []
  norm_hi := by trop []

theorem hours_core : (3 : 𝓡) / 4 ≤ hours.hi := t_end

abbrev SkinPt := 𝓡 × 𝓡
abbrev PlainPt := (SkinPt × 𝓡) × 𝓡
abbrev EchoPt := PlainPt × 𝓡

abbrev axisTile : Tile 𝓡 := Tile.full (scalePowerNorm (-10)) (Real.exp_pos _)
/-- Time and reference material coordinate. -/
abbrev skin : Tile SkinPt := hours.tile.prod axisTile
/-- Also cell and transverse coordinates. -/
abbrev plain : Tile PlainPt := (skin.prod yBand.tile).prod qBand.tile
/-- Also independent angle. -/
abbrev drum : Tile EchoPt := plain.prod axisTile

abbrev Skin := TrigonometricField skin
abbrev Plain := TrigonometricField plain
abbrev Echo := Packet drum

section

/-!
## Symbol rates in charging

`slow` denotes the stronger class (through the quiet interval also).
`stride` denotes arclength derivative along the reference loop (at fixed
other labels, e.g. independent angle). See Paper II A4, A6.

* `Silk` is the complex class.
* `Clean` is the real class.
* `Clear` includes also a rate in the nearby transverse label (`q`).
-/

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] [Frame X] {a : Tile X}

/-- Horizontal variables (time and material coordinate of reference motion). -/
abbrev point (x : X) := (Frame.t x, Frame.z x)

def tempo (slow : Bool) (t : 𝓡) : ℝ := if slow then 1 else ‖1 - t‖⁻¹

section
variable [MovingLoop]

/-- Symbol rates in the horizontal variables, with arclength-factor allowed
in the spatial rate. No explicit cost: these are conditions on derivatives
at all orders; jet estimates will follow from local amplitude bounds. -/
structure Silk (slow : Bool) (f : TrigonometricField a) : Prop where
  period : Function.Periodic f Frame.ez
  time : TrigonometricField.Rate Frame.et (fun x => tempo slow (Frame.t x)) f
  space : TrigonometricField.Rate Frame.ez (fun x => ‖MovingLoop.g (point x)‖) f

structure Clean (slow : Bool) (f : TrigonometricField a) : Prop extends Silk slow f where
  real : star f = f

structure Clear (slow : Bool) (r : ℝ) (f : Plain) : Prop extends Clean slow f where
  q : TrigonometricField.Rate (0, 1) (fun _ => r) f

/-- Inverse arclength element. -/
def invG : TrigonometricField a := TrigonometricField.build a
    (fun x => cOfReal (MovingLoop.g (point x))⁻¹)

/-- Arclength derivative (at fixed labels). -/
def stride : TrigonometricField a →L[𝓒] TrigonometricField a :=
  (invG : TrigonometricField a) • TrigonometricField.dz

omit [Params] [FarApart] in
theorem stride_apply (f : TrigonometricField a) : stride f = invG * TrigonometricField.dz f := rfl

end

/-!
## Horizontal tiles during charging

We work on any tile with full horizontal slices (`Screen`). The rate calculus
then also works when there are passive parameters.

Here are the basic geometric fields and the time primitive normalized at the join;
we also introduce horizontal boxes for mixed jet promotion.
-/

variable (a) in
/-- Tiles admitting horizontal operations; in particular full horizontal slices. -/
class Screen : Prop where
  point_mem {x} : x ∈ a.dom → point x ∈ skin.dom
  point_cap {v} : v ∈ a.cap → point v ∈ skin.cap
  setT_mem {x t} : x ∈ a.dom → t ∈ hours.dom → Frame.setT x t ∈ a.dom
  setZ_mem {x} : x ∈ a.dom → ∀ z, Frame.setZ x z ∈ a.dom
  setT_cap {v} : v ∈ a.cap → ∀ t : 𝓡, ‖t‖ ≤ 1 → Frame.setT v (t * Frame.t v) ∈ a.cap

instance : Screen skin where
  point_mem hx := hx
  point_cap hv := hv
  setT_mem _ ht := by rw [Frame.setT_base]; exact ⟨ht, trivial⟩
  setZ_mem hx _ := by rw [Frame.setZ_base]; exact ⟨hx.1, trivial⟩
  setT_cap hv _ ht := by rw [Frame.setT_base]; exact ⟨um_mul_left ht hv.1, hv.2⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀]
  [NormedAddCommGroup Y] [NormedSpace 𝓡 Y] {b : Tile Y}

instance [Screen a] : Screen (a.prod b) where
  point_mem hx := Screen.point_mem (a := a) hx.1
  point_cap hv := Screen.point_cap (a := a) hv.1
  setT_mem hx ht := by rw [Frame.setT_prod]; exact ⟨Screen.setT_mem hx.1 ht, hx.2⟩
  setZ_mem hx z := by rw [Frame.setZ_prod]; exact ⟨Screen.setZ_mem hx.1 z, hx.2⟩
  setT_cap hv t ht := by rw [Frame.setT_prod]; exact ⟨Screen.setT_cap hv.1 t ht, hv.2⟩

variable [Screen a]

theorem point_maps : a.Maps skin point :=
  .linear (Frame.t.prod Frame.z) (fun _ => Screen.point_mem) (fun _ => Screen.point_cap)

def fromSkin : Skin →L[𝓒] TrigonometricField a := sealImpl (TrigonometricField.pull point_maps)

theorem fromSkin_apply (f : Skin) {x} (hx : x ∈ a.dom) : fromSkin (a := a) f x = f (point x) := by
  rw [fromSkin, sealImpl_eq]
  exact TrigonometricField.pull_apply _ _ hx

variable (a) in
def clockAxis : Axis a where
  coord := Frame.t
  dir := Frame.et
  span := hours.dom
  coord_dir := Frame.t_et
  ordConnected := hours.ordConnected
  bounded := ⟨1, fun _ => hours.norm_le⟩
  coord_mem _ hx := (Screen.point_mem hx).1
  dom _ hx _ ht := Screen.setT_mem hx ht
  cap _ hv t ht := Screen.setT_cap hv t ht

/-- Time primitive from the join. -/
def since : TrigonometricField a →L[𝓒] TrigonometricField a :=
    sealImpl ((clockAxis a).prim ChargingGeometry.join)

theorem since_def : since = (clockAxis a).prim ChargingGeometry.join := by rw [since, sealImpl_eq]

abbrev castSkin : Skin →L[𝓒] Plain := fromSkin
abbrev dqP : Plain →L[𝓒] Plain := TrigonometricField.pd (0, 1)

variable [MovingLoop]

def metric : TrigonometricField a := TrigonometricField.build a (fun x => MovingLoop.g (point x))
def radius : TrigonometricField a := TrigonometricField.build a (fun x => MovingLoop.r (point x))
def invR : TrigonometricField a := TrigonometricField.build a
    (fun x => cOfReal (MovingLoop.r (point x))⁻¹)
def strain : TrigonometricField a := TrigonometricField.build a (fun x => MovingLoop.m (point x))

/-- Closed cap for the horizontal jet hypothesis. -/
def horizCap (slow : Bool) (p : SkinPt) : Set SkinPt :=
  {t | ‖t‖ ≤ (tempo slow p.1)⁻¹} ×ˢ {z | ‖z‖ ≤ ‖MovingLoop.g p‖⁻¹}

/-- Corresponding strict neighborhood (for inferring a jet cost just
from a value bound). -/
def horizNear (slow : Bool) (p p' : SkinPt) : Prop :=
  ‖p'.1 - p.1‖ < (tempo slow p.1)⁻¹ ∧ ‖p'.2 - p.2‖ < ‖MovingLoop.g p‖⁻¹

def plainCap (slow : Bool) (r : ℝ) (x : PlainPt) : Set PlainPt :=
  (horizCap slow (point x) ×ˢ yBand.tile.cap) ×ˢ {q | ‖q‖ ≤ r⁻¹}

def plainNear (slow : Bool) (r : ℝ) (x x' : PlainPt) : Prop :=
  (horizNear slow (point x) (point x') ∧ ‖x'.1.2 - x.1.2‖ < yBand.radius) ∧
    ‖x'.2 - x.2‖ < r⁻¹

end


/-- The breadth of the angular programming window. -/
abbrev stretch := ‖emissionTimescale * Slot.rStar‖

abbrev shiftDom := qBand.dom ×ˢ (univ : Set 𝓡)

/-- Legal frequency and profile restrictions, and angle change of coordinates. -/
structure Dial where
  period : 𝓡
  period_pos : 0 < period
  norm_period : ‖period‖ = 1

  ang : Set 𝓡
  ang_closed : IsClosed ang

  qRate : ℝ
  one_le_qRate : 1 ≤ qRate
  qRate_le : qRate ≤ ‖Bc‖
  rate : 𝓡 → 𝓡 → ℝ
  one_le_rate (q α) : 1 ≤ rate q α
  rate_le (q α) : rate q α ≤ ‖Om / Slot.rStar‖
  rate_eq {q q' α β} : ‖q' - q‖ ≤ qRate⁻¹ → ‖β - α‖ ≤ (rate q α)⁻¹ → rate q' β = rate q α

  license : 𝓡 → 𝓡 → AddSubgroup Label
  license_closed (i) : IsClosed {p : 𝓡 × 𝓡 | i ∈ license p.1 p.2}
  axis {i q α} : i ∈ license q α → Label.m i = 0
  high {i q α} : i ∈ license q α → i ≠ 0 → ¬ Label.low i
  in_ang {i q α} : i ∈ license q α → i ≠ 0 → q ∈ ang

  weight : 𝓡 → LWeight
  weight_le {α β i q} : i ∈ license q α → ‖β - α‖ < (rate q α)⁻¹ →
    (weight β).w i ≤ (weight α).w i

  shift : 𝓡 × 𝓡 → 𝓡
  period_shift : Function.Periodic shift (0, period)
  reg_shift : RegularOn shift shiftDom
  jet_shift {q α} : q ∈ qBand.dom →
    JetBound ({dq | ‖dq‖ ≤ 1} ×ˢ {v | ‖v‖ ≤ max stretch (rate q α)⁻¹}) shift (q, α) stretch
  positive {q α} : q ∈ qBand.dom → 1 / 10 ≤ 1 + dirDerivWithin univ (0, 1) shift (q, α)

namespace Dial
variable (d : Dial)

def chi (q α : 𝓡) : 𝓡 := α + d.shift (q, α)
def alpha (q : 𝓡) : 𝓡 → 𝓡 := Function.invFun (d.chi q)
def jac (q α : 𝓡) : 𝓡 := 1 + dirDerivWithin univ (0, 1) d.shift (q, α)

/-- Identity angular coordinate and rates all one; only label zero.
Can be used e.g. on reserve strips. -/
structure Bare : Prop where
  identity : d.shift = 0
  rate_one : d.rate = fun _ _ => 1
  qRate_one : d.qRate = 1
  only {i q α} : i ∈ d.license q α → i = 0

end Dial

def qDir : EchoPt := ((0, 1), 0)
def alphaDir : EchoPt := (0, 1)
def freq (i : Label) : 𝓡 := Label.ω i / Slot.rStar

def unspin (i : Label) : TrigonometricField drum :=
    TrigonometricField.build drum (fun x => wave (-(freq i * x.2)))

section
variable [MovingLoop]

/-- Coefficient legality. Note the period condition is imposed *before*
demodulation; there is no need to make the carrier itself periodic.
No bound on amplitude here; local estimates are recovered by interpolation.
-/
structure Tone (slow : Bool) (d : Dial) (i : Label) (f : TrigonometricField drum) : Prop
    extends Silk slow f where
  q : TrigonometricField.Rate qDir (fun _ => d.qRate) f
  cyclic : Function.Periodic f (0, d.period)
  alpha : TrigonometricField.Rate alphaDir (fun x => d.rate x.1.2 x.2) (unspin i * f)
  license {x} : x ∈ drum.dom → f x ≠ 0 → i ∈ d.license x.1.2 x.2

/-- We permit auxiliary fields to depend on angle outside `ang`
(e.g. the angular Jacobian multiplying a localized oscillation). -/
structure ClearAux (slow : Bool) (d : Dial) (f : Echo) : Prop where
  tone : ∀ i, Tone slow d i (f i)
  real : star f = f

/-- Legal, real, angle-independent off the designated region. -/
structure ClearEcho (slow : Bool) (d : Dial) (f : Echo) : Prop extends ClearAux slow d f where
  flat {x} : x ∈ plain.dom → x.2 ∉ d.ang → ∀ i α β, f i (x, α) = f i (x, β)

namespace Dial
variable (d : Dial)

/-- Pointwise amplitude with weights. -/
structure At (f : Echo) (x : PlainPt) (A : ℝ) : Prop where
  mem : x ∈ plain.dom
  bound : ∀ i α, ‖f i (x, α)‖ ≤ A * (d.weight α).w i

/-- Envelope cap. -/
def cap (slow : Bool) (p : EchoPt) : Set EchoPt :=
  plainCap slow d.qRate p.1 ×ˢ {v | ‖v‖ ≤ (d.rate p.1.2 p.2)⁻¹}

end Dial
end

class Choir where
  dial : Block → Strip → Dial
export Choir (dial)

/-!
## Operations at independent angle (Paper II A6)

We use angular mean `avg` and primitive `hum`. For now these are defined on arbitrary
packets: bounded linear maps using convolution. They will have their intended
action when the input has the appropriate symbolic properties.

* `rot`: derivative in physical angle χ.
* `turn`: derivative in q at fixed χ.
* `strideE`: arclength derivative (still at fixed angle).
* `call`: injection of angle-independent values at zero label.
* `osc`: projection away from the angular mean.
-/

def strideE [MovingLoop] : Echo →L[𝓒] Echo := sealImpl (Pack.map stride)

def call : Plain →L[𝓒] Echo := sealImpl ((Pack.singleL 𝓒 0).comp TrigonometricField.fst)

namespace Dial
variable (d : Dial)

/-- The displacement of angle coordinate from identity. -/
def offset : TrigonometricField drum :=
  TrigonometricField.build drum (fun x => d.shift (x.1.2, x.2))

def fac : TrigonometricField drum :=
  TrigonometricField.build drum (fun x => d.jac x.1.2 x.2)

def invFac : TrigonometricField drum :=
  TrigonometricField.build drum (fun x => cOfReal (d.jac x.1.2 x.2)⁻¹)

def rot : Echo →L[𝓒] Echo :=
  sealImpl (Pack.map (d.invFac • TrigonometricField.pd alphaDir))

def turn : Echo →L[𝓒] Echo :=
  sealImpl (Packet.pd qDir - (Pack.embed (TrigonometricField.pd qDir d.offset) : Echo) • d.rot)

/-- Averaging density or primitive kernel. -/
def kernel (b : Bool) (s : 𝓡) : 𝓡 := (if b then s else 1) / d.period

omit [FarApart] in
theorem kernel_ni (b : Bool) {S} : NearlyInternalOn (d.kernel b) S := by
  unfold kernel
  cases b
  · exact .const (1 / d.period)
  · simp only [ite_true, div_eq_mul_inv]
    exact .mul .id (.const _)

omit [FarApart] in
theorem norm_kernel (b : Bool) {s} (hs : s ∈ uIcc 0 d.period) : ‖d.kernel b s‖ ≤ 1 := by
  rw [uIcc_of_le d.period_pos.le] at hs
  rw [kernel, norm_div, d.norm_period, div_one]
  split
  · exact (norm_mono hs.1 hs.2).trans_eq d.norm_period
  · exact norm_one.le

private def convolution (b : Bool) : TrigonometricField.Convolution drum where
  hi := d.period
  shift s := (0, s)
  weight t := d.kernel b t
  mem := by intro _ _ _ hx; exact ⟨by simpa using hx.1, trivial⟩
  ni_shift := (NearlyInternalOn.const _).prod .id
  ni_weight := (d.kernel_ni b).ofReal
  le_on _ hs := by simpa only [norm_algebraMap'] using d.norm_kernel b hs

/-- Convolution with sawtooth (or constant for averaging). -/
@[no_expose] def listener (primitive : Bool) :
    TrigonometricField drum →L[𝓒] TrigonometricField drum :=
  sealImpl (d.convolution primitive).run

private theorem listener_run (b) : d.listener b = (d.convolution b).run :=
  sealImpl_eq _

theorem listener_apply (b u) {x} (hx : x ∈ plain.dom) (α) :
    d.listener b u (x, α) =
      intervalIntegral 0 d.period (fun s => d.kernel b s • u (x, α + s)) := by
  rw [listener_run]
  refine ((d.convolution b).run_apply u (x := (x, α)) ⟨hx, trivial⟩).trans ?_
  simp [convolution, Algebra.smul_def]

theorem pd_listener (b v u) : TrigonometricField.pd v
    (d.listener b u) = d.listener b (TrigonometricField.pd v u) := by
  rw [listener_run]
  exact (d.convolution b).pd_run _ _

theorem listener_star (b u) : d.listener b (star u) = star (d.listener b u) := by
  rw [listener_run]
  exact (d.convolution b).run_star u (fun _ _ => star_ofReal _)

/-- The listener with angle Jacobian included. -/
def tuned (primitive : Bool) : TrigonometricField drum →L[𝓒] TrigonometricField drum :=
  sealImpl ((d.listener primitive).comp (d.fac • ContinuousLinearMap.id 𝓒 _))

def avg : Echo →L[𝓒] Plain :=
  sealImpl ((TrigonometricField.slice 0).comp ((d.tuned false).comp (Pack.proj 𝓒 0)))

def osc : Echo →L[𝓒] Echo :=
  sealImpl (ContinuousLinearMap.id 𝓒 _ - call.comp d.avg)

/-- Oscillatory projection, then mean-free angular primitive. -/
def hum : Echo →L[𝓒] Echo :=
  sealImpl (d.osc.comp ((Pack.map (d.tuned true)).comp d.osc))

end Dial

/-!
## Actual (sampled) packets through quiet

We use smaller caps in order to substitute the angle. See Paper II A4-A6.
-/

abbrev earBand : Band := { hours with
  radius := scalePowerNorm (-100)
  radius_pos := Real.exp_pos _
  radius_le := Real.exp_le_exp.mpr (by norm_num [Ex.N]) }

abbrev earBandY : Band := { yBand with
  radius := scalePowerNorm (-100)
  radius_pos := Real.exp_pos _
  radius_le := Real.exp_le_exp.mpr (by norm_num [Ex.N]) }

abbrev earBandQ := qBandMk earBandY.radius earBandY.radius_pos earBandY.radius_le
abbrev ear : Tile SkinPt := earBand.tile.prod (Tile.full (scalePowerNorm (-100)) (Real.exp_pos _))
abbrev earY := earBandY.tile
abbrev earQ := earBandQ.tile
abbrev mike : Tile PlainPt := (ear.prod earY).prod earQ

abbrev Ear := TrigonometricField ear
abbrev Sound := Packet mike

lemma to_ear {x} (hx : x ∈ skin.dom) : x ∈ ear.dom := hx
lemma to_skin {x} (hx : x ∈ ear.dom) : x ∈ skin.dom := hx
lemma to_mike {x} (hx : x ∈ plain.dom) : x ∈ mike.dom := hx
lemma to_plain {x} (hx : x ∈ mike.dom) : x ∈ plain.dom := hx

lemma ear_cap : ear.cap ⊆ skin.cap :=
  fun _ h => ⟨le_trans h.1 earBand.radius_le, le_trans h.2 earBand.radius_le⟩

lemma mike_cap : mike.cap ⊆ plain.cap :=
  fun _ h => ⟨⟨ear_cap h.1.1, le_trans h.1.2 earBandY.radius_le⟩, le_trans h.2 earBandQ.radius_le⟩

instance : Screen ear :=
  { (inferInstance : Screen skin) with
    point_cap hv := ear_cap hv
    setT_cap hv _ ht := by rw [Frame.setT_base]; exact ⟨um_mul_left ht hv.1, hv.2⟩ }

abbrev earCast : Skin →L[𝓒] Ear := fromSkin

def audible : Plain →L[𝓒] Sound :=
  sealImpl ((Pack.singleL 𝓒 0).comp (TrigonometricField.restrict (fun _ h => h) mike_cap))

abbrev dqS : Sound →L[𝓒] Sound := Packet.pd (0, 1)

def strideS [MovingLoop] : Sound →L[𝓒] Sound :=
  sealImpl (audible invG • Packet.dz)

theorem strideS_eq [MovingLoop] (f) : strideS f = audible invG * Packet.dz f := by
  rw [strideS, sealImpl_eq]
  rfl

def Dial.phase (d : Dial) (h : Plain) (x : PlainPt) :=
  d.period * Frame.z x + cre (h x)

namespace Dial

variable (d : Dial)

def angle (h : Plain) (x : PlainPt) :=
  d.alpha x.2 (d.phase h x)

open Classical in
/-- Evaluate at a phase. The argument `h` is the displacement term
of phase; we use this operator under cost hypotheses ensuring the
`Maps` condition. -/
def sample (h : Plain) : Echo →L[𝓒] Sound :=
  sealImpl (if hm : mike.Maps drum (fun x => (x, d.angle h x)) then Pack.map
    (TrigonometricField.pull hm) else 0)

end Dial
end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
