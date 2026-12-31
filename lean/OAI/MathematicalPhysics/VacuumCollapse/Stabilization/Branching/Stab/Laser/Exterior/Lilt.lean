module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior

/-!
# Slow profiles in the exterior WKB expansion

A `Lilt` packages the slow part, including

* moving slots, the tape and corresponding cusp;
* a smooth understudy (`under`) of the slow field, extending past the tip;
* the chart change local to the chip, used to track the ray motion.

Fields are Eulerian. For estimates we often follow the chart motion.

This is before restoring the equation, decoding the fast tape, clipping at a
microscopic radius or extending across the wedge boundary.

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Topology SmoothBranching.Ultra
open scoped ContDiff
open scoped SmoothBranching.FastInstances

open SmoothBranching.Wedge SmoothBranching.Stab.Laser.Next Branching.EAlg SmoothBranching.EAlg

abbrev RunList := ℤ → Page
abbrev SlotsFn (θ : Turf) := ℝ → Cusp.Slots θ
abbrev Endo := V 4 → V 4

/-- The slow profile (also its Eulerian variation). -/
def Lilt (θ : Turf) :=
  SlotsFn θ × RunList × (Endo × Endo) × TenField × TenField × TenField

variable {θ : Turf}

instance : AddCommGroup (Lilt θ) := by unfold Lilt; infer_instance
instance : Module ℝ (Lilt θ) :=
  (inferInstance : Module ℝ
    (SlotsFn θ × RunList × (Endo × Endo) × TenField × TenField × TenField))

namespace Lilt

def mk (s : SlotsFn θ) (p : RunList) (ξ ζ : Endo) (u g c : TenField) : Lilt θ :=
  (s, p, (ξ, ζ), u, g, c)

variable (l dl : Lilt θ)

abbrev slots : SlotsFn θ := l.1

abbrev frame : ℝ → Frame.Slot θ.a := fun t => (l.slots t).frame
/-- The tape, specified by the primitive pages. -/
abbrev pages : RunList := l.2.1
abbrev ξ : Endo := l.2.2.1.1
abbrev ζ : Endo := l.2.2.1.2
abbrev under : TenField := l.2.2.2.1
abbrev g : TenField := l.2.2.2.2.1
abbrev cusp : TenField := l.2.2.2.2.2

def Y : Endo := id + l.ξ
def Z : Endo := id + l.ζ

def YA : Pad → Pad := Prod.map l.Y id
def ξA : Pad → Pad := Prod.map l.ξ 0

def rem := l.g - l.cusp

end Lilt

variable {X R : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Follow the motion of the chart in the variation of a spacetime field. -/
def along (Y ξ : X → X) (f df : X → R) : X → R :=
  fun x => df (Y x) + fderiv ℝ f (Y x) (ξ x)

namespace Lilt

variable (l dl : Lilt θ)

def follow (f df : Sp → R) : Sp → R :=
  along l.Y dl.ξ f df

def followA (f df : Pad → R) : Pad → R :=
  along l.YA dl.ξA f df

def film : Lilt θ :=
  mk l.slots l.pages l.ξ l.ζ (l.under ∘ l.Y) (l.g ∘ l.Y) (l.cusp ∘ l.Y)

def dfilm : Lilt θ :=
  mk dl.slots dl.pages dl.ξ dl.ζ (l.follow dl l.under dl.under)
    (l.follow dl l.g dl.g) (l.follow dl l.cusp dl.cusp)

end Lilt

namespace Board

variable (B : Board θ)

def now (l : Lilt θ) := l.Y '' B.E

def tagNow (l : Lilt θ) : Wedge.View :=
  { B.tag with coord := B.tag.coord ∘ l.Z }

/-- The chart displacement as a function of the frame increment.
Unlike the chart the time component is zero. -/
def move (s : ℝ → Frame.Slot θ.a) (x : Sp) : Sp :=
  B.lamp x • tx 0 (sp (Frame.chart s (B.unX x)))

/-- Band of directions above all the playbacks we use here, in slot coordinates.
This goes through the sector ceiling. -/
def top : Set Sp :=
  {z | sp z ∈ B.M.box B.tag ∧ B.S.ρ (sp z) * (B.M.hi - 4) < z 1}

structure Fitted (l : Lilt θ) : Prop where
  ok (t) : (l.frame t).OK
  slots_cd : ContDiff ℝ ∞ l.slots
  coord : l.ξ = B.move (l.frame - B.frame)
  left : Function.LeftInverse l.Z l.Y
  right : Function.RightInverse l.Z l.Y
  ζ_cd : ContDiff ℝ ∞ l.ζ

structure FitVar (l dl : Lilt θ) : Prop where
  slots_cd : ContDiff ℝ ∞ dl.slots
  coord : dl.ξ = B.move dl.frame
  inv (x) : dl.ζ (l.Y x) = -fderiv ℝ l.Z (l.Y x) (dl.ξ x)

/-- Internal legality/smoothness conclusions, common to a profile and its variation.
`l` sets the chart. -/
structure Lit (l k : Lilt θ) : Prop where
  pages (n) : Function.support (k.pages n) ⊆ Page.box B.venue
  under : ContDiff ℝ ∞ k.under
  g : ∀ x ∈ B.now l, ContDiffAt ℝ ∞ k.g x
  cusp : ∀ x ∈ B.now l, ContDiffAt ℝ ∞ k.cusp x
  high (z) : z ∈ B.top → k.cusp (Frame.chart l.frame z) = 0

structure LiltEcho (l : Lilt θ) (z : ℂ) (d : Duo (Lilt θ)) : Prop where
  slots : Repeats z B.P Set.univ (fun i => (d i).slots)
  pages : Repeats z 1 Set.univ (fun i => (d i).pages)
  ξ : Repeats z (tx B.P 0) Set.univ (fun i => (d i).ξ)
  ζ : Repeats z (tx B.P 0) Set.univ (fun i => (d i).ζ)
  under : Repeats z (tx B.P 0) Set.univ (fun i => (d i).under)
  cusp : Repeats z (tx B.P 0) Set.univ (fun i => (d i).cusp)
  g : Repeats z (tx B.P 0) (B.now l) (fun i => (d i).g)

structure LiltProper (l : Lilt θ) : Prop where
  fit : B.Fitted l
  lit : B.Lit l l
  echo : B.LiltEcho l 1 (fun _ => l)

structure LiltPair (l : Lilt θ) (z : ℂ) (d : Duo (Lilt θ)) : Prop where
  fit (i) : B.FitVar l (d i)
  lit (i) : B.Lit l (d i)
  echo : B.LiltEcho l z d

end Board

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace Board

variable (B : Board θ)

/- All tests below are on families, with amplitudes multiplied by
`fee`/ `fare` at the corresponding time. We allow zero amplitude. -/

def Times (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (f : Hy (P → ℝ → R)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ t : Hy ℝ,
    AllJetAt β (A * fare B.P z t) (Function.uncurry f) (p, t)

/-- All joint jets of individual pages. -/
def Notes (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (f : Hy (P → RunList)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ (j : Hy ℤ) (x : Hy (V 3)),
    AllJetAt β (A * fare B.P z (j * B.P)) (fun u : P × V 3 => f u.1 j u.2) (p, x)

def All (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (f : Hy (P → Sp → R)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ x : Hy Sp,
    AllJetAt β (A * B.fee z x) (Function.uncurry f) (p, x)

def On (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (L : Set Sp) (f : Hy (P → Sp → R)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ L) →
    AllJetAt β (A * B.fee z x) (Function.uncurry f) (p, x)

def feeBand (z : ℂ) (d : ℝ) (x : Sp) := B.fee z x * B.S.ρ (sp x) ^ d

def cam (x : Sp) : Endo := B.X ∘ B.S.zoom x

def Band (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (d : ℝ) (f : Hy (P → Sp → R)) : Prop :=
  ∀ p : Hy P, Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.S.band) →
    AllJetAt β (A * B.feeBand z d x) (fun u : P × Sp => f u.1 (B.cam x u.2)) (p, 0)

structure Sound (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (d : ℝ) (f : Hy (P → Sp → R)) : Prop where
  flat : B.On β A z U B.flat f
  band : B.Band β A z U d f

structure SoftOn (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (d : ℝ) (g h : Hy (P → Sp → R)) : Prop where
  flat : B.On β A z U B.flat g
  band : B.Band β A z U d (g - h)
  lower : Ev (∀ p ∈ U, Set.EqOn (g p ∘ B.X) (h p ∘ B.X) B.S.lower)

/-- Restricted tests (on rays). -/
structure RaySound (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (w d : ℝ) (f : Hy (P → Sp → R)) : Prop where
  flat : B.On β A z U (B.flat ∩ B.rays w) f
  band (p : Hy P) : Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.S.band) →
    Ev (B.X x ∈ B.rays w) →
    AllJetAt β (A * B.feeBand z d x) (fun u : P × Sp => f u.1 (B.cam x u.2)) (p, 0)

def camA (x : Sp) := Prod.map (B.cam x) (id : ℝ → ℝ)

structure SoundA (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (d : ℝ) (f : Hy (P → Pad → R)) : Prop where
  flat (p : Hy P) : Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.flat) → ∀ t : Hy ℝ,
    AllJetAt β (A * B.fee z x) (Function.uncurry f) (p, x, t)
  band (p : Hy P) : Ev (p ∈ U) → ∀ x : Hy Sp, Ev (x ∈ B.S.band) → ∀ t : Hy ℝ,
    AllJetAt β (A * B.feeBand z d x) (fun u : P × Pad => f u.1 (B.camA x u.2)) (p, 0, t)

/-- The low decay exponent used for the field and oscillation. -/
def baseDrop (_ : Board θ) : ℝ := 0.94 * (θ.S : ℝ)

structure LiltGrade (β : Budget) (A : Hy ℝ) (z : Hy ℂ) (U : Set P)
    (d : ℝ) (f : Hy (P → Lilt θ)) : Prop where
  slots : B.Times β A z U (fun p => (f p).slots)
  pages : B.Notes β A z U (fun p => (f p).pages)
  ξ : B.All β A z U (fun p => (f p).ξ)
  ζ : B.All β A z U (fun p => (f p).ζ)
  under : B.All β A z U (fun p => (f p).under)
  g : B.SoftOn β A z U B.baseDrop (fun p => (f p).g) (fun p => (f p).under)
  rem : B.SoftOn β A z U d (fun p => (f p).rem) (fun p => (f p).under)

end Board

/-! ## Waves and tape -/

set_option genInjectivity false
set_option genSizeOf false

structure Wave where
  amp : Carrier
  φ : Scalar

namespace Wave

variable (w dw : Wave)

def rep (g : TenField) : Rep := (g, w.amp, w.φ)

/-- Fast part of the field at carrier frequency `K`. -/
def fast (K : ℝ) : TenField :=
  K⁻¹ • (w.amp ∘ WJ.angle w.φ K⁻¹)

/-- Eulerian variation at fixed frequency. -/
def dfast (K : ℝ) : TenField := fun x =>
  let y := WJ.angle w.φ K⁻¹ x
  K⁻¹ • dw.amp y + dw.φ x • WJ.dTheta w.amp y

end Wave

/-- The extra tape carrying the oscillation, and a correction to the
field matching this tape to higher asymptotic order at the tip. -/
structure Plus where
  pages : RunList
  cusp : TenField
  wing : TenField

structure Scroll (θ : Turf) where
  l : Lilt θ
  w : Wave

def Scroll.rep (r : Scroll θ) := r.w.rep r.l.g

structure Parade (θ : Turf) extends Scroll θ where
  plus : Plus

namespace Parade

variable (r dr : Parade θ)

def pages := r.l.pages + r.plus.pages
def cusp := r.l.cusp + r.plus.cusp
def u (K : ℝ) := r.l.g + r.w.fast K + r.plus.wing
def du (K : ℝ) := dr.l.g + r.w.dfast dr.w K + dr.plus.wing

def rem (K : ℝ) := r.u K - r.cusp
def drem (K : ℝ) := r.du dr K - dr.cusp

end Parade

namespace Board

variable (B : Board θ)

structure Flash (l : Lilt θ) (w : Wave) : Prop where
  amp (x) : x ∈ B.now l → ∀ t : ℝ, ContDiffAt ℝ ∞ w.amp (x, t)
  φ (x) : x ∈ B.now l → ContDiffAt ℝ ∞ w.φ x
  circular (x) : x ∈ B.now l → Far.Circular (fun t => w.amp (x, t))

/-- Support of the amplitude. We also impose this with arbitrarily small
standard `s`. -/
def Shine (s : ℝ) (l : Lilt θ) (w : Wave) : Prop :=
  ∀ x ∈ B.E, x ∉ B.rays s → ∀ t, w.amp (l.Y x, t) = 0

structure WaveEcho (l : Lilt θ) (z : ℂ) (w : Duo Wave) : Prop where
  amp : Repeats z (tx B.P 0, 0) (padded (B.now l)) (fun i => (w i).amp)
  φ : Repeats z (tx B.P 0) (B.now l) (fun i => (w i).φ)

structure Gleam (l : Lilt θ) (c : Plus) : Prop where
  pages (n) : Function.support (c.pages n) ⊆ Page.box (B.venue + 2)
  cusp (x) : x ∈ B.now l → ContDiffAt ℝ ∞ c.cusp x
  high (z) : z ∈ B.top → c.cusp (Frame.chart l.frame z) = 0
  wing (x) : x ∈ B.now l → ContDiffAt ℝ ∞ c.wing x
  wing_flat (x) : x ∈ B.flat → c.wing (l.Y x) = 0
  wing_high (z) : z ∈ B.top → B.X z ∈ B.E → c.wing (l.Y (B.X z)) = 0

structure PlusEcho (l : Lilt θ) (z : ℂ) (c : Duo Plus) : Prop where
  pages : Repeats z 1 Set.univ (fun i => (c i).pages)
  cusp : Repeats z (tx B.P 0) Set.univ (fun i => (c i).cusp)
  wing : Repeats z (tx B.P 0) (B.now l) (fun i => (c i).wing)

structure ScrollProper (r : Scroll θ) : Prop where
  lilt : B.LiltProper r.l
  flash : B.Flash r.l r.w
  wave_echo : B.WaveEcho r.l 1 (fun _ => r.w)

structure ScrollPair (l : Lilt θ) (z : ℂ) (r : Duo (Scroll θ)) : Prop where
  lilt : B.LiltPair l z (fun i => (r i).l)
  flash (i) : B.Flash l (r i).w
  wave_echo : B.WaveEcho l z (fun i => (r i).w)

end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior
