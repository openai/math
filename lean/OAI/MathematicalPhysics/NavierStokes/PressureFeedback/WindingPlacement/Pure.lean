module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LaunchLabels.Address
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Ward
public import OAI.Analysis.AsymptoticField.Thicken
public import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.WindingPlacement
open Analysis.AsymptoticField Asymptotic.Wind LaunchLabels LaunchLabels.Address Cadence
open BufferedCylinder LaunchDepth Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

/-! ## Lanes -/

/-- The direction index in the A room. -/
abbrev Slot := Fin 7

/-- Seven A lanes and one B lane (`none`). -/
abbrev Lane := Option Slot

/-- Angle used for the split, slot-dependent. -/
def beta (i : Slot) : ℝ := 1/4 - Real.arctan (i.val : ℝ) / (2 * Real.pi)

def casting : Cast where
  k := 7
  d := 9
  dir := beta
  k_odd := ⟨3, rfl⟩
  d_odd := ⟨4, rfl⟩
  d_ge := by decide

class PlanOK [LaunchDepth.Roster] : Prop where
  cast : Roster.cast = casting

def center : Lane → 𝓡
  | none => 1.5 / 63
  | some i => (9 * (i.val : 𝓡) + 0.5) / 63

/-- Phase arc of radius r/63, allowing a valuation norm < 1
fringe in the distance comparison. Distance mod 1, measured via cbar. -/
def roundArc (c r : 𝓡) : Set 𝓡 :=
  {x | Fringe 1 |cbar 1 (x - c)| (r / 63)}

/-- Arc around the lane center. -/
def fan (i : Lane) (r : 𝓡) := roundArc (center i) r

def zone (i : Lane) := fan i 0.2

/-- Buffered registration arc, around an A slot. -/
def halo (i : Slot) := fan (some i) 0.66

/-! ## Windows of spatial test directions -/

/-- Anisotropic box of test directions in label space. -/
def window (h v : ℝ) : Set AsymptoticVector3 :=
  {x | ‖hor x‖ ≤ h ∧ ‖x 2‖ ≤ v}

section
variable {a b c d : ℝ} {v : AsymptoticVector3}

theorem window_mono {h v h' v'} (h₁ : h ≤ h') (v₁ : v ≤ v') :
    window h v ⊆ window h' v' :=
  fun _ x => ⟨x.1.trans h₁, x.2.trans v₁⟩

theorem window_zero {h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) : (0 : AsymptoticVector3) ∈ window h v := by
  simpa only [window, mem_ofPred_eq, map_zero, norm_zero, Pi.zero_apply] using And.intro hh hv

lemma window_add {x y} (hx : x ∈ window a b) (hy : y ∈ window a b) :
    x + y ∈ window a b := by
  constructor
  · rw [map_add]
    exact um_add hx.1 hy.1
  · exact um_add hx.2 hy.2

lemma window_smul (hv : v ∈ window a b) {s : 𝓡}
    (h : ‖s‖ * a ≤ c) (k : ‖s‖ * b ≤ d) : s • v ∈ window c d := by
  constructor
  · rw [map_smul, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv.1 (norm_nonneg _)).trans h
  · rw [Pi.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left hv.2 (norm_nonneg _)).trans k

lemma window_unit (hv : v ∈ window a b) {s : 𝓡} (hs : ‖s‖ ≤ 1) :
    s • v ∈ window a b :=
  window_smul hv (mul_le_of_le_one_left ((norm_nonneg _).trans hv.1) hs)
    (mul_le_of_le_one_left ((norm_nonneg _).trans hv.2) hs)

end

variable [w : Params] [Address]

/-! ## Geometric test

* time rate exp(S 211),
* spatial rate penalty exp(S 225),
* pair rate penalty exp(B 290).

In particular the **normalized** deformation of a path through all
of the disk is cheap across a piece (even on the largest passive T2
gaps). Pair jets have a smaller range of test directions.
-/

abbrev timeW := Real.exp (-w.S 211)
abbrev spaceW := Real.exp (-w.S 225)
abbrev pairW := Real.exp (-w.B 290)
abbrev gapW := Real.exp (-w.S 224)

def panel (h v : ℝ) : Set (𝓡 × AsymptoticVector3) :=
  {t : 𝓡 | ‖t‖ ≤ timeW} ×ˢ window h v

abbrev widePanel (d : ℝ) := panel (d * spaceW) ((d^2)⁻¹ * spaceW)
abbrev pairPanel (d : ℝ) := panel pairW ((d^2)⁻¹ * pairW)

/-- Spatial geometry and joint jets; `pair` differentiates in time
and for simultaneous translations of the two labels. -/
structure Clarity (d : ℝ) (S : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) : Prop where
  depth : 1 ≤ d
  det {p} : p ∈ disk → (jacobianWithin univ (S t) p).det = 1
  inj : InjOn (S t) disk
  size {p} : p ∈ disk → ‖S t p‖ ≤ 1
  jet {p} : p ∈ disk → JetBound (widePanel d) (Function.uncurry S) (t, p) 1
  pair {p q} : p ∈ disk → q ∈ disk →
    JetBound (pairPanel d) (fun x => S x.1 (p+x.2) - S x.1 (q+x.2)) (t, 0) ‖S t p - S t q‖

/-- Pure-motion estimate with a variable depth tag. -/
structure Pane (D : 𝓡 → ℝ) (J : Set 𝓡)
    (S : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (c : 𝓡 → Col (VJet 2)) : Prop where
  reg : RegularOn (Function.uncurry S) (J ×ˢ disk)
  at' {t} : t ∈ J → Clarity (D t) S t
  ode {t p} : t ∈ J → p ∈ disk →
    HasDerivAt (fun s => S s p) (VJet.ceval (c t) (S t p)) t

/-! ## Common API for regular passes -/

/-- Positioning in circular coordinates, at one gate. -/
structure Print (d : ℝ) (u : AsymptoticVector3 → AsymptoticVector3) (k a : 𝓡) (θ : 𝓡 → 𝓡) : Prop where
  reg : RegularOn u disk
  jet {p} : p ∈ disk → JetBound (window d (d^2)⁻¹) (hor ∘ u) p 1
  rim : MapsTo u disk rim
  inj {p q} : p ∈ disk → q ∈ disk → Same (u p) (u q) → p = q
  k_norm : ‖k‖ = d^2
  axial {p} : p ∈ disk → u p 2 = k * (p 2 + f0)
  a_pos : 0 < a
  a_norm : ‖a‖ = d⁻¹
  horizontal {p q} : p ∈ disk → q ∈ disk → p 2 = q 2 →
    hor (u p) - hor (u q) = a • O2.rotate2 (θ (p 2)) (hor p - hor q)

/-- Pure motion, on each launch path of a regular track.
Note the two Pane estimates on the short band. -/
structure Route (c : LaunchDepth.Track) (R : ℕ → ℝ)
    (gate : ℕ → AsymptoticVector3 → AsymptoticVector3)
      (S : ℕ → 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  anchor {i} : i ≤ c.m → EqOn (c.anchor i ∘ gate c.m) (gate i) disk
  step {i} : i < c.m → EqOn (c.step i ∘ gate (i+1)) (gate i) disk
  before {i t} : i ≤ c.m → ‖t - c.start i‖ < Cadence.collar → EqOn (S i t) (gate i) disk
  at_gate {i j t} : i ≤ j → j ≤ c.m → ‖t - c.gate j‖ < Cadence.collar →
    EqOn (S i t) (gate j) disk

  short {i t} : i ≤ c.m → t ∈ (Track.shortBand c) i →
    EqOn (S i t) ((c.short i).f t ∘ gate i) disk
  pair {i t} : i < c.m → t ∈ (Track.pairBand c) i →
    EqOn (S i t) ((c.pairPlay i).f t ∘ gate (i+1)) disk
  join {i j t} : i ≤ j → j < c.m → t ∈ (Track.joinBand c) j →
    EqOn (S i t) ((c.join j).f t ∘ gate (j+1)) disk

  shortPane {i} : i ≤ c.m →
    Pane (fun _ => R i) (Track.shortBand c i) (S i) (Track.play c i).cmd
  pairPane {i} : i < c.m →
    Pane (fun _ => R (i+1)) (Track.pairBand c i) (S i) (Track.play c i).cmd
  pathPane {i} : i ≤ c.m →
    Pane (R ∘ (Track.site c) i) (Track.path c i ∩
      (Track.early c)) (S i) (Track.play c i).cmd

/-! ## T1 -/

variable [Day] [Hall]

def length₁ (i : ℕ) := Day.loom.steps (Day.passes - i)

def U₁ (i : ℕ) (p : AsymptoticVector3) :=
  Day.deck.s.fold (zeros (length₁ i)) (q p)

def k₁ (i : ℕ) := Day.deck.s.len (length₁ i)
def a₁ (i : ℕ) := Day.deck.s.wid (length₁ i) * a

def gate₁ (i : ℕ) (p : AsymptoticVector3) := t1.base i • ring (U₁ i p)

def S₁ (i : ℕ) (t : 𝓡) (p : AsymptoticVector3) :=
  (Track.play t1 i).f t (gate₁ t1.m p)

/-- Positioning for T1; pre-split, so still using zero-angle gearing. -/
class Ready₁ : Prop where
  route : Route t1 R₁ gate₁ S₁
  print {i} : i ≤ t1.m → Print (R₁ i) (U₁ i) (k₁ i) (a₁ i) (fun _ => 0)
  strip {i} : i ≤ t1.m → MapsTo (U₁ i) disk (strip 0.4)
  U₁_root (p) : U₁ t1.m p = q p
  U₁_succ {i p} : i < t1.m → p ∈ disk →
    U₁ i p = t1.theater.pass.E (U₁ (i+1) p)
  root (p) : gate₁ t1.m p = Hall.r • ring (q p)

/-! ## Lanes, in material coordinates -/

variable [Act]

/-- Longitude just before the split (in the shallows-to-depth reading
of the windings). Linear plus constant; lanes are defined by which arcs are
hit **here**, before the longitude is multiplied by 63. -/
def phase (z : 𝓡) := kappa * (z + f0)

def lane (i : Lane) : Set AsymptoticVector3 := {p | phase (p 2) ∈ zone i}

/-- The two sides, A (`false`) or B (`true`). -/
def lanes : Bool → Set AsymptoticVector3
  | false => ⋃ i, lane (some i)
  | true => lane none

/-- A lane envelope; needn't itself specify the vorticity support. -/
def active := lanes false ∪ lanes true

/-- Basic lane geometry. For more specialized lemmas, see `Fans` in Readout. -/
class ArcOK : Prop where
  halo_left (i) : zone (some i) ⊆ halo i
  lane_open (i) : OpenRep (lane i)
  lane_local (i) {p q : AsymptoticVector3} :
    ‖q 2 - p 2‖ < ‖kappa‖⁻¹ → p ∈ lane i → q ∈ lane i
  lanes_open (b) : OpenRep (lanes b)
  lanes_local (b) {p q : AsymptoticVector3} :
    ‖q 2 - p 2‖ < ‖kappa‖⁻¹ → p ∈ lanes b → q ∈ lanes b
  disjoint : Disjoint (lanes false) (lanes true)

section
omit w [Hall]

lemma ArcOK.active_open [ArcOK] : OpenRep active :=
  (lanes_open false).union (lanes_open true)

lemma ArcOK.active_local [ArcOK] {x y : AsymptoticVector3} (h : ‖y 2 - x 2‖ < ‖kappa‖⁻¹) :
    x ∈ active → y ∈ active :=
  Or.imp (lanes_local false h) (lanes_local true h)

lemma ArcOK.active_local_iff [ArcOK] {x y : AsymptoticVector3} (h : ‖y 2 - x 2‖ < ‖kappa‖⁻¹) :
    y ∈ active ↔ x ∈ active :=
  ⟨active_local (by rwa [norm_sub_rev]), active_local h⟩

end

/-! ## T2 -/

variable [Encore] [LaunchDepth.Cabinet]

def beforeU (p : AsymptoticVector3) := Day.deck.s.fold (zeros toSplit) (q p)

def splitU (p : AsymptoticVector3) := Cabinet.kit.s.place casting (beforeU p)

def theta (z : 𝓡) := Cabinet.kit.s.angle (phase z)

def length₂ (i : ℕ) := Act.extra' + Act.loom.steps (Act.loom.passes - i)

def U₂ (i : ℕ) (p : AsymptoticVector3) :=
  Cabinet.kit.w.spine (length₂ i) (splitU p)

def k₂ (i : ℕ) := Encore.deck.s.len (length₂ i) * 63 * kappa
def a₂ (i : ℕ) :=
  Encore.deck.s.wid (length₂ i) * Cabinet.kit.s.shrink * Day.deck.s.wid toSplit * a

def gate₂ (i : ℕ) (p : AsymptoticVector3) := t2.base i • ring (U₂ i p)

def S₂ (i : ℕ) (t : 𝓡) (p : AsymptoticVector3) :=
  (Track.play t2 i).f t (gate₂ t2.m p)

abbrev splitDepth := Real.exp (0.5 * Cadence.delta)

def splitK := 63 * kappa
def splitA := Cabinet.kit.s.shrink * Day.deck.s.wid toSplit * a

/-- Positioning for T2; twin gearings after the split. `split_print`, etc.
capture the placement just at split, shallower than all these gates. -/
class Ready₂ : Prop where
  route : Route t2 R₂ gate₂ S₂
  print {i} : i ≤ t2.m → Print (R₂ i) (U₂ i) (k₂ i) (a₂ i) theta
  theta_regular : Regular theta
  theta_jet (z) : JetBound {x | ‖x‖ ≤ ‖kappa‖⁻¹} theta z 1
  theta_left {j z} : phase z ∈ halo j → theta z = fixed (beta j)
  rooms {i} : i ≤ t2.m → ∀ b, ∀ {p}, p ∈ disk ∩ lanes b → U₂ i p - desk b ∈ strip 0.4
  to_right {i p} : i ≤ t2.m → p ∈ disk → (∀ j, phase (p 2) ∉ halo j) →
    U₂ i p - desk true ∈ strip 0.4

  split_print : Print splitDepth splitU splitK splitA theta
  split_pos : 0 < splitK
  split_det {p} : p ∈ disk → afterSplit ^ 3 * (jacobianWithin univ splitU p).det = 1
  split_rooms (b) {p} : p ∈ disk ∩ lanes b → splitU p - desk b ∈ strip 0.4
  split_to_right {p} : p ∈ disk → (∀ j, phase (p 2) ∉ halo j) →
    splitU p - desk true ∈ strip 0.4
  split_heart : MapsTo splitU disk Cabinet.kit.w.heart
  root {p} : p ∈ disk → gate₂ t2.m p =
    Encore.deck.anchor afterSplit 0 (zeros Act.extra') (afterSplit • ring (splitU p))

/-! ## Sharp T2

Through an active lane, for a pair band: vertical rate
`reach₂ i`, based on deeper gearing `R₂ i ^ 2` times a small
overshoot. Also paired jets, for any (even different) active lanes.
-/

def reach₂ (i : ℕ) := R₂ i ^ 2 * Real.sqrt (Real.sqrt Act.loom.turns)

structure Focus (D K : ℝ) (S : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (t : 𝓡) : Prop where
  jet {p} : p ∈ disk ∩ active →
    JetBound (panel D K⁻¹) (Function.uncurry S) (t, p) 1
  pair {p q} : p ∈ disk ∩ active → q ∈ disk ∩ active →
    JetBound (panel pairW K⁻¹) (fun x => S x.1 (p+x.2) - S x.1 (q+x.2)) (t, 0) ‖S t p - S t q‖

/-- Sharper vertical price through each band (T2). -/
class Sharp : Prop where
  short {i t} : i ≤ t2.m → t ∈ (Track.shortBand t2) i →
    Focus (R₂ i) (reach₂ i) (S₂ i) t
  pair {i t} : i < t2.m → t ∈ (Track.pairBand t2) i →
    Focus (R₂ (i+1)) (reach₂ i) (S₂ i) t

end PressureFeedback.WindingPlacement

end

end OAI.MathematicalPhysics.NavierStokes
