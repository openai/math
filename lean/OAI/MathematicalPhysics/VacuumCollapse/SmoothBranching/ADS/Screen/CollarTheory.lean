module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kiosk.CollarKiosk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.CollarRelay
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Kin.BridgeTheory

/-!
# Work and compatibility for screened solutions

This file is an interface for two aspects of the full screen equation:

* `CollarTheory`: algebra and support for the load operators; work
  identities, compatibility of residuals, and wall identities;
  linearization along paths of states and trimming the derivative
  along paths of exact solutions with changing axes.
* `Kin.ForceTheory`: cutoff and compatibility repair for prescribed
  forcing.

The bulk plus screen residual is tested in actual lab variables and with
inner time units for the adjustments; see `Kin.weigh`. See also `RelayTheory`
alone for calibration and analytic behavior of the controls.

ADS qscreen, iprice and qpre.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Wave Wave.Lab Kin Kiosk

variable [Request] [Design] [Block] [Loom]

namespace Kiosk

theorem Inside.ready {N σ Q b} (h : Inside N σ Q b) : Ready N (here Q b) :=
  ⟨h.worthy, h.wide, h.cal⟩

/-- Lab edge at distance u times the gauge width from the screen. -/
def rim (N : Panel) (u : K) : K :=
  ftn * (3 + u * mon N.q.width) / 2

/-- Torque identities. -/
structure Balance (σ : Speed) (p Λ : WallTen) : Prop where
  time : pairW (wTime p) Λ = 0
  phase (φ) : pairW (dPhase φ p) Λ = 0
  axle (c) (hc : cross3 c σ.Ω = 0) : pairW (wAxle c p) Λ = 0

/-- Compatibility of a residual. -/
abbrev Compatible (σ : Speed) (Q : KMat 3 3) (b F : Burden) : Prop :=
  Aligned σ.ν ftn Q b.1 b.2 F

/-! ## Work -/

variable [Feedback]

/-- Rules at any state inside the constraints, with control χ. -/
structure Residual (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) (χ : Signal) : Prop where
  neat : NeatB ftn (load N σ Q b χ)
  aligned : Compatible σ Q b (load N σ Q b χ)
  outer (θ x) (hx : x ∈ shell (rim N 1) 1) : (load N σ Q b χ).1 θ x = res σ.ν b.1 θ x
  change {κ} : Tone N κ →
    SameB ftn (load N σ Q b (χ+κ)) (load N σ Q b χ + feed N σ Q b κ)
  feed_neat : NeatB ftn (feed N σ Q b χ)
  feed_aligned : Compatible σ Q b (feed N σ Q b χ)
  feed_outer (θ x) (hx : x ∈ shell (rim N 1) 1) : (feed N σ Q b χ).1 θ x = 0
  feed_add {κ} : Tone N κ →
    SameB ftn (feed N σ Q b (χ+κ)) (feed N σ Q b χ + feed N σ Q b κ)
  feed_smul (a : K) : SameB ftn (feed N σ Q b (a • χ)) (a • feed N σ Q b χ)
  weigh_feed {h} : Tangent N σ Q b h →
    weigh ftn (feed N σ Q b χ) h = 3*(1+σ.d0) * dRecord N (here Q b) χ (here Q h)
  dLoad_neat {h} : Tangent N σ Q b h → NeatB ftn (dLoad N σ Q b χ h)
  dLoad_outer {h} : Tangent N σ Q b h → ∀ θ x, x ∈ shell (rim N 1) 1 →
    (dLoad N σ Q b χ h).1 θ x = linRes σ.ν b.1 h.1 θ x
  dLoad_add {h j} : Tangent N σ Q b h → Tangent N σ Q b j →
    SameB ftn (dLoad N σ Q b χ (h+j)) (dLoad N σ Q b χ h + dLoad N σ Q b χ j)
  dLoad_sub {h j} : Tangent N σ Q b h → Tangent N σ Q b j →
    SameB ftn (dLoad N σ Q b χ (h-j)) (dLoad N σ Q b χ h - dLoad N σ Q b χ j)
  dLoad_smul {h} : Tangent N σ Q b h → ∀ a : K,
    SameB ftn (dLoad N σ Q b χ (a • h)) (a • dLoad N σ Q b χ h)
  dLoad_zero : SameB ftn (dLoad N σ Q b χ 0) 0
  green {h j} : Tangent N σ Q b h → Tangent N σ Q b j →
    weigh ftn (dLoad N σ Q b χ h) j - weigh ftn (dLoad N σ Q b χ j) h =
      3*(1+σ.d0) * (pairW (dmom σ b.1 h.1) (dDrive σ j.1)
        - pairW (dmom σ b.1 j.1) (dDrive σ h.1))

/-- Rules at any state inside the constraints. -/
structure Ledger (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden) : Prop where
  seating : Seating ftn Q
  even : EvenPair (here Q b)
  tangent_zero : Tangent N σ Q b 0
  tangent_add {h j} : Tangent N σ Q b h → Tangent N σ Q b j → Tangent N σ Q b (h+j)
  tangent_sub {h j} : Tangent N σ Q b h → Tangent N σ Q b j → Tangent N σ Q b (h-j)
  tangent_neg {h} : Tangent N σ Q b h → Tangent N σ Q b (-h)
  tangent_smul {h} : Tangent N σ Q b h → ∀ a : K, Tangent N σ Q b (a • h)
  feed_zero : SameB ftn (feed N σ Q b 0) 0
  load_off : SameB ftn (load N σ Q b 0) (clean N.q σ.ν ftn Q b.1 b.2)
  dLoad_off {h} : Tangent N σ Q b h →
    SameB ftn (dLoad N σ Q b 0 h) (dClean N.q σ.ν ftn Q b.1 b.2 h.1 h.2)
  residual {χ} : Tone N χ → Residual N σ Q b χ

/-! ## Path differentiation and trimming -/

/-- Path hypothesis, including for paths of solutions with moving axes.
Pointwise analyticity on the closed field domain and some uniform width
and price suffice. -/
structure Trail (N : Panel) (σ : Speed) (Q : K → KMat 3 3) (b : K → Burden) : Prop where
  inside : ∀ z ∈ delta, Inside N σ (Q z) (b z)
  path : PathB ftn b
  arc : Arc Q
  small : ∀ z ∈ delta, High N.q.width (Q z - Q 0)
  collar : ∃ u ∈ Set.Ioo gate 1, ∀ z ∈ delta, radial (b z).1 u
  width : ∃ w, ∀ z ∈ delta, RegularZ w (Function.uncurry (b z).1)
    (Set.univ ×ˢ fieldShell ftn)
  price : ∃ v, ∀ z ∈ delta, (∀ θ x, x ∈ fieldShell ftn → Price v ((b z).1 θ x)) ∧
    CostK v (b z).2

/-- A trimmed derivative: it accounts for the actual variations in
the cabin and at infinity. -/
structure Trim (N : Panel) (σ : Speed) (Q : K → KMat 3 3) (b : K → Burden) (h : Burden) :
    Prop where
  tangent : Tangent N σ (Q 0) (b 0) h
  cabin : Same (here (Q 0) h) (vary (fun z => here (Q z) (b z)))
  drive (θ x) :
    difZ (fun z => Lab.drive σ (b z).1 θ x) 0 1 = dDrive σ h.1 θ x
  mom (θ x) :
    difZ (fun z => Lab.mom σ (b z).1 θ x) 0 1 = dmom σ (b 0).1 h.1 θ x
  reading {κ} : Tone N κ →
    difZ (fun z => record N (here (Q z) (b z)) κ) 0 1 =
      dRecord N (here (Q 0) (b 0)) κ (here (Q 0) h)

end Kiosk

variable [Feedback]

class CollarTheory : Prop where
  cabin_room : 2*ftn < 1
  ledger {N σ Q b} : Inside N σ Q b → Ledger N σ Q b

  aligned_dLoad {N σ Q b χ h} : Quiet N σ Q b χ → Tangent N σ Q b h →
    Compatible σ Q b (dLoad N σ Q b χ h)
  balance {N σ Q b χ} : Quiet N σ Q b χ → Balance σ (mom σ b.1) (drive σ b.1)

  cabin_path {N σ} {Q : K → KMat 3 3} {b} :
    (∀ z ∈ delta, Inside N σ (Q z) (b z)) → PathB ftn b → Arc Q →
    (∀ z ∈ delta, High N.q.width (Q z - Q 0)) →
    PathReady N (fun z => here (Q z) (b z))
  fixed {N σ Q b} : Trail N σ (fun _ => Q) b →
    Trim N σ (fun _ => Q) b (varB b)
  var_load {N σ Q b χ} : Trail N σ (fun _ => Q) b → PathTone N χ →
    SameB ftn (varB (fun z => load N σ Q (b z) (χ z)))
      (dLoad N σ Q (b 0) (χ 0) (varB b) + feed N σ Q (b 0) (variation χ))
  trim {N σ Q b χ} : Trail N σ Q b → PathTone N χ →
    (∀ z ∈ delta, Quiet N σ (Q z) (b z) (χ z)) →
    ∃ h, Trim N σ Q b h ∧
      SameB ftn (dLoad N σ (Q 0) (b 0) (χ 0) h + feed N σ (Q 0) (b 0) (variation χ)) 0

namespace Kiosk
export CollarTheory (ledger)

/-! ## Cutting and repairing a bulk force -/

abbrev district (N : Panel) : Set (KV 4) :=
  shell (rim N 5) 1

structure Curtain (N : Panel) (ζ : K → K) : Prop where
  smooth : SmoothZ ζ Set.univ
  low (r) (hr : r ≤ 3 + 5.1 * mon N.q.width) : ζ r = 0
  high (r) (hr : 3 + 5.8 * mon N.q.width ≤ r) : ζ r = 1

/-- Apply the cutoff. -/
def crop (ζ : K → K) (f : LabTen) : LabTen :=
  fun θ x => ζ (2 * krad (space x) / ftn) • f θ x

/-- Input conditions. All the special width requirements for the
repair itself can be concentrated on the one function `cutDefect`. -/
structure Mandate (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden)
    (ζ : K → K) (f : LabTen) : Prop where
  inside : Inside N σ Q b
  marks : N.marks ≠ none
  curtain : Curtain N ζ
  smooth : SmoothT f (district N)
  symm (θ x) (hx : x ∈ district N) : (f θ x).IsSymm
  deck : DeckT f (district N)
  invt : InvtT f (district N)
  neutral (θ x) (hx : x ∈ shell (rim N 5) (2*ftn)) : f θ x = f 0 x
  div (θ x) (hx : x ∈ district N) : divB σ.ν b.1 f θ x = 0
  wall (θ x) (hx : x ∈ shell 1 1) : f θ x = 0
  phase : phasePair (rim N 5) b.1 f = 0
  width : WideF cycle N.q.width (cutDefect Q b ζ f)

/-- Final adjusted force. -/
abbrev prepay (N : Panel) (Q : KMat 3 3) (b : Burden) (ζ : K → K) (f : LabTen) : Burden :=
  prepared N Q b (crop ζ f) (cutDefect Q b ζ f)

structure Prepaid (N : Panel) (σ : Speed) (Q : KMat 3 3) (b : Burden)
    (ζ : K → K) (f : LabTen) : Prop where
  wanted : Wanted N (cutDefect Q b ζ f)
  even : EvenV (cutDefect Q b ζ f)
  neat : NeatB ftn (prepay N Q b ζ f)
  aligned : Compatible σ Q b (prepay N Q b ζ f)
  outer (θ x) (hx : x ∈ shell (rim N 6) 1) : (prepay N Q b ζ f).1 θ x = f θ x
  balance {χ h} : Quiet N σ Q b χ → Tangent N σ Q b h →
    SameB ftn (dLoad N σ Q b χ h) (-prepay N Q b ζ f) →
    dmom σ b.1 h.1 = 0 →
      Balance σ (mom σ b.1) (dDrive σ h.1)

/-- Translated in phase, matching screen fields. -/
structure Translate (φ : Phase) (b b' : Burden) : Prop where
  bulk (θ x) (hx : x ∈ fieldShell ftn) : b'.1 θ x = b.1 (θ+φ) x
  screen : b'.2 = b.2

end Kiosk

class Kin.ForceTheory : Prop where
  prepaid {N σ Q b ζ f} : Mandate N σ Q b ζ f → Prepaid N σ Q b ζ f
  prepay_path {N σ} {Q : K → KMat 3 3} {b ζ} {f : K → LabTen} {u} :
    (∀ z ∈ delta, Mandate N σ (Q z) (b z) ζ (f z)) →
    PathB ftn b → Arc Q → (∀ z ∈ delta, High N.q.width (Q z - Q 0)) →
    (∀ θ x, x ∈ district N → Arc (fun z => f z θ x)) →
    (∀ z ∈ delta, CostF u (cutDefect (Q z) (b z) ζ (f z))) →
      PathB ftn (fun z => prepay N (Q z) (b z) ζ (f z))
  prepay_translate {N σ Q b b' ζ f f' φ} :
    Mandate N σ Q b ζ f → Mandate N σ Q b' ζ f' →
    Translate φ b b' → (∀ θ x, x ∈ district N → f' θ x = f (θ+φ) x) →
      Translate φ (prepay N Q b ζ f) (prepay N Q b' ζ f')

namespace Kiosk
export Kin.ForceTheory (prepaid prepay_path prepay_translate)
end Kiosk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen
