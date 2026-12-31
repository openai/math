module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TripLaw
public import OAI.Analysis.AsymptoticField.Expo.ExponentPriorities
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.HyperfiniteArray
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.AtmosphereStages
import OAI.Analysis.AsymptoticField.Ultrametric

/-! # Laws of the chamber gates

Paper IV §GM. Interface for using the gates in firmware recipes,
grouped by purpose. See `Payload` for the gates themselves, `Claims`
for the proofs (also certificates for e.g. private tests and actual
playback).

* `Bid`: input qualification. For the Main entrance use `Credit.plant`.
* `Regular`: coarse stability/cost. `Award`: output estimates.
  `DeskLaw`: console validity (desk = fixed weather and flash proxy).
* `Legacy`: linear reading, even at tangent level. `Shots`: dose prices.
* `Hush`: dark calls; leading rest in Main.
* `Credit`: credit for minted arrivals.
* `Return`: erasure.

Also `AmbientField.Glints`, a clearance law from Air (see end).

Norms on the model spaces are **valuation** norms; for ordinary
size use `cmag`, or absolute value on model scalars.
We give symmetric statements even if not all details are later needed
(e.g., erasure on the tray as well as dial).
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set

namespace StableCascade.CapsuleExposure

open Analysis.AsymptoticField RegularStages
open ResponseSwitch (Phase)
open scoped FastCol

variable [Scale] [p : Params]

/-! ## Input qualifications -/

namespace Cost

/-- Ordinary memory unit. -/
abbrev e (n : ℝ) := Real.exp (-n * Expo.memOrd)

/-- Ordinary unit, velocity pricing. -/
abbrev u (n : ℝ) := Real.exp (-Expo.visc - n * Expo.memOrd)

/-- A trip cap is Q^100. -/
abbrev Q := Real.exp (Expo.visc * p.S 981)

/-- Small power, well below Q with rate separation. -/
abbrev P := Real.exp (p.B 998.6)

end Cost

open Cost

structure MutedFog (x : Fog.X) : Prop where
  velocity : ‖x.1‖ ≤ u 4
  visibility : ‖x.2‖ ≤ e 4

structure MutedSky (x : Sky.X) : Prop where
  velocity (t) : t ∈ Ico 0.130 0.153 → ‖SmTime.trace x.1 t‖ ≤ u 4
  viscosity : ‖x.2 - (show (VS.r ×ₚ VS.r).X from (1, 1))‖ ≤ e 4

/-- Ordinary weather budget. On Main, local in time. -/
abbrev Mute : (a : Phase) → (Weather a).X → Prop
  | .late => MutedFog
  | .early => MutedSky

/-- Extra price to issue glossy packets. All-order, for the panoramic claims.
As a criterion, we don't have to define a stronger vector space: just use
representatives. -/
def Velvet (f : Bell.X) : Prop :=
  ∃ v, Represents v f ∧ ∀ k : ℕ, Ev i, ‖(v i).order k‖ ≤
    scalePower (-Expo.visc - 3.95 * Expo.memOrd + k * p.B 510) i

/-- Permitted proxy price. -/
abbrev Faint (x : Fax.X) := ‖x‖ ≤ u 6

/-- Actual proxy price. Include the weaker inequality for easy routing. -/
structure Whisper (x : Fax.X) : Prop where
  faint : Faint x
  norm : ‖x‖ ≤ u 70

variable [Width]

/-- Literal signs. -/
def tint (k : Crew) (s : Signs k) : (Qty k).X :=
  DCol.lift fun i j => ResponseSwitch.sign (rawBit i k (reprSeq s i) j)

/-- Near the nominal signs, in ordinary magnitude. A small valuation
thickening is deliberate (qualification is stable). -/
def TrueColor (k : Crew) (s : Signs k) (x : (Qty k).X) : Prop :=
  ‖x‖ ≤ 1 ∧ ∃ y, ‖x - y‖ ≤ Q⁻¹ ∧ cmag (y - tint k s) ≤ 0.04

/-- Digital scalar arrival budget. -/
abbrev Primed : (a : Phase) → Tags a → (Cup a).X → Prop
  | .late, s, x =>
    TrueColor (.bank .late) s.1 x.1 ∧
    TrueColor (.bank .early) s.2.1 x.2.1 ∧
    TrueColor .data s.2.2 x.2.2
  | .early, s, x =>
    TrueColor (.bank .early) s.1 x.1 ∧
    TrueColor .data s.2 x.2

/-- Crews taking actual minted payloads. (Sign uses expose.) -/
abbrev Serves (a : Phase) (k : Crew) :=
  Crew.carries a k ∧ k ≠ .sign

/-- Crews taking analog readings. -/
abbrev Sings (a : Phase) (k : Crew) :=
  Crew.carries a k ∧ k ≠ Crew.busy a ∧ ¬ k.Bit

variable [Gates]

/-- Qualification rules. -/
class Bid : Prop where
  minus {x} : (Gates.enter .late).Ok x ↔ MutedFog x.1 ∧ ‖x.2‖ ≤ CascadeTransport.cap
  enter {a x} : (Gates.enter a).Ok x → Mute a x.1 ∧ ‖x.2‖ ≤ CascadeTransport.cap
  survey {a k x} : (Gates.survey a k).Ok x ↔
    Mute a x.1 ∧ Faint x.2.1 ∧ ‖x.2.2‖ ≤ CascadeTransport.cap
  flash {a s x} : (Gates.flash a s).Ok x ↔ Mute a x.1 ∧ Primed a s x.2
  tray {a x} : (Gates.tray a).Ok x ↔ Mute a x.1 ∧ Faint x.2
  dial {a s x} : (Gates.dial a s).Ok x ↔ Mute a x.1 ∧ Faint x.2
  wand {s x} : (Gates.wand s).Ok x ↔ MutedSky x.1 ∧ Faint x.2
  read {a k x} : (Gates.read a k).Ok x ↔
    Mute a x.1 ∧ Faint x.2.1 ∧ Faint x.2.2.1 ∧ ‖x.2.2.2‖ ≤ CascadeTransport.cap
  mint {a k s x} : (Gates.mint a k s).Ok x ↔ MutedFog x.1 ∧ Faint x.2.1 ∧ Faint x.2.2
  expose {x} : Gates.expose.Ok x ↔ MutedFog x.1 ∧ ‖x.2‖ ≤ Q

/-! ## Costs and prices -/

/-- Basic cost. -/
structure Allowance {A B : VS} (g : A ⇝ B) : Prop where
  reg : g.Reg (Budget.fee 929.34)
  bound {x} : g.Ok x → ‖g.out x‖ ≤ Budget.fee 929.34

/-- Coarse stability and values throughout. -/
class Regular : Prop where
  enter a : Allowance (Gates.enter a)
  survey a k : Allowance (Gates.survey a k)
  flash a s : Allowance (Gates.flash a s)
  tray a : Allowance (Gates.tray a)
  dial a s : Allowance (Gates.dial a s)
  read a k : Allowance (Gates.read a k)
  expose : Allowance Gates.expose
  mint dest k tag : Allowance (Gates.mint dest k tag)
  wand s : Allowance (Gates.wand s)

/-- Emission and console receipts. -/
class Award : Prop where
  enter {a x} : (Gates.enter a).Ok x → Whisper ((Gates.enter a).out x)
  flash {a s x} : (Gates.flash a s).Ok x → Whisper ((Gates.flash a s).out x)
  expose {x} : Gates.expose.Ok x → Whisper (Gates.expose.out x).1
  dr {x} : (Gates.tray .late).Ok x →
    ∀ j, ‖cget ((Gates.tray .late).out x).2.1 j - 1‖ ≤ e 0.0109
  dv {x} : (Gates.tray .late).Ok x →
    ∀ j, ‖cget ((Gates.tray .late).out x).2.2 j - 1‖ ≤ e 0.0109
  /-- Uniform excursion price at fixed weather. -/
  flash_lip {a s w x y} :
    (Gates.flash a s).Ok (w, x) → (Gates.flash a s).Ok (w, y) →
    ‖(Gates.flash a s).out (w, x) - (Gates.flash a s).out (w, y)‖ ≤ u 60 * ‖x - y‖
  tray {a x} : (Gates.tray a).Ok x → ‖(Gates.tray a).out x‖ ≤ 1
  dial {a s x} : (Gates.dial a s).Ok x → ‖(Gates.dial a s).out x‖ ≤ 1
  wand {s x} : (Gates.wand s).Ok x → ‖(Gates.wand s).out x - tint .data s‖ ≤ e 0.012

/-! ## Console standard

Both chambers implement the deck-and-dial standard of the calibration
protocol. The validity claim is local, at fixed proxies; it applies to
all dial choices with those proxies.
-/

abbrev Desk (a : Phase) := Weather a ×ₚ Fax

/-- The programmable badge part of the desk output. -/
def badge : (a : Phase) → (Desk a).X → (Badge a).X
  | .late, x => ((Gates.tray .late).out x).1
  | .early, x => (Gates.tray .early).out x

class DeskLaw : Prop where
  dial {a x} : (Gates.tray a).Ok x → ∀ s, (Gates.dial a s).Ok x
  valid {a x} : (Gates.tray a).Ok x →
    ResponseSwitch.Valid (badge a x).1 (badge a x).2
      (fun s => ((Gates.dial a s).out x).1) (fun s => ((Gates.dial a s).out x).2)
  boost {x} : (Gates.tray .late).Ok x → LaneUnit (((Gates.tray .late).out x).2.2)

/-! ## Measurements

We ask for linearity even for arbitrarily large packets, as long as
the weather and proxies qualify.
-/

/-- Main dose fee in units t. -/
structure SkyFee (t : ℝ) (x : Sky.X) : Prop where
  velocity (s) : s ∈ Ico 0.130 0.153 → ‖SmTime.trace x.1 s‖ ≤ t * u 4
  viscosity : ‖x.2‖ ≤ t * e 4

structure FogFee (t : ℝ) (x : Fog.X) : Prop where
  velocity : ‖x.1‖ ≤ t * u 4
  visibility : ‖x.2‖ ≤ t * e 4

abbrev DoseFee : (a : Phase) → ℝ → (Weather a).X → Prop
  | .late => FogFee
  | .early => SkyFee

abbrev ProxyFee (t : ℝ) (x : Fax.X) := ‖x‖ ≤ t * u 6

abbrev Voices (d : Dock) (k : Crew) := Dot (Batch d k).X → Dot (Qty k).X

/-- Output is lane-wise linear in the packet, also at tangent level.
Even in the estimates we can use the zeroth-order view. For the
*tangent correction* `(m p).vel`, ask for the estimate when the
auxiliary tangents are within a specified budget. -/
abbrev Reading (d : Dock) (k : Crew) (f : Voices d k) (fee : ℝ → Prop) : Prop :=
  CascadeTransport.PerLane d k f fun m =>
    (∀ p, ‖(m p).val‖ ≤ P * ‖Pkt.view 0 p‖) ∧
    ∀ t, fee t → ∀ p, ‖(m p).vel‖ ≤ t * P * ‖Pkt.view 0 p‖

/-- Measuring with qualified weather and proxies (and their tangents). -/
class Legacy : Prop where
  survey {a : Phase} (k) {w : Dot (Weather a).X} {g : Dot Fax.X} :
    Mute a w.val → Faint g.val →
    Reading (landing a) k (fun x => (Gates.survey a k).run ⦗w, g, x⦘)
      (fun t => DoseFee a t w.vel ∧ ProxyFee t g.vel)
  read {a : Phase} (k) {w : Dot (Weather a).X} {g h : Dot Fax.X} :
    Mute a w.val → Faint g.val → Faint h.val →
    Reading (landing a) k (fun x => (Gates.read a k).run ⦗w, g, h, x⦘)
      (fun t => DoseFee a t w.vel ∧ ProxyFee t g.vel ∧ ProxyFee t h.vel)
  ni (a k) : NearlyInternalOn (Gates.read a k).run
    { x | Mute a x.val.1 ∧ Faint x.val.2.1 ∧ Faint x.val.2.2.1 }

/-! ## Dose prices -/

/-- Scale with norm t⁻¹ for t positive. -/
abbrev shutter (t : ℝ) : 𝓡 := cpowN (Real.log t⁻¹)

omit p [Width] in
lemma shutter_norm {t} (ht : 0 < t) : ‖shutter t‖ = t⁻¹ := norm_cpowN_log (inv_pos.mpr ht)

/-- High-order clearance for a probed Fog; used issuing packets
at invisibility. -/
structure Glint (t : ℝ) (w : Dot Fog.X) : Prop where
  pos : 0 < t
  fog : FogFee t w.vel
  base : Velvet w.l.val
  tilt : Velvet (shutter t • w.l.vel)

/-- For clearance of the sensitive probes (e.g. in GI), where the
stability price of `Regular` can be too large. Charges homogeneous
in a fee t. See `Legacy` for read and survey. -/
class Shots : Prop where
  enter {a x y t} :
    (Gates.enter a).At x y → DoseFee a t x.l.vel → ‖x.r.vel‖ ≤ t * P⁻¹ →
    ‖y.vel‖ ≤ t * u 70
  flash {a s x y t} :
    (Gates.flash a s).At x y → DoseFee a t x.l.vel → ‖x.r.vel‖ ≤ t * P⁻¹ →
    ‖y.vel‖ ≤ t * u 70
  tray {a x y t} :
    (Gates.tray a).At x y → DoseFee a t x.l.vel → ProxyFee t x.r.vel →
    ‖y.vel‖ ≤ t
  dial {a s x y t} :
    (Gates.dial a s).At x y → DoseFee a t x.l.vel → ProxyFee t x.r.vel →
    ‖y.vel‖ ≤ t
  wand {s x y t} :
    (Gates.wand s).At x y → SkyFee t x.l.vel → ProxyFee t x.r.vel →
    ‖y.vel‖ ≤ t
  mint {a k s x y t} :
    (Gates.mint a k s).At x y → Glint t x.l → ProxyFee t x.r.l.vel → x.r.r = 0 →
    ‖y.vel‖ ≤ t * P
  sign {x y t} :
    Gates.expose.At x y → x.l.r = 0 → Glint t x.l →
    ‖x.r.val‖ ≤ 1 → ‖x.r.vel‖ ≤ t →
    ‖y.r.val‖ ≤ P ∧ ‖y.r.vel‖ ≤ t * P
  quiet {x y} :
    (Gates.enter .early).At x y → x.r.vel = 0 → x.l.r.l.vel = 0 →
    (∀ t ∈ Ico 0.130 0.144, SmTime.trace x.l.l.vel t = 0) → y.vel = 0

/-! ## Darkness -/

/-- In Minus, when the visibility (also tangent) is zero, Entry and
Exit have zero proxy output and (at fixed weather) the sent signs
are lane-local. In Main Entrance, a leading interval with zero proxy
output (only stated here for values). -/
class Hush : Prop where
  enter {x y} : (Gates.enter .late).At x y → x.l.r = 0 → y = 0
  expose {x y} : Gates.expose.At x y → x.l.r = 0 → y.l = 0
  lane {w g h y z} (j : Ultra (Idx .sign)) :
    Gates.expose.At ⦗w, g⦘ y → Gates.expose.At ⦗w, h⦘ z → w.r = 0 →
    cget g.val j = cget h.val j → cget g.vel j = cget h.vel j →
    cget y.r.val j = cget z.r.val j ∧ cget y.r.vel j = cget z.r.vel j
  blank {w g y} :
    Gates.expose.At ⦗w, g⦘ y → w.r = 0 → g = 0 → y.r = 0
  rest {x} : (Gates.enter .early).Ok x →
    ∀ {t : Hyper ℝ}, t ≤ 0.132 → SmTime.trace ((Gates.enter .early).out x) t = 0

/-! ## Seating and credit

A seat carries a conservative allowance and its provenance. With
gloss, mint ensures both on departure. A simple corollary
(`Seat.ride`) moves a seat along any eligible ride. `Credit` then
lets us cash it in (e.g., get a calibrated reading at any qualified
weather and proxies).
-/

abbrev Wax := Fog ×ₚ Fax ×ₚ Fax

/-- The flash proxy needs no extra qualification to mint, but to
mint sharply we also ask that the exposure proxy is actual. -/
structure Gloss (x : Wax.X) : Prop where
  velvet : Velvet x.1.1
  actual : ∃ g, Gates.expose.Ok (x.1, g) ∧ (Gates.expose.out (x.1, g)).1 = x.2.2

/-- The passenger's token: cost and proximity to a particular mint,
tested in a common second-order view. -/
structure Seat (a : Phase) (k : Crew) (s : Signs k)
    {d} (y : (Batch d k).X) : Prop where
  cap : ‖y‖ ≤ CascadeTransport.cap
  small : ‖y‖ ≤ P
  origin : ∃ x, (Gates.mint a k s).Ok x ∧ Gloss x ∧
    ‖Pkt.viewAll 2 y - Pkt.viewAll 2 ((Gates.mint a k s).out x)‖ ≤ CascadeTransport.accuracy * P

/-- Arrivals on credit. Can cash in
* digitally: gives qualified Forge input, or
* on an analog lane (at the pilot): gain near one in ordinary size,
  a unit in valuation.

Also a sign budget at invisibility (to enter Minus),
and mint guarantee with sharper data (`Gloss`). -/
class Credit : Prop where
  /-- Enables re-signing. -/
  sign {x} :
    Gates.expose.Ok x → x.1.2 = 0 → Velvet x.1.1 →
    ‖(Gates.expose.out x).2‖ ≤ CascadeTransport.cap
  mint {a k s x} :
    (Gates.mint a k s).Ok x → Gloss x → Seat a k s ((Gates.mint a k s).out x)
  plant {w y} :
    MutedSky w → Seat .early .seed (blank _) y → (Gates.enter .early).Ok (w, y)
  survey {a k s x} :
    (Gates.survey a k).Ok x → Serves a k → k.Bit → Seat a k s x.2.2 →
    TrueColor k s ((Gates.survey a k).out x)
  read {a k x} :
    (Gates.read a k).Ok x → Sings a k → Seat a k (blank _) x.2.2.2 →
    ∀ j, |cget ((Gates.read a k).out x) j - 1| ≤ 0.002 ∧
      ‖cget ((Gates.read a k).out x) j‖ = 1

/-! ## Erasure

Forgets *input and weather prefix* in a specific sense. -/

/-- For Main erasure we keep weather fixed on the Forge window;
Entry may have produced different profiles for the Forge call. -/
structure Post (x y : Sky.X) : Prop where
  velocity (t) : t ∈ Ico 0.147 0.153 → SmTime.trace x.1 t = SmTime.trace y.1 t
  viscosity : x.2.2 = y.2.2

abbrev Fixed : (a : Phase) → (Weather a).X → (Weather a).X → Prop
  | .late => Eq
  | .early => Post

abbrev sunset : Phase → Set (Hyper ℝ)
  | .late => Ico 0.033 0.042
  | .early => Ico 0.1485 0.153

abbrev Suffix (a : Phase) (f g : Fax.X) :=
  EqOn (SmTime.trace f) (SmTime.trace g) (sunset a)

abbrev FixedDot (a : Phase) (x y : Dot (Weather a).X) :=
  Fixed a x.val y.val ∧ Fixed a x.vel y.vel

abbrev SuffixDot (a : Phase) (x y : Dot Fax.X) :=
  Suffix a x.val y.val ∧ Suffix a x.vel y.vel

abbrev Indelible (a : Phase) {B} (f : Weather a ×ₚ Fax ⇝ B) :=
  ∀ ⦃x x' y y'⦄, f.At x y → f.At x' y' →
    FixedDot a x.l x'.l → SuffixDot a x.r x'.r → y = y'

/-- On repeating restoration with fixed nominal signs, for two
qualified inputs satisfying `Fixed` on their weather, the issued proxies
agree on the suffix. And using qualified proxies agreeing there, tray, dial
and wand return the same results; for mint also hold weather and
exit proxy fixed. Includes tangents throughout. -/
class Return : Prop where
  flash {a s x x' y y'} :
    (Gates.flash a s).At x y → (Gates.flash a s).At x' y' →
    FixedDot a x.l x'.l → SuffixDot a y y'
  tray {a} : Indelible a (Gates.tray a)
  dial {a s} : Indelible a (Gates.dial a s)
  wand {s} : Indelible .early (Gates.wand s)
  mint {a k s w f f' g y y'} :
    (Gates.mint a k s).At ⦗w, f, g⦘ y → (Gates.mint a k s).At ⦗w, f', g⦘ y' →
    SuffixDot .late f f' → y = y'

/-! ## Corollaries -/

section
open CascadeTransport

variable {l : Leg} {m : Method l} {a} {k} {s : Signs k} {air} {x : (Batch (embarks l) k).X}

lemma Seat.ok (h : Seat a k s x) (f : Fare m) (w : m.gate air) :
    (m.ride k).Ok (air, x) :=
  (f.ok _ _).mpr ⟨w, h.cap⟩

lemma Seat.ride (h : Seat a k s x) (f : Fare m) (w : m.gate air) :
    Seat a k s ((m.ride k).out (air, x)) where
  cap := (f.le w _).trans h.cap
  small := (f.le w _).trans h.small
  origin := by
    obtain ⟨z, hz, gz, d⟩ := h.origin
    refine ⟨z, hz, gz, ?_⟩
    exact um_trans ((f.close w _).trans
      (mul_le_mul_of_nonneg_left h.small (Real.exp_pos _).le)) d

end

omit [Gates] in
private lemma lane_le {d k} (m : CascadeTransport.Action (CascadeTransport.Parcel d) 𝓡)
    (c : ∀ p, ‖(m p).val‖ ≤ P * ‖Pkt.view 0 p‖)
    (x : (Batch d k).X) (j) : ‖(m (cget x j)).val‖ ≤ P * ‖Pkt.viewAll 0 x‖ := by
  refine (c _).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [← Pkt.cget_viewAll]
  exact norm_cget_le ..

namespace Reading

omit [Gates]
variable {d k} {f : Voices d k} {fee} (h : Reading d k f fee)
include h

lemma diff (x y) :
    ‖(f x).val - (f y).val‖ ≤ P * ‖Pkt.viewAll 0 (x.val - y.val)‖ := by
  apply ColArray.norm_le_iff.mpr
  intro j
  obtain ⟨m, mv, -, e, -⟩ := h.split j
  rw [cget_sub, mv, mv]
  have b := lane_le m e (x.val - y.val) j
  rw [cget_sub, map_sub] at b
  exact b

lemma see (x) : ‖(f x).val‖ ≤ P * ‖Pkt.viewAll 0 x.val‖ := by
  simpa only [h.val_void, sub_zero, Prod.fst_zero, Dot.val] using h.diff x 0

lemma vary {t} (ht : 0 ≤ t) (b : fee t) (x) :
    ‖(f x).vel‖ ≤ max (P * ‖Pkt.viewAll 0 x.vel‖) (t * P * ‖Pkt.viewAll 0 x.val‖) := by
  apply ColArray.norm_le_iff.mpr
  intro j
  obtain ⟨m, _, v, e, c⟩ := h.split j
  rw [v]
  have hx : 0 ≤ P := (Real.exp_pos _).le
  refine um_add'
    (lane_le m e _ _)
    ((c t b _).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg ht hx)))
  rw [← Pkt.cget_viewAll]; exact norm_cget_le ..

end Reading

section
omit [Gates] p
variable {k : Crew} {s : Signs k} {s₀ : ∀ i, rawSigns k i}

omit [Scale] in
private lemma sign_bound (s₀ : ∀ i, rawSigns k i) (i) :
    ‖fun j => ResponseSwitch.sign (rawBit i k (s₀ i) j)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by
    dsimp [ResponseSwitch.sign]; split <;> simp

lemma represents_tint (h : Represents s₀ s) :
    Represents (fun i j => ResponseSwitch.sign (rawBit i k (s₀ i) j)) (tint k s) := by
  have hs : Ev i, reprSeq s i = s₀ i := by
    apply Ultra.mk_eq_mk.mp
    exact (represents_reprSeq s).trans h.symm
  apply Represents.congr
    (DCol.represents_lift ((PolyGrowth.const (1 : ℝ)).mono (holds_of_all fun i =>
      (sign_bound (reprSeq s) i).trans (by simp))))
  exact hs.mono fun _ hh => by rw [hh]

lemma norm_tint (k s) : ‖tint k s‖ ≤ 1 := by
  apply norm_mono_cmag (r := 1) _ |>.trans (by simp)
  exact (represents_tint (represents_reprSeq s)).cmag.le Represents.one (holds_of_all (sign_bound _))

end

section
omit [Gates]

lemma TrueColor.tint (k s) : TrueColor k s (CapsuleExposure.tint k s) :=
  ⟨norm_tint k s, _, by rw [sub_self, norm_zero]; exact inv_nonneg.mpr (Real.exp_pos _).le,
    by rw [sub_self, cmag_zero]; positivity⟩

lemma Primed.norm {a s x} (h : Primed a s x) : ‖x‖ ≤ 1 := by
  cases a
  case early => exact max_le h.1.1 h.2.1
  case late => exact max_le h.1.1 (max_le h.2.1.1 h.2.2.1)

lemma Primed.exists (a s) : ∃ x, Primed a s x := by
  cases a
  case early => exact ⟨(_, _), .tint .., .tint ..⟩
  case late => exact ⟨(_, _, _), .tint .., .tint .., .tint ..⟩

end

end StableCascade.CapsuleExposure


namespace StableCascade.AmbientField

open Analysis.AsymptoticField CapsuleExposure Cost RegularStages StageMaps
open scoped FastCol

variable [Scale] [p : Params]

/-- Clearance of minus atmosphere probes. A sufficiently small multiple
of the velocity tangent is also velvet, with quantitative threshold. -/
class Glints [StageMaps] : Prop where
  visible {x y} : minus.At x y → y.r = x.r
  velvet {x y} : minus.At x y → Velvet y.l.val
  tilt {x y} : minus.At x y → ∀ c : 𝓡, ‖c‖ * ‖x.l.vel‖ ≤ u 4.05 →
    ‖c • y.l.vel‖ ≤ u 4 ∧ Velvet (c • y.l.vel)

namespace Glints

variable [StageMaps] [Glints]

lemma glint {x y t} (h : minus.At x y) (ht : 0 < t) (hx : ‖x.l.vel‖ ≤ t * u 4.05)
    (hv : ‖x.r.vel‖ ≤ t * e 4) : Glint t y := by
  obtain ⟨n, v⟩ := tilt h (shutter t) (by rwa [shutter_norm ht, inv_mul_le_iff₀ ht])
  rw [norm_smul, shutter_norm ht, inv_mul_le_iff₀ ht] at n
  rw [← visible h] at hv
  exact ⟨ht, ⟨n, hv⟩, velvet h, v⟩

open Filter in
lemma mist {x y} (h : minus.At x y) : ∀ᶠ t in atTop, Glint t y := by
  filter_upwards [eventually_gt_atTop 0,
    eventually_ge_atTop (‖x.l.vel‖ / u 4.05), eventually_ge_atTop (‖x.r.vel‖ / e 4)] with t ht l r
  exact glint h ht ((div_le_iff₀ (Real.exp_pos _)).mp l) ((div_le_iff₀ (Real.exp_pos _)).mp r)

end Glints

end StableCascade.AmbientField

end

end OAI.MathematicalPhysics.NavierStokes
