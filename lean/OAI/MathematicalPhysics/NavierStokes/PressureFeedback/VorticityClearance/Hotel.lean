module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClearDynamics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Edition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Emulsion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast

/-!
# Contracts for the incumbent stage

Paper III RX. Before clearance, on the incumbent day:

* `Hotel`: projection regularity.
* `Booking`: other costs, geometry.
* `Spigot`: linearized spill from a force, momentum and bill datum.
  A launch adjustment and an actual ambient correction are part of
  the solution. Working with offsets; spill can then mobilize the
  prior-stage right inverse.

After clearance, see Persistent.

Common engine:

* Rooms: agreements on rectangular workspaces. Strip temporal
  widths; aperture calculus.
* `Room.Studio`, `Room.Developer`: kernel development (see
  `Concierge.developer`), allowing general placements.
* Some conversions (at end of file).
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open SmoothRepresentative OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain StressInverse Set Repinning
open scoped FastCol Matrix Matrix.Norms.Elementwise
open Cadence
open BufferedCylinder (Day Hall Signal)

open NonlinearStack

/-! ## Rooms, projection and hotel grants -/

section
variable [Scale]

/-- Spacetime and compact body through a period. -/
structure Room where
  time : Set 𝓡
  W : Set AsymptoticVector3
  core : Set AsymptoticVector3

namespace Room
variable (r : Room)

abbrev S := r.time ×ˢ r.W
abbrev K := r.time ×ˢ r.core

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev clock := RP.D.clock.restrict r.time
abbrev page (Z : ℝ) : Emulsion := ⟨r.W, r.clock, fun _ => Z⟩
abbrev book (Z : ℝ) := (r.page Z).L

abbrev spotCost := rate 352

/-- Leray projection through all offsets. -/
abbrev lamp (Y n : Film) : Film :=
  fun σ => light r.S (Y σ) (n σ)

/-- Aperture-preserving on inputs with the room's required localization. -/
abbrev Develops [RP.BannerID] (Z : ℝ) (P : Film → Film) : Prop :=
  ∀ ⦃n⦄, Fresh RP.banner (r.book Z) n → (∀ σ, MovingDomain.Inside r.S r.K (n σ)) →
    Fresh RP.banner (r.book Z) (P n)

/-- Geometry and rulings to price a motion through all offsets
and do linearized work about it, e.g. project charges. -/
structure Ready [RP.BannerID] [Return.Baseline] (Y : Film) (χ : 𝓡 → 𝓡) (Z : ℝ) :
    Prop where
  dial : RP.D.OK
  record : Recording RP.banner (r.page Z)
  ord : r.time.OrdConnected
  duration (s t) : s ∈ r.time → t ∈ r.time → ‖s - t‖ ≤ 1

  open_time : OpenRep r.time
  open_W : OpenRep r.W
  inset : MovingDomain.Inset r.W r.core
  open_side : IsOpen (r.W \ r.core)
  outside : IsOpen (r.S \ r.K)
  inlage : MovingDomain.Inlage r.time r.S r.K

  fresh : Fresh RP.banner (r.book Z) Y
  move (σ) : MovingDomain.Move r.S (Y σ)
  vortex (σ) : MovingDomain.Inside r.S r.K (MovingDomain.curlY (Y σ) (MovingDomain.dot (Y σ)))

  spot (σ) : Spot r.clock r.S r.K (Y σ) spotCost
  safe (σ) : ∀ q ∈ r.S, Safe q.1 (Y σ q)
  shutter : Shutter RP.D r.time χ (rate 300)

  project : r.Develops Z (r.lamp Y)

/-- No loss even at a single width. -/
def Keeps (Y : Vec) (T : (AsymptoticVector3 → AsymptoticVector3) →
    AsymptoticVector3 → AsymptoticVector3 := NearlyInternal.cLeray) : Prop :=
  ∀ ⦃n⦄, RegularOn n r.S → MovingDomain.Inside r.S r.K n →
    ∀ t ∈ r.time, ∀ w ∈ RP.D.width t, ∀ A, 0 ≤ A →
      (∀ x ∈ r.W, Fare (fun s => n (t + s * w, x)) A) →
      (∀ x ∈ r.W, Fare (fun s => MovingDomain.pullOp T r.S Y n (t + s * w, x)) A)

/-- Uniform through-width projection estimate. -/
def Trusted [RP.BannerID] (Y : Film) (Z : ℝ) : Prop :=
  ∀ ⦃n⦄, Fresh RP.banner (r.book Z) n → (∀ σ, MovingDomain.Inside r.S r.K (n σ)) →
    ∀ σ A, 0 ≤ A → MovingDomain.Timely (r.book Z) (n σ) A →
      MovingDomain.Timely (r.book Z) (r.lamp Y n σ) A

end Room

lemma vertical_regular {p : AsymptoticVector3 → 𝓡} (a : Regular p) : Regular (vertical p) :=
  a.smul (.const _)

lemma rub_source {r : Room} {Y η : Vec} {p : AsymptoticVector3 → 𝓡}
    (m : MovingDomain.Move r.S Y)
      (v : MovingDomain.Inside r.S r.K (MovingDomain.curlY Y (MovingDomain.dot Y)))
    (a : RegularOn η r.S) (b : Regular p) (i : Function.support p ⊆ r.core) :
    Source r.S r.K (rub Y η (vertical p)) where
  reg := Dynamics.reg m a ((vertical_regular b).comp (by fun_prop) (mapsTo_univ ..))
  inside := MovingDomain.inside_iff.mpr fun q hq hk => by
    have e : p q.2 = 0 := not_not.mp fun ne => hk ⟨hq.1, i ne⟩
    rw [rub, MovingDomain.swirlDrive, v.eq_zero hq hk,
      map_zero, MovingDomain.worldForm, vertical, e, zero_smul,
      Matrix.mulVec_zero, zero_add]

variable [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Material.Farm]

abbrev lodge : Room := ⟨J, yard 8, yard 7⟩

variable [BufferedCylinder.Signal] [Return.Baseline] [LaunchLabels.Address]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID]

/-- Strip prices through free offsets. -/
class Hotel : Prop where
  ready {Z} : slim ≤ Z → lodge.Ready incumbent.Y Signal.shutter Z
  keeps (σ) : lodge.Keeps (incumbent.Y σ)
  frame : Fresh RP.banner journal (fun σ => MovingDomain.frame (incumbent.Y σ))
  rate : Fresh RP.banner journal (fun σ => MovingDomain.frame (MovingDomain.dot (incumbent.Y σ)))

end

/-!
## Kernel grants for studio work

On rectangular workspaces, with placements satisfying the aperture
and temporal slit conditions. Volume needn't be preserved (we
push as density); we require valuation-unit Jacobian determinant.
-/

section
variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [RP.BannerID]

namespace Room

variable (r : Room)

structure Studio (Y : Film) (Z : ℝ) : Prop where
  record : Recording RP.banner (r.page Z)
  fresh : Fresh RP.banner (r.book Z) Y
  travel (σ) : MovingDomain.Travel r.S (Y σ)
  bound (σ) : ∀ p ∈ r.S, ‖Y σ p‖ ≤ 1
  vol (σ) : ∀ p ∈ r.S, ‖(MovingDomain.frame (Y σ) p).det‖ = 1
  pairs (σ) : ∀ t ∈ r.time, ∀ x ∈ r.W, ∀ y ∈ r.W, ∀ w ∈ RP.D.width t,
    MovingDomain.Keel (fun s => Y σ (t + s * w, x) - Y σ (t + s * w, y))
  rigorous : ∀ t ∈ r.time, Rigged RP.banner r.W Z (still Y t)

/-- Projection prices and regularity. -/
structure Developer (Y : Film) (Z : ℝ) (T : (AsymptoticVector3 → AsymptoticVector3) →
    AsymptoticVector3 → AsymptoticVector3) : Prop where
  fare (σ) : r.Keeps (Y σ) T
  pull : r.Develops Z (fun n σ => MovingDomain.pullOp T r.S (Y σ) (n σ))

end Room

end

/-! ## Bookings on the incumbent's day -/

section
variable [Scale] [Params] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Material.Farm] [RP.BannerID]

/-- Journal with vertical rate allowing full aperture calculus. -/
def album : Emulsion := ⟨lodge.W, lodge.clock, fun t => waxX * depthProfile t ^ 3⟩

variable [Return.Baseline]
  [Playbill.FinalID] [CoupledStages.StageGeometry]

/-- Some bookings to ease moving on the stage. -/
class Booking : Prop where
  one (t) : 1 ≤ depthProfile t
  top (t) : depthProfile t ≤ carat 0.29
  same {t s} : t ∈ J → RP.D.clock.same t s → depthProfile s = depthProfile t
  mount : depthProfile t1.launch = carat 0.29
  anti : Antitone depthProfile
  albumOK : Recording RP.banner album
  position : Fresh RP.banner album.L incumbent.Y
  width {Z} : waxX ≤ Z → Eyepiece RP.banner (yard 8) Z

  studio {Z} : slim ≤ Z → lodge.Studio incumbent.Y Z
  spot {Y} : MovingDomain.Travel lodge.S Y →
    Hourly (MovingDomain.dot Y) (fun _ => Room.spotCost) →
    Spot lodge.clock lodge.S lodge.K Y Room.spotCost

end

/-!
## Spill with launch choice

Whole-day unmodulated spill with flexible (high) vertical rate.
For use as an inverse for the tangent of the zero modulation problem,
not a claim about directly lifting general stresses through clearance.
-/

section

variable [Scale] [Params] [Material.Farm] [RP.BannerID]

/-- Launch allowance for the spill: an axial potential at
ticket aperture, with a strict inner support condition.
Upgrades to a `Coin` at the same price, given bookings. -/
def Note (p : Mint) (A : ℝ) : Prop :=
  (∀ σ x, ‖p σ x‖ ≤ A) ∧ Good RP.banner (yard 8) waxX p ∧
  ∀ σ, MovingDomain.Inside univ (yard 6.28) (p σ)

theorem Note.core {p : Mint} {A} (h : Note p A) (σ) : Function.support (p σ) ⊆ yard 6.28 :=
  (h.2.2 σ).support
end

section

variable [Scale] [Params] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Material.Farm]
  [BufferedCylinder.Signal] [Return.Baseline] [LaunchLabels.Address]
  [Playbill.FinalID] [CoupledStages.StageGeometry] [RP.BannerID]

abbrev drip := (rate 488.5)⁻¹
abbrev pour := rate 489.5

abbrev Bud := Pitch → AsymptoticVector3 → AsymptoticVector3

/-- Input to linear spill, unit price. -/
structure Tap (Z : ℝ) (f : Film) (m : Bud) (q : Pack) : Prop where
  tall : slim ≤ Z
  force : Fresh RP.banner (lodge.book Z) f
  inside (σ) : MovingDomain.Inside lodge.S lodge.K (f σ)
  price (σ) : Hourly (f σ) (fun t => drip / depthProfile t ^ 2)
  good : Good RP.banner lodge.W Z m
  inset (σ) : MovingDomain.Inside lodge.W lodge.core (m σ)
  size (σ) : ∀ x ∈ lodge.W, ‖m σ x‖ ≤ drip / depthProfile t1.launch ^ 2
  fee : Fee RP.D q Tier.P.repin 1 1

def greedy (Y : Vec) (x : Pack) (q : ST) := x.incident q.1 (Y q)

/-- Lift with axial launch adjustment. -/
structure Poured (Z : ℝ) (f : Film) (m : Bud) (q : Pack)
    (v : Film) (π : Mint) (x : Pack) : Prop where
  fresh : Fresh RP.banner (lodge.book Z) v
  price (σ) : Hourly (v σ) (fun t => pour / depthProfile t)
  note : Note π pour
  change (σ) :
    let Y := incumbent.Y σ
    MovingDomain.Delta lodge.S lodge.K Y (v σ) (greedy Y x) (f σ) ∧
      MovingDomain.Starts lodge.S Y (v σ) t1.launch
        (fun y => (MovingDomain.frame Y (t1.launch, y))ᵀ *ᵥ m σ y + vertical (π σ) y)
  repin : x.r = q.r
  fee : Fee RP.D x Tier.P.repin pour Tier.P.diagnose
  redeem : Redeems RP.D x (emit (RP.fade (incumbent.Y 0) (v 0)) + q.bill)

class Spigot : Prop where
  spill {Z f m q} : Tap Z f m q → ∃ v π x, Poured Z f m q v π x

end

/-! ### Billing rules -/

section
variable [Scale] [Params]

theorem greedy_smul [VJet.ColFunctions] (Y : Vec) (a : 𝓡) (q : Pack) :
    greedy Y (a • q) = a • greedy Y q := by
  funext y
  rw [greedy, Pack.incident_smul]
  rfl

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [BufferedCylinder.Signal]
variable {Y v v' h h' : Vec}

lemma Generates.fade {f n} (g : Generates lodge.S lodge.K Y v h f n) :
    RP.fade Y v = expose .leray lodge.S Y n Signal.shutter := by
  funext t y
  rw [RP.fade, g.glow]
  rfl

variable [NearlyInternal.ColKernelTheory]

lemma visible_bill (d : MovingDomain.Current lodge.S lodge.K Y v h) : Visible (RP.fade Y v) :=
  .of_regular fun t _ => (RegularOn.const _).smul (d.velocity t).regular_glow

variable [Return.Baseline] [HarmFrame]

lemma bill_smul (d : MovingDomain.Current lodge.S lodge.K Y v h) (a : 𝓡) :
    emit (RP.fade Y (a • v)) = a • emit (RP.fade Y v) := by
  rw [← emit_smul (visible_bill d)]
  apply congrArg
  funext t y
  change _ • MovingDomain.glow _ _ (fun m => a • v m) (t, y) = _
  rw [d.glow_smul (fun _ => a), smul_comm]
  rfl

lemma bill_add (d : MovingDomain.Current lodge.S lodge.K Y v h)
    (d' : MovingDomain.Current lodge.S lodge.K Y v' h') :
    emit (RP.fade Y (v + v')) = emit (RP.fade Y v) + emit (RP.fade Y v') := by
  rw [← emit_add (visible_bill d) (visible_bill d')]
  apply congrArg
  funext t y
  change _ • MovingDomain.glow _ _ (fun m => v m + v' m) (t, y) = _
  rw [d.glow_add d', Pi.add_apply, smul_add]
  rfl

end

/-! ## Through-time prices -/

section Temporal

variable [Scale] {E : Type} {E₀ : ℕ → Type} [Model E E₀]
  [NormedAddCommGroup E] [NormedSpace 𝓡 E]

namespace Appraised

variable {f g : ST → E} {a b : 𝓡 → ℝ} {c : MovingDomain.Clock} {W : Set AsymptoticVector3}

theorem mono (hf : Appraised c W f a) (h : ∀ t ∈ c.dom, a t ≤ b t) :
    Appraised c W f b :=
  fun t ht x hx w hw => (hf t ht x hx w hw).mono (h t ht)

theorem bound (hf : Appraised c W f a) (hc : c.OK)
    {t} (ht : t ∈ c.dom) {x} (hx : x ∈ W) : ‖f (t, x)‖ ≤ a t := by
  simpa using (hf t ht x hx 0 (hc.zero ht)).bound MovingDomain.zero_mem_slit

variable [ModelVectorSpace E E₀]

theorem add (hf : Appraised c W f a) (hg : Appraised c W g a) :
    Appraised c W (f + g) a :=
  fun t ht x hx w hw => (hf t ht x hx w hw).add_same (hg t ht x hx w hw)

theorem of_approx [FiniteDimensional 𝓡 E] (hc : c.OK)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ g, Appraised c W g a ∧ ∀ p ∈ c.dom ×ˢ W, ‖f p - g p‖ ≤ ε) :
    Appraised c W f a := by
  intro t ht x hx w hw
  refine LineExtensionBound.of_approx fun ε he => ?_
  obtain ⟨g, hg, he'⟩ := ha ε he
  exact ⟨_, (hg t ht x hx w hw).mono (le_add_of_nonneg_right he.le),
    fun _ hs => he' _ ⟨hc.mem ht (hc.same_slit ht hw hs), hx⟩⟩

end Appraised

end Temporal

/-!
## From banner-width launches

Take sections of a static launch; these are good on the
workspace. With crisp support and value prices, we can
continue by zero to get even a note.
-/

variable [Scale]

section Coins

variable [Params] [Material.Farm] {b : Schedule}

theorem Warrant.good_of_nice [HarmonicTransfer.FarApart] (hw : Warrant b)
    {f} (hn : b.Nice f) (hg : b.Gated f) :
    Good b (yard 8) waxX (fun σ => b.slice σ f) := by
  rw [← hw.width]
  constructor
  · rw [seat_slice]
    exact (Banner.tagSlice_iff_gated hn).mpr hg
  · rw [seat_slice]
    refine (hn.filed hw.ok).restrict ⟨subset_rfl, ?_⟩
    rintro z _ v ⟨⟨hx, hz⟩, he⟩
    show ‖b.cap v‖ < 1
    rw [Banner.cap, Prod.norm_def]
    refine max_lt ((pi_norm_lt_iff one_pos).mpr ?_) ((pi_norm_lt_iff one_pos).mpr ?_)
    · intro j
      change ‖b.dx j * v.1 j‖ < 1
      rw [norm_mul, hw.cap]
      split
      · subst j
        exact (lt_inv_mul_iff₀ (Real.exp_pos _)).mp (hz.trans_le (by tfast))
      · rw [← lt_inv_mul_iff₀ (Real.exp_pos _), mul_one]
        exact (norm_le_pi_norm ..).trans_lt hx
    · intro k
      change ‖b.da k * v.2 k‖ < 1
      rw [norm_mul, hw.yaw, ← lt_inv_mul_iff₀ (Real.exp_pos _), mul_one]
      exact (norm_le_pi_norm ..).trans_lt he

variable [RP.BannerID]

theorem Warrant.note_of_nice [HarmonicTransfer.FarApart] (hw : Warrant RP.banner)
    {f} (hn : RP.banner.Nice f) (hg : RP.banner.Gated f)
    (hi : ∀ z ∈ RP.banner.S, f z ≠ 0 → z.1 ∈ yard 6.28)
    {A} (ha : 0 ≤ A) (hb : ∀ z ∈ RP.banner.S, ‖f z‖ ≤ A) :
    ∃ m, Note m A ∧ ∀ σ, EqOn (m σ) (RP.banner.slice σ f) (yard 8) := by
  let m : Mint := fun σ => (yard 8).indicator (RP.banner.slice σ f)
  have mem {x} (hx : x ∈ yard 8) (θ) : (x, θ) ∈ RP.banner.S :=
    ⟨hw.width.ge hx, trivial⟩
  have inside (σ) : MovingDomain.Inside (yard 8) (yard 6.28) (RP.banner.slice σ f) :=
    fun _ hx => hi _ (mem hx _)
  have eq (σ) : EqOn (m σ) (RP.banner.slice σ f) (yard 8) := fun _ hx => indicator_of_mem hx _
  refine ⟨m, ⟨fun σ x => ?_, (hw.good_of_nice hn hg).congr eq,
    fun σ => (inside σ).indicator⟩, eq⟩
  by_cases hx : x ∈ yard 8
  · rw [eq σ hx]
    exact hb _ (mem hx _)
  · simpa only [m, indicator_of_notMem hx, norm_zero] using ha

end Coins

/-! ## Physical fields through aperture angles

Differential closure given the recording rules.
-/

variable [Params] {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
  {b : Banner I J} {e : Emulsion}

namespace Fresh

variable {Y f : Reel I AsymptoticVector3}

theorem motion_frame (hf : Fresh b e.L f) (h : Recording b e) :
    Fresh b e.L (fun σ => MovingDomain.frame (f σ)) := by
  have hr := h.book.rules hf
  exact frame_fresh h.ledger.open_dom hr.reg hr.cd

omit [Params] in
theorem mat_inv {L} {F : Reel I AsymptoticMatrix3} (hf : Fresh b L F)
    (hd : ∀ σ, ∀ p ∈ L.dom, (F σ p).det = 1) :
    Fresh b L (fun σ p => (F σ p)⁻¹) := by
  have ha : Fresh b L (fun σ p => (F σ p).adjugate) := by spool [hf]
  exact ha.congr fun σ p hp => by simp [Matrix.inv_def, hd σ p hp]

variable (inv : Fresh b e.L (fun σ p => (MovingDomain.frame (Y σ) p)⁻¹))
include inv

theorem motion_jac (hf : Fresh b e.L f) (h : Recording b e) :
    Fresh b e.L (fun σ => MovingDomain.jacY (Y σ) (f σ)) := by
  unfold MovingDomain.jacY
  spool [hf.motion_frame h, inv]

theorem motion_curl (hf : Fresh b e.L f) (h : Recording b e) :
    Fresh b e.L (fun σ => MovingDomain.curlY (Y σ) (f σ)) := by
  unfold MovingDomain.curlY axial
  spool [motion_jac inv hf h]

theorem motion_sdiv {g : Reel I AsymptoticMatrix3} (hg : Fresh b e.L g) (h : Recording b e) :
    Fresh b e.L (fun σ => MovingDomain.sdivY (Y σ) (g σ)) := by
  have row (i) : Fresh b e.L (fun σ p => g σ p i) := by spool [hg]
  unfold MovingDomain.sdivY MovingDomain.divY
  spool [fun i => motion_jac inv (row i) h]

end Fresh

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes
