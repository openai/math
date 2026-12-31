module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Projection
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FourierSynthesis.Machine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Balance


open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.FinalInsertion.Gallery

open Analysis.AsymptoticField Set Cadence
open BufferedCylinder (Day)
open LaunchLabels (Address)
open Real (exp)
open scoped FastCol

@[expose] public section

variable [Scale]

abbrev Shape := XA → 𝓡

/-- Read with the K carrier inserted (at offset `β`). -/
def atPhase [Params] [Stage] (ψ : Shape) (β : Ang) (x : AsymptoticVector3) : 𝓡 :=
  ψ (x, Stage.reed.phase x + β)

variable [p : Params] [Room] [Stage] [Gates]
  [BufferedCylinder.Day] [Act] [Material.Farm]
variable [Address] [Marker]

abbrev disk := Address.disk

/-- Launch vorticity from a scalar potential. The potential may live in
the holes even where the vorticity is constrained to vanish. -/
def flux (ψ : Shape) (β : Ang) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ccurl univ (fun x => atPhase ψ β x • asymptoticUnitVec 2) x

/-- Script on the full phase domain (whole-space coordinates up to minting).
The disk bounds spatial support; `angle` bounds non-quiet support. -/
structure Script (ψ : Shape) : Prop where
  reg : Regular ψ
  jet (x) : JetBound (flag false).dirs ψ x (VR.bill 854)
  period (x θ i) : ψ (x, θ + Pi.single i 1) = ψ (x, θ)
  probe : Probe univ ψ (exp (p.B 854 - p.B 900 / 2))
  shelf {x θ} : ψ (x, θ) ≠ 0 → x ∈ disk ∧ x ∈ Azone ∪ Bzone
  quiet {x} : x ∉ angle → ∀ θ η, ψ (x, θ) = ψ (x, η)

/-- Stronger support for the letter itself than for nominal. -/
structure Letter (ψ : Shape) : Prop extends Script ψ where
  support {x θ} : ψ (x, θ) ≠ 0 → x ∈ angle

/-- On nominal K. -/
class Scripted [Nominal] : Prop where
  writes : Script Nominal.picture.potential
  flux {β x} : flux Nominal.picture.potential β x ≠ 0 → x ∈ ink

section
open ReturnCalibration

/-- Any admissible tiny final pulse provides an actuator letter. -/
class Writes : Prop where
  fire {m} : Pulse m → Letter (spark m)
  tiny {m} : Pulse m → ∀ x, ‖spark m x‖ ≤ exp (p.B 850 - p.B 900 / 2)

variable [Coupon] [Surveys]

/-- Calibration columns are letters at the calibration price. -/
class Quotes : Prop where
  bid (c) : Letter (letter c)

end

/-!
## The register

Use for the nominal, calibration, and actuator calls. Throughout
the full mint disk. In particular `Script` support doesn't impose
an artificial cutoff on the potential in the holes.
-/

open FourierSynthesis
variable [StableCascade.Width]

/-- Minting function on launches (defined on all shapes for convenience).
Also returns the split potential. -/
class Register where
  encode : Shape → Slots zlen
  split : Shape → AsymptoticVector3 → 𝓡

variable [Register]

open Register

/-- Encoding is faint (much smaller than 1), linear where tested, and
preserves near-internal families. -/
class Issuable : Prop where
  faint {ψ} : Script ψ → ‖encode ψ‖ ≤ (VR.bill 856)⁻¹
  linear {ψ φ} : Script ψ → Script φ → ∀ (c d : 𝓡), Script (c • ψ + d • φ) →
    encode (c • ψ + d • φ) = c • encode ψ + d • encode φ
  family {X : Type} {X₀ : ℕ → Type} [Model X X₀] {s : Set X} {ψ : X → Shape} :
    (∀ x ∈ s, Script (ψ x)) →
    NearlyInternalOn (Function.uncurry ψ) (s ×ˢ univ) →
    NearlyInternalOn (fun x => encode (ψ x)) s

section
open ReturnCalibration

variable [Coupon] [Surveys] [Coins] [Nominal]

/-- Nominal and calibration launch parameters (in coin coordinates).
By script faintness these are issued with strict slack. -/
class Tender : Prop where
  ideal : Coins.ideal = Register.encode Nominal.picture.potential
  bid (c) : Coins.bid c = Register.encode (letter c)

end

open scoped Topology
open LayerGeneration

variable [Ticket] [Machine]

/-- Reading through the mint. Inside the disk up to ticket symmetries,
`split` reproduces the potential with the carrier at true phase. And
`split` itself is a reading of the issued layer. -/
structure Reading (ψ : Shape) : Prop where
  reg : Regular (split ψ)
  at_hat {x y} : x ∈ disk → Ticket.Same (Ticket.hat x) y →
    split ψ y = atPhase ψ 0 x
  away {y} : (¬ ∃ x ∈ disk, Ticket.Same (Ticket.hat x) y) →
    split ψ =ᶠ[𝓝 y] 0
  rep {Z} : Represents Z (encode ψ) → ∀ {Y y}, VRep Y y →
    Represents (fun i => VortexLayer.profile (Machine.spectrum i) (Machine.target i (Z i)) (Y i))
      (split ψ y)

class Readable : Prop where
  read {ψ} : Script ψ → Reading ψ

end

/-!
## Silencing outside the angle mask

The K placements and voice potentials carry gate constraints.
In the chamber's off-mask region we can use *every* single-angle
shift, hence full quiet. In particular voice potentials vanish there.
-/

open NonlinearStack

section
variable [Scale] [p : Params]

public theorem margin_closed {U : Set AsymptoticVector3} (m : Margin U) : IsClosed U := by
  refine (clopen_of_stable
    (lt_min (Real.exp_pos (-p.B 281)) (Real.exp_pos (-p.B 810.4))) ?_).isClosed
  intro x y h k
  obtain ⟨a, b⟩ := le_min_iff.mp k.le
  exact m.nearby h a ((norm_le_pi_norm (y - x) 2).trans b)

end

section
variable [Scale]

lemma mean_const (f : Shape) (x θ) (h : ∀ a, f (x, a) = f (x, θ))
    (l : List (Fin 19)) (η) :
    l.foldr Banner.avgOne f (x, η) = f (x, θ) := by
  induction l generalizing η with
  | nil => exact h η
  | cons k l ih =>
    rw [List.foldr_cons, Banner.avgOne]
    have e (t : 𝓡) : (x, η) + t • Banner.e k = (x, η + t • Pi.single k 1) :=
      Prod.ext (show x + t • 0 = _ by simp) rfl
    simp_rw [e, ih, intervalIntegral_const, sub_zero, one_smul]
end

section
wvariable QMandate PortMandate

section
omit [Params]

/-- Permit for any shift supported on one slot. -/
lemma permit {x} (hx : x ∈ Room.world.W) (off : x ∉ angle) (η : Ang) (i) (b : Ang)
    (hb : ∀ l, Master.slot l ≠ i → b l = 0) :
    (x, η) ∈ Gates.main i b := by
  by_contra miss
  rcases lt_or_ge i 2 with hi | hi
  · obtain ⟨y, z⟩ := QMandate.occupy i hi (x, η) hx _ hb miss
    exact off ⟨y, .inr z⟩
  · obtain ⟨y, z⟩ := PortMandate.occupy i hi (x, η) hx _ hb miss
    exact off ⟨y, .inl z⟩

lemma silent {x} (hx : x ∈ Room.world.W) (off : x ∉ angle)
    {α : Type} (f : Ang → α)
    (gate : ∀ η i b, (x, η) ∈ Gates.main i b → f (η + b) = f η)
    (θ φ) : f θ = f φ := by
  have p : Function.Periodic f (θ - φ) := by
    refine Pi.single_induction (Function.Periodic f) (θ - φ)
      (fun a => congrArg f (add_zero a)) (fun _ _ => Function.Periodic.add_period)
      (fun k _ η => gate η (Master.slot k) _ (permit hx off η _ _ ?_))
    exact fun l hl => Pi.single_eq_of_ne (mt (congrArg Master.slot) hl) _
  simpa only [add_sub_cancel] using p φ
end

wvariable Stage

public theorem voice_off {i} {f : Shape} (v : (flag false).Voice i f)
    {x} (hx : x ∈ Room.world.W) (off : x ∉ angle) (θ) :
    f (x, θ) = 0 := by
  have c := silent hx off (fun a => f (x, a)) fun η => v.gated (x, η) ⟨hx, trivial⟩
  exact (mean_const f x θ (fun a => c a θ) _ θ).symm.trans
    (v.mean (x, θ) ⟨hx, trivial⟩)
end

section
wvariable Location

theorem core_W : Room.core ⊆ Room.world.W := by
  rw [Location.core, Location.W]
  exact fun _ h => ⟨yard_mono (by norm_num) h.1.1, h.2⟩
end

section
wvariable BufferedCylinder.Hall Encore Stage Gates LaunchDepth.Cabinet
  ReferenceMotion.Plate.OnScreen BufferedCylinder.Day Act Material.Farm Address Room

public abbrev troupe (i : ℕ) := (extra i).stage (flag false)

public lemma arena_troupe {i} : VR.scope (stint i) arena ⊆ (troupe i).S :=
  fun _ h => ⟨h.1, arena_disk h.2.1, trivial⟩
end

section
wvariable Location QMandate PortMandate

/-- Angle-independent in the off-mask arena. -/
@[expose] public def Quietly (I : Set 𝓡) (Y : Pt → AsymptoticVector3) : Prop :=
  ∀ t ∈ I, ∀ x ∈ arena \ angle, ∀ θ η, Y (t, x, θ) = Y (t, x, η)

wvariable Stage LaunchDepth.Cabinet ReferenceMotion.Plate BufferedCylinder.Hall

section
wvariable ReferenceMotion.Plate.OnScreen

/-- Extra player placements (holds also on discs). -/
public theorem QuietWarm.leg {w : Warm} (h : w.Runs) (i) (hi : i ≤ nodeV) :
    Quietly (stint i) (w.player i).Y := by
  intro t ht x hx θ φ
  have e := h.earned hi
  by_cases c : x ∈ Room.core
  · exact silent (core_W c) hx.2 (fun a => (w.player i).Y (t, x, a))
      (e.playedY.gated _ ht x (core_W c)) θ φ
  · have q a := e.quiet (t, x, a) (arena_troupe ⟨ht, hx.1, trivial⟩) c
    exact (q θ).trans (q φ).symm
end

wvariable Handoff Return.Baseline Repinning.Base Cadence.Encore

public theorem QuietStation.still {p : Picture} (h : p.Shows) : Quietly span p.Y := by
  intro t ht x hx θ φ
  by_cases c : x ∈ Room.core
  · have tu : t ∈ Room.world.U := Location.U.symm ▸ ht
    exact silent (core_W c) hx.2 (fun a => p.Y (t, x, a))
      (fun a => h.gate (t, x, a) ⟨tu, core_W c, trivial⟩) θ φ
  · exact h.quiet (t, x, φ) ⟨ht, hx.1, trivial⟩ c θ

end
end PressureFeedback.FinalInsertion.Gallery

end

end OAI.MathematicalPhysics.NavierStokes
