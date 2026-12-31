module

public import OAI.Analysis.Harmonic.SolidHarmonic.VJet.NearlyInternalJet
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.AssemblyCoordinates
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.TraceAndProjections
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CommonClock


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.PortObservation

open Analysis.AsymptoticField Set HarmonicTransfer
open scoped FastCol FastVector

variable [Scale] [p : Params]

-- Definitionally aligned with Cleat units and operations:
-- rq = radius; readOut = send; readIn (Slot.center t) = receive t.
-- Restated partly to avoid importing that development, and to allow
-- mobile centres.
abbrev rq : 𝓡 := Rc / cpowN (p.S 1170)
abbrev cavity : Set (Hyper ℝ) := Ico 1 Age.last
abbrev pole (t : Hyper ℝ) := Slot.center t.col

abbrev PortJet := Col (VJet (p.K 1070))
abbrev Ribbon := MCad PortJet

abbrev PacketField := SolX.ModelField 1000200 (scalePower (p.S 218))

/-- A history of velocity reports. A `CapsuleExposure.Fax` payload yields this via
`SmTime.trace`. -/
abbrev Tape := MCad PacketField

/-- Exterior observation surface (raw slot coordinates). -/
def shell : Set AsymptoticVector3 := {x | ‖x‖ = ‖rq‖}

/-- Interior observation aperture (parent current coordinates). -/
def eye (c : AsymptoticVector3) : Set AsymptoticVector3 := {x | ‖x - c‖ ≤ ‖Nscl‖⁻¹ * ‖rq‖}

/-- Interior aperture reading from parent current velocity, before boost. -/
def readIn (c : AsymptoticVector3) (v : AsymptoticVector3 → AsymptoticVector3) : PortJet :=
  Nscl⁻¹ • VJet.cin (p.K 1070) (rq / Nscl) Slot.rStar (fun x => v (c + x))

def readOut (v : AsymptoticVector3 → AsymptoticVector3) : PortJet :=
  VJet.cout (p.K 1070) rq Rc v

/-- Inward reading contribution of instantaneous boost. -/
def bonus : PortJet := readIn 0 (fun _ => Slot.boost)

/-- Transfer of regular velocity jet along child placement. -/
def plunge (c : AsymptoticVector3) : PortJet →L[𝓡] PortJet :=
  VJet.cdown Nscl (Rc⁻¹ • c)

/-- Transfer of exterior velocity jet back out. -/
def rise (c : AsymptoticVector3) : PortJet →L[𝓡] PortJet :=
  VJet.cup Nscl (Rc⁻¹ • c)

def exterior (b : PacketField) := readOut (SolX.evalLift b)
def interior (c : AsymptoticVector3) (b : PacketField) := readIn c (SolX.evalLift b)

/-! Continuous linear history operators. Specified by instantaneous
values; existence of maps with these laws is part of the `Reads` proof
(in `Optics`). The `epsilon`s let users state conditions/results in
terms of these operations even before assuming `[Reads]`. -/

open Classical in
/-- Inward body contribution, cavity only. -/
def inside : Tape →L[𝓡] Ribbon :=
  epsilon fun L => ∀ b t, L b t = if t ∈ cavity then interior (pole t) (b t) else 0

/-- Outward body contribution. -/
def outside : Tape →L[𝓡] Ribbon :=
  Classical.epsilon fun L => ∀ b t, L b t = exterior (b t)

open Classical in
/-- Transfer of regular port to child slot. -/
def down : Ribbon →L[𝓡] Ribbon :=
  epsilon fun L => ∀ k t, L k t = if t ∈ cavity then plunge (pole t) (k t) else 0

open Classical in
/-- Transfer of singular port from child slot. -/
def up : Ribbon →L[𝓡] Ribbon :=
  epsilon fun L => ∀ j t, L j t = if t ∈ cavity then rise (pole t) (j t) else 0

/-- Singular velocity from the child port, in parent current coordinates. -/
def singular (c : AsymptoticVector3) (j : PortJet) (x : AsymptoticVector3) : AsymptoticVector3 :=
  Nscl • VJet.couter j ((Nscl / Rc) • (x - c))

/-- On nearly internal aperture data: linear read with sup-norm cost at most one. -/
structure Window (R : (AsymptoticVector3 → AsymptoticVector3) → PortJet)
    (s : Set AsymptoticVector3) : Prop where
  sub {u v} (hu : NearlyInternalOn u s) (hv : NearlyInternalOn v s) : R (u - v) = R u - R v
  norm_le {u} (hu : NearlyInternalOn u s) {d : ℝ} (h : ∀ x ∈ s, ‖u x‖ ≤ d) :
    ‖R u‖ ≤ d
  smul {u} (hu : NearlyInternalOn u s) (r : 𝓡) : R (r • u) = r • R u

/-- Evaluation laws for reference reads. -/
class Reads : Prop where
  pole_le {t} : t ∈ cavity → ‖pole t‖ ≤ 1
  inward (c) : Window (readIn c) (eye c)
  outward : Window readOut shell
  plunge_le {c} : ‖c‖ ≤ 1 → ‖plunge c‖ ≤ ‖Nscl‖⁻¹
  rise_le {c} : ‖c‖ ≤ 1 → ‖rise c‖ ≤ ‖Nscl‖⁻¹ ^ 2
  inward_regular (c) (k) : readIn c (Slot.regField k) = plunge c k
  outward_singular {c} (hc : ‖c‖ ≤ 1) (j) : readOut (singular c j) = rise c j
  ni_singular {c} (hc : ‖c‖ ≤ 1) (j) : NearlyInternalOn (singular c j) shell
  inside_at (b) {t} (ht : t ∈ cavity) : inside b t = interior (pole t) (b t)
  inside_zero (b) {t} (ht : t ∉ cavity) : inside b t = 0
  outside_at (b) (t) : outside b t = exterior (b t)
  down_at (k) {t} (ht : t ∈ cavity) : down k t = plunge (pole t) (k t)
  down_zero (k) {t} (ht : t ∉ cavity) : down k t = 0
  up_at (j) {t} (ht : t ∈ cavity) : up j t = rise (pole t) (j t)
  up_zero (j) {t} (ht : t ∉ cavity) : up j t = 0
  ni_inside : NearlyInternal inside
  ni_outside : NearlyInternal outside
  ni_down : NearlyInternal down
  ni_up : NearlyInternal up

/-! ## Consequences -/

namespace Window

variable {R s}

theorem add (w : Window R s) {u v} (hu : NearlyInternalOn u s) (hv : NearlyInternalOn v s) :
    R (u + v) = R u + R v :=
  sub_eq_iff_eq_add.mp
    ((w.sub (hu.add hv) hv).symm.trans (congrArg R (add_sub_cancel_right ..)))

theorem sub_le (w : Window R s) {u v} (hu : NearlyInternalOn u s) (hv : NearlyInternalOn v s) {d : ℝ}
    (h : ∀ x ∈ s, ‖u x - v x‖ ≤ d) : ‖R u - R v‖ ≤ d := by
  rw [← w.sub hu hv]
  exact w.norm_le (hu.sub hv) h

end Window

section
omit [Params]

theorem cavity_subset : cavity ⊆ Age.life := Ico_subset_Ico_left zero_le_one

theorem dn_mem {t} (ht : t ∈ Age.life) : Age.dn t ∈ cavity := (Age.good.dn_lifespan t).mpr ht

theorem child_mem {t} (ht : t ∈ cavity) : Age.up t ∈ Age.life := (Age.good.up_lifespan t).mpr ht

end

theorem ni_eval : NearlyInternal (fun p : PacketField × AsymptoticVector3 => SolX.evalLift p.1 p.2) :=
  SolX.evalLift_ni (by decide)

theorem ni_packet (b : PacketField) {s} : NearlyInternalOn (SolX.evalLift b) s :=
  ni_eval.after ((NearlyInternalOn.const b).prod .id)

theorem packet_bound (b : PacketField) (x) : ‖SolX.evalLift b x‖ ≤ ‖b‖ :=
  SolX.evalLift_bound (by decide) b x

theorem rq_pos : 0 < rq := div_pos Slot.Rc_pos (cpowN_pos _)

namespace Reads

variable [Reads] {t : Hyper ℝ}

theorem out_le {Y : Tape} {c : ℝ}
    (h : ∀ x ∈ shell, ‖SolX.evalLift (Y t) x‖ ≤ c) : ‖outside Y t‖ ≤ c := by
  rw [outside_at]
  exact outward.norm_le (ni_packet _) h

theorem out_congr {Y Z : Tape} (e : Y t = Z t) : outside Y t = outside Z t := by
  rw [outside_at, outside_at, e]

theorem out_norm_le (Y : Tape) (t) : ‖outside Y t‖ ≤ ‖Y t‖ :=
  out_le fun x _ => packet_bound _ x

theorem in_le {Y : Tape} {c : ℝ} (ht : t ∈ cavity)
    (h : ∀ x ∈ eye (pole t), ‖SolX.evalLift (Y t) x‖ ≤ c) : ‖inside Y t‖ ≤ c := by
  rw [inside_at Y ht]
  exact (inward _).norm_le (ni_packet _) h

theorem in_norm_le (Y : Tape) (ht : t ∈ cavity) : ‖inside Y t‖ ≤ ‖Y t‖ :=
  in_le ht fun x _ => packet_bound _ x

end Reads

end StableCascade.PortObservation

end

end OAI.MathematicalPhysics.NavierStokes
