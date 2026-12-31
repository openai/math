module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Script
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Master.PhasesForKStage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PolarPhaseSchedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.ColumnSchedule


open OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open Orr
open Cadence
open Material
open scoped Matrix Matrix.Norms.Elementwise

/-! ## Room and land

The shore of an island must contain all its active apertures.
For beacon lanes, only a part of the shore marked by a station
cutoff will ever be used.
For sale we also give a region of labels ("land") on which to ask
for stamps; it has room around the location of the target.
-/

class Badge where
  chiP : AsymptoticVector3 → 𝓡
  chiQ : AsymptoticVector3 → 𝓡

export Badge (chiP chiQ)

class Badged [Params] [Farm] [Badge] : Prop where
  stationP : Beacon.Station 6.22 chiP
  stationQ : Beacon.Station 6.43 chiQ

omit [Scale] in
theorem reserveBadge : WStep (Beacon.API) (Badge : Badged) := by
  filter_upwards with p
  intros
  obtain ⟨v, hv⟩ := Beacon.API.reserve 6.22 ⟨by norm_num, by norm_num⟩
  obtain ⟨w, hw⟩ := Beacon.API.reserve 6.43 ⟨by norm_num, by norm_num⟩
  let b : Badge := ⟨v, w⟩
  exact ⟨b, hv, hw⟩

/-- Beacon neighborhood, cutoff ≥ 1/4 in the valuation-thick sense. -/
def bright (χ : AsymptoticVector3 → 𝓡) : Set AsymptoticVector3 :=
  {x | 0.25 ≤ χ x ∨ ‖χ x - 0.25‖ < 1}

/-- Beacon mask factor, used through level 64. Positive only if χ > 0.3; full at χ ≥ 0.6. -/
def light (s : ℕ) (χ : 𝓡) :=
  hem s (4 * (0.5 - χ))

def shoreI [Farm] := yard 6.23 \ yard 6.21
def shoreO [Farm] := yard 6.16
def landI [Badge] := bright chiP
def landO [Farm] := yard 6.129

def roomI [Badge] (s : ℕ) (x : AsymptoticVector3) :=
  light s (chiP x)

def roomO [Farm] (s : ℕ) (x : AsymptoticVector3) :=
  hem s (50 * (Farm.garden.mark x - 6.132))

/-- Q ordinary lanes 0–2, beacon 3–5. -/
abbrev ord (i : Fin 3) : Fin 6 := Fin.castAdd 3 i
abbrev cyan (i : Fin 3) : Fin 6 := Fin.natAdd 3 i

/-- Data indexed by lanes. -/
def both {M : Type*} (f g : Fin 3 → M) : Fin 6 → M :=
  @Fin.addCases 3 3 (fun _ => M) f g

def station : Fin 6 → FinalInsertion.Station :=
  both .ordinary .beacon

section
variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] [Farm] [Badge] [FinalInsertion.Collars]

def shoreQ := yard 6.7 ∩ ⋃ i, (station i).U

def landQ (i : Fin 6) :=
  (station i).U ∩ both (fun _ => univ) (fun _ => bright chiQ) i

def roomQ (i : Fin 6) (s : ℕ) (x : AsymptoticVector3) :=
  light s ((station i).collar x) *
    both (fun _ => hem s (8 * (Farm.garden.mark x - 6.45)))
      (fun _ => light s (chiQ x)) i

end

/-! ## Clock conventions -/

variable [p : Params]

/-- P O frame for leg i. Clearance frames use the first two. -/
def frameO (i : Fin 3) := PolarPhase.P.frame (-i.val)

/-- P I frame. -/
abbrev frameI := PolarPhase.P.frame 0

def ray (i : Fin 6) : AsymptoticVector3 := inj2 (station i).e

def frameQ (i : Fin 6) : GramTriple :=
  let X := ray i
  ((X + ShearAmplifier.α • asymptoticUnitVec 2, asymptoticUnitVec 2), O2.spin X)

def lag : 𝓡 := clogN⁻¹

/-- P reference length. -/
abbrev bulbI : 𝓡 := Slot.rStar

/-- Q reference length.
In particular the normalization for beacon stations. -/
def bulbQ [Farm] (i : Fin 6) (x : AsymptoticVector3) :=
  clen (Beacon.frame 1 x *ᵥ (frameQ i).d)

/-- Clock list of a beacon billed during a window. -/
def air (freq : 𝓡) (len : AsymptoticVector3 → 𝓡) (height : 𝓡) : Song AsymptoticVector3 where
  a := Slot.phi 0.001
  b := Slot.phi 0.40
  l x := freq / len x
  κ := lag
  w := freq⁻¹
  h := height

def airI (height : 𝓡) :=
  air (cpowN (p.B 353)) (fun _ => bulbI) height
def airQ [Farm] (i : Fin 6) :=
  air (cpowN (1.09 * p.B 700)) (bulbQ i) StressInverse.Tier.K.tall

/-- Ordinary P list. -/
def flowO (a b : 𝓡) : Scroll where
  a := a
  b := b
  delay := cpowN (-p.B 346)
  reach := cpowN (p.B 339)
  l := cpowN (p.B 347)

/-- Ordinary Q list. -/
def flowQ (a b : 𝓡) : Scroll where
  a := a
  b := b
  delay := cpowN (-p.B 552)
  reach := cpowN (p.B 513.5)
  l := cpowN (1.075 * p.B 700)

/-! ## Slope grids and envelopes -/

def meshP : Mesh where
  J := cceil (cpowN (2.24 * p.B 360))
  step := PolarPhase.P.Δ

def meshQ : Mesh where
  J := cceil (cpowN (0.85 * p.B 800))
  step := FinalInsertion.Master.delta

/-- P envelope centered at zero. -/
def widthP := cpowN (2.2 * p.B 360)

/-- Q signed width about the anchor peak of a beat. -/
def widthQ (L : 𝓡) := L * cpowN (p.B 514)

def εP := cpowN (-4 * p.B 362.1)
def εQ := cpowN (-p.B 807)

/-! ## Scores -/

def scoreP {n} (rinse : Bool) (room : ℕ → AsymptoticVector3 → 𝓡)
    (bin : Fin n → Fin 3) (top : 𝓡) (rate : 𝓡 → 𝓡) : Script n where
  rinse := rinse
  room := room
  lane i := {
    room := room
    top := top
    rate := fun b _ => rate b
    peak := fun _ _ => 0
    width := fun _ _ => widthP
    bin := bin i }
  α := PolarPhase.P.α
  factor := PolarPhase.P.α⁻¹
  mesh := meshP
  ε := εP

def scoreI [Badge] : Script 1 :=
  scoreP false roomI (fun _ => 0) 2
    (((airI 0).atLabel 0).beats.rate)

def scoreO [Farm] : Script 3 :=
  let c := (flowO 0 0).beats
  scoreP true roomO id c.last c.rate

def topQ (i : Fin 6) : 𝓡 :=
  both (fun _ => (flowQ 0 0).beats.last) (fun _ => 2) i

def rateQ [Farm] (i : Fin 6) (b : 𝓡) (x : AsymptoticVector3) :=
  both (fun _ => (flowQ 0 0).beats.rate b)
    (fun _ => ((airQ i).atLabel x).beats.rate b) i

/-- Anchor time from the ordinary / beacon prescription. -/
def anchorQ (a : 𝓡) :=
  both (fun _ => a) (fun _ => Slot.phi 0.001)

/-- Q score. A peak field is needed as a function of slot lane, beat, label. -/
def scoreQ [Farm] [Badge] [FinalInsertion.Collars]
    (peak : Fin 6 → 𝓡 → AsymptoticVector3 → 𝓡) : Script 6 where
  rinse := false
  room := fun _ _ => 1
  lane i := {
    room := roomQ i
    top := topQ i
    rate := rateQ i
    peak := peak i
    width := fun b x => widthQ (rateQ i b x)
    bin := 0 }
  α := ShearAmplifier.α
  factor := -1
  mesh := meshQ
  ε := εQ

/-- Peak field for given seats. -/
def peakQ [Farm] (a : 𝓡) (seat : Fin 6 → AsymptoticVector3 → Seat)
    (i : Fin 6) (b : 𝓡) (x : AsymptoticVector3) :=
  (seat i x).peak (rateQ i b x) (anchorQ a i)

/-! ## Angle spellings -/

open PolarPhase

def angI : Angles KP 1 where
  one := .main 0
  two := .main 0
  clkTick := .main 0
  probeTick := .main 1
  clock _ := P.mode 0 0 0
  probe _ j := P.mode 1 j 0

def angO : Angles KP 3 where
  one := .main 2
  two := .main 3
  clkTick := .main 4
  probeTick := .main 5
  clock i := P.mode 4 0 (-i.val)
  probe i j := P.mode 5 j (-i.val)

/-- Also render on the joint roster. -/
def pad {n} (a : Angles KP n) : Angles PolarPhase.K n where
  one := .inr a.one
  two := .inr a.two
  clkTick := .inr a.clkTick
  probeTick := .inr a.probeTick
  clock i := Sum.elim 0 (a.clock i)
  probe i j := Sum.elim 0 (a.probe i j)

def angQ : Angles (Fin 19) 6 where
  one := 0
  two := 0
  clkTick := 0
  probeTick := 2
  clock _ := Pi.single 0 1
  probe _ j := Pi.single 2 1 + Pi.single 1 j

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes
