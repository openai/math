module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Fast.Cache
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot.SpatialPortEstimates

/-! # Linearity: trim projections and port accounting

Through the slot, trim fields where they are read and include this trim
in the budgets. It gives honest pointwise bounds everywhere for the
diagnostic fields. Emission reads need care: they use test shells or
balls and are only conditionally linear, unlike incidence and request.

When assembling linear maps for previously defined functions, `copy`
is just a convenient way to specify the function and show it's the
intended one.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-! ## Trimming the station data -/

namespace PressureFeedback.Repinning

open Analysis.AsymptoticField HarmonicTransfer Ports Set
open scoped FastCol Fast

variable [Scale] [p : Params]

open TwoRegionControl Return

section
omit [Params]
variable {I : Set 𝓡} {D : 𝓡 → Set AsymptoticVector3} {b b' : Wind} {t : 𝓡} {y : AsymptoticVector3}

theorem trimWind_eq (ht : t ∈ I) (hy : y ∈ D t) : trimWind I D b t y = b t y := by
  rw [trimWind, indicator_of_mem ht, indicator_of_mem hy]

theorem trimWind_eq_zero (h : ¬(t ∈ I ∧ y ∈ D t)) : trimWind I D b t y = 0 := by
  unfold trimWind
  by_cases ht : t ∈ I
  · rw [indicator_of_mem ht, indicator_of_notMem (fun hy => h ⟨ht, hy⟩)]
  · rw [indicator_of_notMem ht]; rfl

theorem trimWind_congr (h : ∀ t ∈ I, EqOn (b t) (b' t) (D t)) :
    trimWind I D b = trimWind I D b' :=
  indicator_congr fun _ ht => indicator_congr (h _ ht)

variable (I D)

def restrictLinear {α M : Type} [AddCommMonoid M] [Module 𝓡 M] [TopologicalSpace M] (S : Set α) :
    (α → M) →L[𝓡] (α → M) where
  toFun := S.indicator
  map_add' := indicator_add S
  map_smul' := indicator_const_smul S
  cont := continuous_pi fun i => by
    by_cases hi : i ∈ S
    · simp only [indicator_of_mem hi]
      exact continuous_apply i
    · simp only [indicator_of_notMem hi]
      exact continuous_const

/-- Trimming as a linear map. -/
def clipper : Wind →L[𝓡] Wind :=
  .copy (restrictLinear I ∘L ContinuousLinearMap.piMap (fun t => restrictLinear (D t)))
    (trimWind I D) rfl

theorem trimWind_zero : trimWind I D 0 = 0 :=
  (clipper I D).map_zero

theorem trimWind_twice (x) : trimWind I D (trimWind I D x) = trimWind I D x :=
  trimWind_congr fun _ ht _ hy => trimWind_eq ht hy

end

def trimmer : Line →L[𝓡] Line := restrictLinear hours

private theorem twice (x : Line) :
    hours.indicator (hours.indicator x) = hours.indicator x := by
  rw [indicator_indicator, inter_self]

variable [Baseline]

namespace Clip

def trimmer : Clip →L[𝓡] Clip :=
  .copy (.prodMap (clipper swTime fun _ => swBall)
    (.prodMap (clipper parentTimes parentPad) (clipper childTimes childPad))) trim rfl

theorem trim_zero : trim 0 = 0 :=
  trimmer.map_zero

theorem trim_add (x y : Clip) : trim (x + y) = trim x + trim y :=
  trimmer.map_add x y

theorem trim_smul (a : 𝓡) (x : Clip) : trim (a • x) = a • trim x :=
  trimmer.map_smul a x

theorem trim_twice (x : Clip) : x.trim.trim = x.trim :=
  Prod.ext (trimWind_twice ..) (Prod.ext (trimWind_twice ..) (trimWind_twice ..))

end Clip

namespace Bill

def trimmer : Bill →L[𝓡] Bill :=
  .copy (.prodMap Repinning.trimmer (.prodMap Repinning.trimmer Clip.trimmer)) trim rfl

theorem trim_zero : trim 0 = 0 :=
  trimmer.map_zero

theorem trim_add (x y : Bill) : trim (x + y) = trim x + trim y :=
  trimmer.map_add x y

theorem trim_smul (a : 𝓡) (x : Bill) : trim (a • x) = a • trim x :=
  trimmer.map_smul a x

theorem trim_twice (x : Bill) : x.trim.trim = x.trim :=
  Prod.ext (twice x.1) (Prod.ext (twice x.2.1) (Clip.trim_twice x.2.2))

end Bill

end PressureFeedback.Repinning

/-! ## Linearity of port incidence and requests -/

namespace PressureFeedback

open Analysis.AsymptoticField HarmonicTransfer Slot Set
open scoped FastCol Repinning.Fast

variable [Scale] [p : Params]

namespace Ports

def childLinear : Line →L[𝓡] Line where
  toFun := child
  map_add' _ _ := funext fun t => by
    simp only [Pi.add_apply, child]
    split; exact rfl; exact (add_zero _).symm
  map_smul' _ _ := funext fun t => by
    simp only [Pi.smul_apply, child, RingHom.id_apply]
    split; exact rfl; exact (smul_zero _).symm
  cont := continuous_pi fun t => by
    unfold child
    by_cases h : 1 ≤ t
    · simp only [ite_eq_left h]; exact continuous_apply _
    · simp only [ite_eq_right h]; exact continuous_const

def inwardLinear : Line →L[𝓡] Line :=
  .copy (.pi fun s => down (phi s) ∘L ContinuousLinearMap.proj (phi s)) inward rfl

theorem inward_zero : inward 0 = 0 :=
  inwardLinear.map_zero

theorem inward_add (x y : Line) : inward (x + y) = inward x + inward y :=
  inwardLinear.map_add x y

def outwardLinear : Line →L[𝓡] Line :=
  .copy (ContinuousLinearMap.piMap upR ∘L childLinear) outward rfl

theorem outward_zero : outward 0 = 0 :=
  outwardLinear.map_zero

theorem outward_add (x y : Line) : outward (x + y) = outward x + outward y :=
  outwardLinear.map_add x y

omit [Params] in
def fieldApply {d : ℕ} (l : Col (VJet d) →ₗ[𝓡] (AsymptoticVector3 → AsymptoticVector3))
    (y : AsymptoticVector3) :
    Col (VJet d) →L[𝓡] AsymptoticVector3 :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj y).comp l)

variable [VJet.ColFunctions]

def regularLinear : Line →L[𝓡] TwoRegionControl.Wind :=
  .piMap fun _ => .pi (fieldApply regFieldLinear)

def exteriorLinear : Line →L[𝓡] TwoRegionControl.Wind :=
  .copy
    (ContinuousLinearMap.piMap (fun t => .pi (fieldApply (singFieldRLinear t))) ∘L childLinear)
    exterior rfl

theorem exterior_zero : exterior 0 = 0 :=
  exteriorLinear.map_zero

def incidentLinear : Line × Line →L[𝓡] TwoRegionControl.Wind :=
  .copy (regularLinear.coprod exteriorLinear) (Function.uncurry incident) rfl

theorem incident_add (h h' j j') : incident (h + h') (j + j') = incident h j + incident h' j' :=
  incidentLinear.map_add (h, j) (h', j')

end Ports

namespace Repinning
open Ports TwoRegionControl

theorem side_add (x y : Wind) : side (x + y) = side x + side y :=
  funext fun _ => funext fun _ => smul_add ..

theorem side_smul (a : 𝓡) (x : Wind) : side (a • x) = a • side x :=
  funext fun t => funext fun y => smul_comm rSide⁻¹ a (x t (ofSide y))

namespace Pack

variable (x y : Pack)

theorem r_zero : r 0 = 0 := rfl

theorem j_zero : j 0 = 0 := rfl
theorem j_add : j (x + y) = x.j + y.j := rfl

def projBill : Pack →L[𝓡] Bill := .snd ..

def projH : Pack →L[𝓡] Line :=
  ContinuousLinearMap.fst 𝓡 _ _ ∘L projBill

def projJ : Pack →L[𝓡] Line :=
  ContinuousLinearMap.fst 𝓡 _ _ ∘L ContinuousLinearMap.snd 𝓡 _ _ ∘L projBill

def effectiveLinear : Pack →L[𝓡] Line :=
  .copy (projH - ContinuousLinearMap.fst 𝓡 _ _) effective rfl

theorem effective_zero : effective 0 = 0 :=
  effectiveLinear.map_zero

theorem effective_add (x y : Pack) : effective (x + y) = effective x + effective y :=
  effectiveLinear.map_add x y

variable [VJet.ColFunctions]

def incidentLinear : Pack →L[𝓡] Wind :=
  .copy (Ports.incidentLinear ∘L effectiveLinear.prod projJ) incident rfl

theorem incident_zero : incident 0 = 0 :=
  incidentLinear.map_zero

theorem incident_add (x y : Pack) : incident (x + y) = incident x + incident y :=
  incidentLinear.map_add x y

theorem incident_smul (a : 𝓡) (x : Pack) : incident (a • x) = a • incident x :=
  incidentLinear.map_smul a x

variable [Base]

theorem ambient_add : ambient (x + y) = x.ambient + y.incident := by
  unfold ambient model J
  rw [effective_add, j_add, ← add_assoc, ← add_assoc, Ports.incident_add]
  rfl

theorem ambient_sub_ambient : x.ambient - y.ambient = incident (x - y) :=
  sub_eq_iff_eq_add'.mpr (by rw [← ambient_add, add_sub_cancel])

theorem ambient_eq : x.ambient = ambient 0 + x.incident := by
  rw [← ambient_add, zero_add]

end Pack

variable [VJet.ColFunctions]

def regClipLinear : Line →L[𝓡] Clip :=
  .copy (.prod 0 (regularLinear.prod regularLinear)) regClip rfl

theorem regClip_zero : regClip 0 = 0 :=
  regClipLinear.map_zero

theorem regClip_add (x y : Line) : regClip (x + y) = regClip x + regClip y :=
  regClipLinear.map_add x y

variable [Return.Baseline]

def requestLinear : Pack →L[𝓡] Bill :=
  let i := inwardLinear ∘L Pack.projH
  let o := outwardLinear ∘L Pack.projJ
  let c := regClipLinear ∘L Pack.projH
  .copy (Pack.projBill - Bill.trimmer ∘L i.prod (o.prod c)) request rfl

theorem request_zero : request 0 = 0 :=
  requestLinear.map_zero

theorem request_add (x y : Pack) : request (x + y) = request x + request y :=
  requestLinear.map_add x y

theorem request_smul (a : 𝓡) (x : Pack) : request (a • x) = a • request x :=
  requestLinear.map_smul a x

end Repinning
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes
