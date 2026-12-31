module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Sharp.Basics
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Leader
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.ApertureScript
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ClockAgreement.Stages
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations

/-!
# Trace through aperture slots at a port station

Long and short paths both available to run the pulses. This is the
port view, with concrete paths but still hypothetical activations:
including for the last slot. Along the pulses on the long path we
record both frame and rate (relative convention, as in `K`); this
rate starts at zero. The pulled skew beta therefore starts at zero;
each slot adds its dose in the axial direction. Use actual traces
even on blank scripts.

* Rate and basic analysis.
* Arena setup at the port island; the long film uses the whole sleeve
  screen, the short one takes a later launch.
* Long trace (`trace_ok`): axial spin, costs including chain pricing
  on stage, and the pulses indeed use the flat case of the stroke.

For synchronization of the two paths through the pulses see
`Arena.Ready.matched` in `Basics`.
-/

open OAI.Analysis.AsymptoticField GaugeSpace
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Sharp

open Analysis.AsymptoticField Set DifferentialLayer
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

/-! ## Relative rate on an address -/

namespace Address

variable (q : Address)

def rate (e : AsymptoticVector2) (a : 𝓡) (F : Path) : Fin 16 → Path :=
  Fin.induction 0 fun i parent => (q.stroke e a F i).rate a parent

lemma rate_zero (e a F) : q.rate e a F 0 = 0 := rfl
lemma rate_succ (e a F) (i : I) :
    q.rate e a F i.succ =
      (q.stroke e a F i).rate a (q.rate e a F i.castSucc) := rfl

attribute [irreducible] rate

variable {e : AsymptoticVector2} {a : 𝓡} {F : Path} {q' : Address}

lemma stroke_before (h : q.1 = q'.1) (i : Fin 14)
    (hf : q.film e a F i.castSucc.castSucc = q'.film e a F i.castSucc.castSucc) :
    q.stroke e a F i.castSucc = q'.stroke e a F i.castSucc := by
  rw [stroke, stroke, hf, k_cast, k_cast, g_cast, g_cast, h]

lemma before (h : q.1 = q'.1) (i : I) :
    q.film e a F i.castSucc = q'.film e a F i.castSucc ∧
    q.rate e a F i.castSucc = q'.rate e a F i.castSucc := by
  induction i using Fin.induction with
  | zero => simp [film_zero, rate_zero]
  | succ i ih =>
    rw [← Fin.succ_castSucc, film_succ, film_succ, rate_succ, rate_succ,
      q.stroke_before h i ih.1, ih.2]
    exact ⟨rfl, rfl⟩

open ClockAgreement
open scoped Rules

variable {S : Set 𝓡} (he : e ⬝ᵥ e = 1) (hf : Sharp.PathOK F a S)
include he

private lemma flat_of {i : I}
    (h : HasSpin S (q.strength i.castSucc • axis e) (q.film e a F i.castSucc)
      (q.rate e a F i.castSucc)) :
    (q.stroke e a F i).Flat S (q.rate e a F i.castSucc) :=
  h.flat (q.k_ne he i) (q.axial ..)

include hf

lemma spin (n) : HasSpin S (q.strength n • axis e) (q.film e a F n) (q.rate e a F n) := by
  induction n using Fin.induction with
  | zero =>
    rw [strength_zero, rate_zero]
    exact ⟨fun _ _ _ => by simp [DifferentialLayer.beta]⟩
  | succ i ih =>
    rw [strength_succ, film_succ, rate_succ, add_smul, ← q.cross]
    have f := q.flat_of he ih
    exact ih.child (s := q.stroke e a F i)
      ((f.tangent_n_iff (hf.stroke e q i) hf.mem (q.g i)).mpr fun _ _ => rfl)

lemma flat (i) : (q.stroke e a F i).Flat S (q.rate e a F i.castSucc) :=
  q.flat_of he (q.spin he hf _)

lemma fee (hq : q.Ordinary) {t} (ht : t ∈ S) (n) :
    ‖q.rate e a F n t * (q.film e a F n t)⁻¹‖ ≤ spn 1.062 * ‖F t *ᵥ axis e‖ := by
  induction n using Fin.induction with
  | zero => rw [rate_zero, Pi.zero_apply, zero_mul]; trop []
  | succ i ih =>
    rw [film_succ, rate_succ, (hf.stroke e q i).gradient hf.mem ht]
    exact um_add ih (by trop [q.impulse_le he ((hf.film e q i.castSucc).det t ht), hq.dose i])

end Address

/-! ## The stage -/

class Screen where
  short : 𝓡 × AsymptoticVector3 → AsymptoticVector3

open PortEnvironment MovingDomain Cadence FinalInsertion
open BufferedCylinder (Day Hall)
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore] [InsertionBounds]

section
variable [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]

abbrev onset := t2.start nodeV
abbrev stage := Leader.slab
export Haul (late)

/-- Dipped depth at node V (as opposed to the undipped depth). -/
abbrev depth := d₂ false nodeV
abbrev deep := stage ∩ {t | kp 0.548 ≤ depth t}

/- Windows of the lighting tests (also called sun and moon). -/
abbrev dawn := Icc onset (t2.gate (nodeV + 1))
abbrev dusk := Icc onset Era.rise

abbrev rootPath (x : AsymptoticVector3) : Path := fun t => MovingDomain.frame InsertionBounds.base.Y (t, x)

variable [Screen]

def arena (s : Station) : Arena where
  c := ClockAgreement.pairK.comparison
  patch := s.U
  e := s.e
  V := rootPath
  N x t := MovingDomain.frame Screen.short (t, x)
  r := d₂ false t2.m
  rV := depth
  late := late
  deep := deep
  sun := dawn
  moon t u := t ∈ dusk ∧ u ∈ dusk ∧ ‖u - t‖ ≤ Era.low
  width := Launch.K.dial.width
  shift t := {v | ‖hor v‖ ≤ kp (-0.979) ∧ ‖v 2‖ < (Era.cap t)⁻¹}

class Lights : Prop where
  ready (s) : (arena s).Ready
  watch : Icc onset Slot.last ⊆ stage
  turn : onset ≤ t1.gate nodeB
  fringe : stage ∩ (LaunchDepth.Track.pairBand t2) nodeV ⊆ deep

class Audience : Prop where
  access (i : Fin 5) : (arena (.port i)).Access

end

/-! ## Long trace -/

abbrev Port := Fin 5
abbrev island (j : Port) := Station.port j

abbrev U [Material.Farm] [LaunchLabels.Address] (j) := (island j).U
abbrev e (j) := (island j).e
abbrev d (j) := axis (e j)

section
variable (j : Port) (x : AsymptoticVector3) (q : Address)

def traceAt (n : Fin 16) (t : 𝓡) : DifferentialLayer.Defo 𝓡 :=
  (q.film (e j) onset (rootPath x) n t, q.rate (e j) onset (rootPath x) n t)

abbrev flashAt := q.stroke (e j) onset (rootPath x)

abbrev shapeAt : 𝓡 → ShearAmplifier.State := q.focus (e j) onset (rootPath x)

/-- Independence of final dose, through entry to the last slot. -/
lemma trace_before (q' : Address) (h : q.1 = q'.1) (i : I) :
    traceAt j x q i.castSucc = traceAt j x q' i.castSucc := by
  unfold traceAt
  rw [(q.before h i).1, (q.before h i).2]

variable {q}

lemma flash_before {q' : Address} (h : q.1 = q'.1) (i : Fin 14) :
    flashAt j x q i.castSucc = flashAt j x q' i.castSucc :=
  q.stroke_before h i (q.before h i.castSucc).1

end

variable [WindingPlacement.Interlude]

structure TraceOK (j : Port) (x : AsymptoticVector3) (q : Address) : Prop where
  unit : e j ⬝ᵥ e j = 1
  base : PathOK (rootPath x) onset stage
  width (n) : ∀ t ∈ stage, ‖(traceAt j x q n t).1 *ᵥ d j‖ ≤ ShearAmplifier.cap 699.99 / depth t
  fee (n) : ∀ t ∈ stage, let b := traceAt j x q n t
    ‖b.2 * b.1⁻¹‖ ≤ spn 1.063 / depth t
  budget (n) : Haul.Budgeted (traceAt j x q n)

namespace TraceOK
variable {j : Port} {x : AsymptoticVector3} {q : Address} (h : TraceOK j x q)
include h

lemma path (n) : PathOK (fun t => (traceAt j x q n t).1) onset stage :=
  h.base.film _ _ _

lemma stroke (i) : (flashAt j x q i).Good stage :=
  h.base.stroke _ _ _

lemma spin (n) : ∀ t ∈ stage, ∀ v : AsymptoticVector3,
    DifferentialLayer.beta (traceAt j x q n t) *ᵥ v = (q.strength n • d j) ⨯₃ v :=
  (q.spin h.unit h.base n).eq

lemma cost (n) : ∀ t ∈ stage, ‖(traceAt j x q n t).1‖ ≤ ShearAmplifier.cap 811.5 :=
  fun t ht => (norm_fst_le _).trans ((h.budget n).cost t ht)

lemma normal (i) : q.k (e j) i ≠ 0 := q.k_ne h.unit i

lemma flat (i) : (flashAt j x q i).Flat stage (fun t => (traceAt j x q i.castSucc t).2) :=
  q.flat h.unit h.base i

end TraceOK

variable [Material.Farm] [LaunchLabels.Address] [Screen]
variable [HarmonicTransfer.FarApart] [Haul.Shipper] [StationLaw] [Lights]

lemma trace_ok (j x) (hx : x ∈ U j) (q : Address) (hq : q.Ordinary) : TraceOK j x q := by
  let w := arena (island j)
  have r : w.Ready := Lights.ready _
  have h := r.long_ok hx
  have fee (n) : ∀ t ∈ stage, let b := traceAt j x q n t
      ‖b.2 * b.1⁻¹‖ ≤ spn 1.063 / depth t := by
    intro t ht
    apply (q.fee r.unit h hq ht n).trans
    change _ * ‖w.V x t *ᵥ w.d‖ ≤ _ / w.rV t
    trop [r.span x hx t ht, r.rV t ht]
  refine ⟨r.unit, h, ?_, fee, ?_⟩
  · intro n t ht
    change ‖q.film (e j) onset (rootPath x) n t *ᵥ axis (e j)‖ ≤ _
    rw [q.film_axis]
    exact r.span x hx t ht
  · obtain ⟨hy, ha⟩ := Station.red hx
    refine Haul.Shipper.budget x ⟨hy, .inl ha⟩ (n := 15) (by decide) _ ?_ ?_
      (r.long_det hx q) ?_
    · exact fun _ _ => congrFun (q.film_zero ..) _
    · intro n t ht
      exact (fee n t ht).trans (div_le_div_of_nonneg_right (by tfast)
        (zero_le_one.trans (r.rV t ht)))
    · intro i
      exact ⟨_, h.stroke _ q i, rfl,
        fun t _ => congrFun (q.film_succ ..) t, fun t _ => congrFun (q.rate_succ ..) t⟩

end PressureFeedback.ShearAmplifier.Sharp

end

end OAI.MathematicalPhysics.NavierStokes
