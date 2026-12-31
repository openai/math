module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Drive
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Journey
public import OAI.Analysis.AsymptoticField.IncidentVelocity
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Accounting
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Motor.DriveProof
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Bureau

/-! # The echo of a station solution

Common step of the EP and P campaigns of Paper III.
Station invoice for new motion ↔ root PDEs and account identity,
on the **absolute** packs. Restoration of the stack leaves the
exterior velocity unchanged; this gives a station term in the
[Stitch](SupplementaryPaths/Stitch.lean) decomposition charged to this account.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.RP

open Analysis.AsymptoticField MovingDomain Motor StressInverse Repinning Set
open scoped FastCol Matrix.Norms.Elementwise

open NonlinearStack.Glue (Active Undisturbed)
open SupplementaryPaths (dim charge beam)

section

variable [Scale] [Params] [Return.Baseline]

/-- Circle emission. -/
def chorus (d : ProbeBudget) (Ω : Set AsymptoticVector3) : Bill :=
  emit (dim d.fade (fun t => MovingDomain.glowAt Ω
    (MovingDomain.freeze d.Y t) (MovingDomain.freeze d.circleV t)))

/-- Laws at one root candidate. H: absolute incident field.
a: absolute root launch. S/F: actual root stress and force
(before slide). -/
structure Echo (d : ProbeBudget) (Ω : Set AsymptoticVector3) (x : Pose)
    (H : Vec) (a : AsymptoticVector3 → 𝓡) (S : Stress) (F : Vec) : Prop where
  start : EqOn (MovingDomain.freeze (root d x.v) d.launch) (MovingDomain.freeze d.Y d.launch) Ω
  size : ∀ q ∈ MovingDomain.along (root d x.v) '' (d.U ×ˢ Ω), ‖q.2‖ ≤ 1
  law (τ : 𝓡) (p : Pack) :
    (d.Valid x ∧ d.ρ x = invoice d x.v (slide d x.v F) (slide d x.v S) τ p) ↔
      Active d.U Ω d.launch d.K H (root d x.v) S (vertical a) F ∧ Claim d x τ p
  charge_eq (hp : Pin d.dial x.b)
      (run : Active d.U Ω d.launch d.K H (root d x.v) S (vertical a) F)
      {C Z} (sub : C ⊆ d.U ×ˢ Ω) (u : Undisturbed (d.U ×ˢ Ω) C (root d x.v) Z) :
    charge Ω Z d.fade =
      charge Ω d.Y d.fade + x.α • chorus d Ω + emit (d.selfField x)

/-! ## Incident fields -/

/-- Absolute pack ambient. -/
abbrev air [BufferedCylinder.Day] [BufferedCylinder.Hall] [Cadence.Encore] [Cadence.Act] [Base]
    (L : PortEnvironment.Launch) (X : Pack) : Vec :=
  Function.uncurry (X.shorter L.track L.node)

end

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Glue.Active.congr_incident
    [Scale] {H H' : Vec}
    {U Ω τ K Y S m F} (h : Active U Ω τ K H Y S m F)
    (e : ∀ t ∈ U, ∀ y, H' (t, y) = H (t, y)) :
    Active U Ω τ K H' Y S m F :=
  ⟨⟨h.1.toCurrent.congr (eqOn_refl ..) (eqOn_refl ..)
      (fun _ hp => e _ hp.1 _), h.1.reg_force, h.1.eqn⟩, h.2⟩

section

open Cadence PortEnvironment
open BufferedCylinder (Day Hall Dates)

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act] [Base]
variable [GridOK] [HarmonicTransfer.FarApart] [BufferedCylinder.Dates] [Calendar] [Routes]
variable [VJet.ColFunctions]

/-- Combining a new pack, for E, P, or K. -/
lemma air_add {L : PortEnvironment.Launch} {x y} (pin : Pin L.dial y) :
    ∀ t ∈ L.clock.dom, ∀ z, air L (x + y) (t, z) =
      (air L x + Function.uncurry y.incident) (t, z) := by
  intro t ht z
  change (x + y).shorter L.track L.node t z =
    x.shorter L.track L.node t z + y.incident t z
  unfold Pack.shorter
  split
  next h =>
    have p := L.pinned L.roll_ok.le (show t ∈ _ from ⟨ht.2, toGate.mpr (.le h)⟩)
    have lt : t < 1 := by
      rw [L.dial_pin] at p
      exact p.2.trans_lt (L.pin_time.2.trans (by norm_num))
    rw [pin.incident_eq_zero p lt, Pi.zero_apply, add_zero]
  rw [Pack.ambient_add]
  rfl

end

section

/-! ## Emission -/

variable [Scale] [Params] [Return.Baseline]
variable {d : ProbeBudget} {H : Vec} {a : AsymptoticVector3 → 𝓡} {x : Pose} {S : Stress} {F : Vec}
variable (world : d.World) (eul : MovingDomain.Euler d.D d.K d.Y (H ∘ MovingDomain.along d.Y) 0)

include world

private lemma lit_time {t} (ht : t ∈ Ports.hours) (ne : d.fade t ≠ 0) : t ∈ d.U :=
  world.timing.final _ world.timing.start _ ht
    (le_of_not_gt (fun h => ne (world.look.mute t ht h)))

variable (nk : d.tier ≠ .K)

include nk in
/-- Replacing the core doesn't affect readers. -/
private lemma unchanged [HarmFrame] [HarmonicTransfer.FarApart] (st : Station d x H a) {C Z}
    (sub : C ⊆ d.U ×ˢ d.era)
    (u : Undisturbed (d.U ×ˢ d.era) C (root d x.v) Z) :
    charge d.era Z d.fade = charge d.era (root d x.v) d.fade := by
  apply emit_congr
  intro t ht y hy
  simp only [beam, dim, Pi.smul_apply]
  by_cases e : d.fade t = 0
  · rw [e, zero_smul, zero_smul]
  congr 1
  have safe : ∀ q ∈ MovingDomain.along (root d x.v) '' C, q.2 ∉ watch q.1 := by
    have h : MovingDomain.along (root d x.v) '' C ⊆ MovingDomain.along d.Y '' d.D := by
      rw [← st.image, (world.layout.nonK nk).2.1]
      exact image_mono sub
    intro q hq
    obtain ⟨p, hp, rfl⟩ := h hq
    exact (world.look.safe p hp).not_watch
  have outside : (t, y) ∈ (MovingDomain.along (root d x.v) '' C)ᶜ := fun h => safe _ h hy
  have glow := u.exterior outside
  simp only [MovingDomain.glow, MovingDomain.fibre_prod_of_mem (lit_time world ht e)] at glow
  exact glow

variable [NearlyInternal.ColKernelTheory]

private lemma visible_shine {Y v h : Vec} (c : MovingDomain.Current (d.U ×ˢ d.era) d.K Y v h) :
    Visible (dim d.fade (shine d Y v)) := by
  apply SupplementaryPaths.visible_dim
  intro t ht e
  have vel := c.velocity t
  rw [MovingDomain.fibre_prod_of_mem (lit_time world ht e)] at vel
  exact vel.regular_glow

variable [HarmFrame]
include eul nk

/-- Station contribution at the root. -/
private lemma root_charge (st : Station d x H a)
    (hs : RegularOn S d.D) (hf : RegularOn F d.D) (h : Running d x H a S F) :
    charge d.era (root d x.v) d.fade =
      charge d.era d.Y d.fade + x.α • chorus d d.era + emit (d.selfField x) := by
  have circ := (ProbeBudget.Bureau.spin world).2.toCurrent
  let b := dim d.fade (shine d d.Y (MovingDomain.dot d.Y))
  let c := dim d.fade (shine d d.Y d.circleV)
  let u := dim d.fade (shine d (root d x.v) (MovingDomain.dot (root d x.v)))
  change emit u = emit b + x.α • emit c + emit (d.selfField x)
  have eq : Same (d.selfField x) (u - (b + x.α • c)) := by
    intro t ht y _
    simp only [u, b, c, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, dim]
    by_cases e : d.fade t = 0
    · simp only [ProbeBudget.selfField, e, zero_smul, smul_zero, add_zero, sub_zero]
    rw [st.exterior hs hf h circ _ (lit_time world ht e), smul_add,
      smul_comm (d.fade t) x.α, add_sub_cancel_left]
  have ref := eul.toCurrent
  rw [(world.layout.nonK nk).2.1] at circ ref
  have vb : Visible b := visible_shine world ref
  have vc : Visible c := visible_shine world circ
  have vu : Visible u := visible_shine world h.1.toCurrent
  rw [emit_congr eq, emit_sub vu (vb.add (vc.smul x.α)),
    emit_add vb (vc.smul x.α), emit_smul vc, add_sub_cancel]

/-! ## Full station law -/

variable [HarmonicTransfer.FarApart] [Motorway]

private lemma absolute (launch : MovingDomain.Starts d.D d.Y
    (MovingDomain.dot d.Y) d.launch (vertical a))
    {b} (mild : Mild d x.v b) (hs : RegularOn S d.D) (hf : RegularOn F d.D)
    {H' : Vec} (e : Pin d.dial x.b → ∀ t ∈ d.U, ∀ y,
      H' (t, y) = (H + Function.uncurry x.b.incident) (t, y)) :
    Echo d d.era x H' (a + x.p) S F := by
  have st : Station d x H a := Rental.station nk world.toClimate mild eul launch
  refine ⟨st.start, ?_, fun τ p => ?_, ?_⟩
  · rw [← (world.layout.nonK nk).2.1, st.image]
    exact forall_mem_image.mpr fun p hp => (world.look.safe p hp).here
  · rw [st.active_iff hs hf]
    constructor
    · rintro ⟨h, c⟩
      exact ⟨Active.congr_incident h (e c.pin), c⟩
    · rintro ⟨h, c⟩
      exact ⟨h.congr_incident (fun t ht y => (e c.pin t ht y).symm), c⟩
  · intro pin h _ _ sub u
    rw [unchanged world nk st sub u]
    exact root_charge world eul nk st hs hf (h.congr_incident (fun t ht y => (e pin t ht y).symm))

end

open Cadence PortEnvironment
open BufferedCylinder (Dates Signal Appointment)

variable [Scale] [Params]
wvariable Motorway Base BufferedCylinder.Signal BufferedCylinder.Appointment
  Material.Farm LaunchLabels.Address
wvariable GridOK HarmonicTransfer.FarApart BufferedCylinder.Dates Routes Calendar
variable [NearlyInternal.ColKernelTheory] [HarmFrame] [HarmCol]

/-- Given the reference trajectory with absolute pack and
launch, the station law applies to any candidate satisfying
the a priori mildness and forcing regularity. The law describes
the active-root test and the change in emitted charge. -/
theorem Echo.at_station {L : PortEnvironment.Launch} (nk : L ≠ .K)
    (c : Cargo) {X : Pack} {a : AsymptoticVector3 → 𝓡} {x : Pose} {b : ℝ} {S : Stress} {F : Vec} :
    let d := L.desk c
    d.World → Mild d x.v b →
    MovingDomain.Euler d.D d.K d.Y (air L X ∘ MovingDomain.along d.Y) 0 →
    MovingDomain.Launch (yard 8) (MovingDomain.freeze d.Y d.launch)
      (MovingDomain.freeze (MovingDomain.dot d.Y) d.launch) (vertical a) →
    RegularOn S d.D → RegularOn F d.D →
    Echo d (yard 8) x (air L (X + x.b)) (a + x.p) S F := by
  intro d world mild eul launch hs hf
  have e : d.era = yard 8 := by
    have eq : d.D = d.U ×ˢ yard 8 := ite_eq_right nk
    rw [ProbeBudget.era, eq, MovingDomain.fibre_prod_of_mem world.timing.start]
  have n : d.tier ≠ .K := by
    change L.tier ≠ .K
    revert nk
    cases L <;> decide
  rw [← e] at launch ⊢
  exact absolute world eul n launch mild hs hf (air_add (L := L))

end PressureFeedback.RP

end

end OAI.MathematicalPhysics.NavierStokes
