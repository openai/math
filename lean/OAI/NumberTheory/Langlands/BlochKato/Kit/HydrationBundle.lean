module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Hydration
public import OAI.NumberTheory.Langlands.BlochKato.Kit.HydrationStage
public import OAI.NumberTheory.Langlands.BlochKato.SR.Foundry.Valid.FoundryLaw
public import OAI.NumberTheory.Langlands.BlochKato.SR.Rescale
import OAI.NumberTheory.Langlands.BlochKato.Engine.HydrationIter
import OAI.NumberTheory.Langlands.BlochKato.TankScale
import OAI.NumberTheory.Langlands.BlochKato.TankFlip

/-!
# Workshop hydration from a mint license
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

open Lab EN Section SR

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

open Fam
variable [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [PaintAPI]
  [Scope.RoomAPI] [Scope.SunAPI] [Scope.MeasAPI] [Radar.BlendAPI]
  [Slate.API]
variable [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
variable [SweepAPI] [StabilizeAPI] [SiteAPI] [ReplicaAPI] [MechanicalAPI]
variable [SecondCountableTopology G] [T2Space G]

/-- Hydration with mints from the actual packet kit (up to units).
Use Tank.rescale if a different unit is required. -/
theorem replica_tank
    {K : Kit F} (v : K.Valid)
    (d : PosReal) {A} (P : Plan (K.engine.repl d).remote A)
    (hp : P.Valid) (hz : P.rel = 0) :
    ∃ f, (K.engine.repl d).Tank P 1 f ∧
      ∀ i, ∃ a L, ∃ S : Foundry F L, S.Valid ∧ f.B i = S.mint.rescale a := by
  have := v.cart.sound
  have mech := v.mechanical
  have : IsCone K.engine.X := mech.core.cone
  refine Engine.tank_repl_of mech.eyes.rel (mech.iterated d)
    (fun m => ∃ a L, ∃ S : Foundry F L, S.Valid ∧ m = S.mint.rescale a) ?_ P hp hz
  intro A p h h0 c hc
  obtain ⟨f,t,g⟩ := tank_stage v mech (fun _ h => h.licensed) h h0
  have scaled := t.rescale ⟨c,hc⟩
  rw [mul_one] at scaled
  refine ⟨_, scaled, fun i => ?_⟩
  obtain ⟨L,S,valid,e⟩ := g i
  exact ⟨_, L,S,valid, congrArg (Mint.rescale ⟨c,hc⟩) e⟩

theorem hydration_bundle
    (flip : ∀ (E : Engine B) {A} (P : Plan E.remote.flip A),
      E.flip.obj P = (E.obj P.unflip).swap)
    {K : Kit F} (v : K.Valid) :
    K.Hydration := by
  have := v.cart.sound
  have r (d) : (K.engine.repl d).Hydrated := by
    apply Engine.hydrated_of_tanks
    intro A P hp hz
    obtain ⟨_,t,-⟩ := replica_tank v d P hp hz
    exact ⟨_, t⟩
  exact {
    stage := hydrated v v.mechanical (fun _ h => h.licensed)
    repl := r
    flip d := by
      have := (v.mechanical.iterated d).works.cone
      intro A
      exact Engine.Hydrated.flip_of v.score (flip _) (r d)
  }

end OAI.NumberTheory.Langlands.BlochKato.Kit
