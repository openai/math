module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Origin.Current

/-!
# Grade relay for literal-issued receipts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open _root_.Filter Supply Stereo Cuisine Tide Emission PIT Anchor

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable [Serre.Available.{0}]
variable [GenericKit.{0}] [VelocityKit.{0}]
variable {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
variable (r : Mission.Run W o l (fun _ => a))

variable (r' : Mission.Run Y o l (fun _ => a))
variable (K : Career s U W) (L : Career s V Y) (D : Face)
variable (k : Calendar K.years b L.years) (c : Tracks W Y)

/-- Can relay any paid grade on the channel. -/
def Relay (b : U.Branch V) (c : Tracks W Y) : Prop :=
  ∀ (z : Origin l a) x f (t : Buoy I B.N.op), t.Valid (quay K D) →
    ∀ p, z.Paid K r x f t p → ∃ q, z.Paid L r' x f (t.reindex b.base) q ∧ Flows b c p q

namespace Channel

variable {r r' K L D k c}
variable {z : Origin l a} {x : ℕ} {u : Bay D} {f : Origin.Pose l}

theorem cross [Solver] (lamp : StepLamp s) (h : Channel K L k c D)
    (relay : Relay r r' K L D b c)
    {R R'} (a : z.Lit K r x u f R) (a' : z.Lit L r' x u f R') :
    Cross h.plug u.Wide R R' := by
  refine Origin.Beams.cross (h.solver _) ?_ a a'.lamp
  apply Origin.beams_of_flow _ _ _ _ _ lamp h
  intro t v w p hp
  obtain ⟨q, hq, fl⟩ := relay z x f t v p hp
  exact ⟨q, fl, a'.stamped _ (h.valid v) w q hq⟩

end Channel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
