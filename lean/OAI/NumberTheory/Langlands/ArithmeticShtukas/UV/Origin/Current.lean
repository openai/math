module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Channel
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Duty

/-!
# Through a channel: same ink on flowing pairs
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
variable {D : Face} (z : Origin l a) (x : ℕ) (u : Bay D) (f : Origin.Pose l)

namespace Origin

variable {K : Career s U W} {L : Career s V Y}
variable {k : Calendar K.years b L.years} {c : Tracks W Y}
variable {R : Recipe V (gloss L) (Set Unit)}

/-- If we can *read*, in the new receipt, every paid-for year issue
from upstairs, then unary activation/movement. -/
lemma beams_of_flow (lamp : StepLamp s) (h : Channel K L k c D)
    (flow : ∀ t : Buoy I B.N.op, t.Valid (quay K D) → u.Wide t.fare →
      ∀ p, z.Paid K r x f t p →
      let t' := t.reindex b.base
      ∃ q : L.Issue t'.toSticker, Flows b c p q ∧
        ∀ Ω, ink L t' q Ω = (varnish L R D).k t' Ω) :
    z.Beams K r L x u f h.plug R := by
  intro side t tv w tv' p hp Ω
  obtain ⟨q, flow, read⟩ := flow t tv w p hp
  rw [← read]
  unfold ink
  split
  · exact lamp.speak h.step h.left h.right tv tv' p q flow side
  · exact Paints.topMe

end Origin

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
