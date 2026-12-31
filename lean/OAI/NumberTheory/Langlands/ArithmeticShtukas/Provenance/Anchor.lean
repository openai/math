module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Motor
import OAI.NumberTheory.Langlands.LatticeModifications.Crossing

/-!
The anchor of an itinerary: single pad at hub, generic credential.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L] {G : GGov g L}
variable {x : Parlor g} {i j : G.Pad mainU}

lemma OpenPad.apt (hi : OpenPad G x i) :
    G.GApt x.toRamp i :=
  Theme.Patch.fits (β := ⊤) (by rw [hi.face]; exact ⟨le_rfl,le_rfl⟩) hi.time.1 hi.member.2

variable [Serre.Available.{0}] {D : Depot L} {p : Spark g}

lemma anchor {board} (h : OnBoard G D p j i board) :
    g.Variegated (loose g) mainU (hubOnly p).toRamp ∧
    G.GApt (hubOnly p).toRamp j ∧ j.card.shape = {p.hub} :=
  ⟨h.src.allowed.toVariegated,h.src.apt,h.src.face⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
