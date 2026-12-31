module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Foil
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gov.Radiant.Radiance
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Settled

/-!
Full license via radiance.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Travel Emission _root_.CategoryTheory

open Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {L : Ac.{0}} [Tensor L]


variable [Serre.Available.{0}] {G : GGov g L} {D : Depot L}

lemma licensed (r : G.Radiant D mainU (g.district (loose g) _)) : FullLicense G D := by
  intro n x i col h paints
  have ne := h.pal.eligible.nonempty
  refine r.nominal h.pal.eligible ⟨h.apt.valid,Finset.singleton_nonempty _,?_,?_⟩
    h.apt.works h.pal (show x ≤ x from le_rfl) ?_ paints
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact ne.mono h.apt.pal.1
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact h.apt.pal.2
  · intro a ha
    obtain rfl := Finset.mem_singleton.mp ha
    exact h.apt.pal.1

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
