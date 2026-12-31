module

public import OAI.NumberTheory.Langlands.ArcRYScale
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Service.Lodge

import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Plain
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.Topology

/-!
# Well-conditioned dials in a neighborhood of a spanning palette
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup

namespace Service.Lights

open Filter Supply
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {p : Nat.Primes} {A B : Face} {X : Col → g.clock.Color}
    (h : Service.Lights (g:=g) p A B X)

include h

lemma arcbasis (l : g.setup.Scope p) :
    ∃ M, ∀ᶠ Y in nearLights (g:=g) B X, ∀ k,
      let d := g.arcDial l A ((g.plainLag l k Y).sched.paint A)
      d.Valid ∧ d.Basis M := by
  have hB : Tendsto (fun Y a => Y a.val) (nearLights (g:=g) B X) (𝓝 (fun a : B => X a)) :=
    tendsto_comap
  have hA : Tendsto (fun Y a => Y a.val) (nearLights (g:=g) B X) (𝓝 (fun a : A => X a)) :=
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mp hB ⟨a,h.sub a.2⟩
  have range : ∀ᶠ Y in nearLights (g:=g) B X, ∀ a : A,
      g.d.Range g.clock (Real.log p) (Y a) :=
    eventually_all.mpr fun a => (tendsto_pi_nhds.mp hA a).eventually
      (h.range a (h.sub a.2)).eventually
  have hn : A.Nonempty := by
    have ht : A.slots.Nonempty := Finset.card_pos.mp (by rw [h.slots]; decide)
    exact Finset.image_nonempty.mp ht
  obtain ⟨M,t⟩ := ArcRY.uniform_axes g.setup.clock h.spans hA
  exact ⟨M,(range.and t).mono fun _ hh _ =>
    g.arc_axes l hn (fun a ha => ⟨(hh.1 ⟨a,ha⟩).regular.strict,
      (hh.1 ⟨a,ha⟩).spread⟩) hh.2⟩

end Service.Lights
end OAI.NumberTheory.Langlands.ArithmeticShtukas
