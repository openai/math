module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Rise
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DeckTests
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replicate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.RiseAction

/-!
# Replay station inputs
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

open Langlands

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G] [Infinite ι]

omit [SecondCountableTopology G] in
lemma Seams.foil (h : A.Seams) {Q : Chart G ι} {F : MP G ι}
    (hq : 0 < Q.width) (hf : F.mass = Q.width) :
    Foil 1 {Q.wire} (A.tab Q F) := by
  refine ⟨.singleton _, A.framedI_tab ..,
    fun i => h.mobile.supports_obj (Q.cut (trim F i)), ?_⟩
  filter_upwards [ev_width_trim hq hf] with i e
  refine ⟨A.bare_obj _,h.replication ?_⟩
  rw [pow_one,e,zMass,mul_inv_cancel₀]
  exact_mod_cast (zCount_pos i).ne'

variable [Zoom] [ZoomGeometry]

lemma Seams.smallTests (h : A.Seams)
    {E : Set ι} (he : E.Infinite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T, A.Detects T ∧ T.Countable ∧
      ∀ X ∈ T, X.mass < δ ∧ ∃ i ∈ E, ∃ f, Finsupp.single i f = X := by
  exact h.countable_tests he hδ

lemma Scene.stations (h : A.Scene) : A.Stations :=
  ⟨h,h.toSeams.foil,h.toSeams.smallTests⟩

lemma riseLaws : A.RiseLaws := by
  exact riseLawsOf

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
