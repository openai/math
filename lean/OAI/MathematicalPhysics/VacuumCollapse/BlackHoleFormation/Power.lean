module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PulseChartSpec
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Strength
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.RestSky

/-!
# Pulse strength and TT matching in observation charts

This augments the charts of the two experiments with their experimental
ADM four-vector. We record

* strength monotonicities along each straight segment;
* in the TT-matched subfamilies (center pages of straight charts, whole
  curved charts), a common boosted sky frame for the TT parameter match
  and a common mass function, depending **only** on the segment coordinate
  in the straight case (and constant in the curved case).

Geometric realizations that also see this four-vector are specified
separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Pulse

/-- The TT-matched part of an experiment. -/
def Mode.fine (mode : Mode) (s : SNews) : Prop :=
  mode = .curve ∨ s = 0

namespace NewsBook
open SmoothBranching

structure Powered (C : NewsBook) (mode : Mode) (p : SNews → Param → V 4)
    (K : Set Param) (U : Set SNews) (G : Mat 4 4) : Prop where
  strength : mode = .line → ∀ s ∈ U, ∀ z ∈ K,
    StrengthAt (fun t => (C.f s (t,z.2)).val) (fun t => p s (t,z.2)) z.1
  mass : ∃ (m : ℝ → ℝ) (R : RestSky), R.Uses G ∧ mode.Slope m ∧
    ∀ s ∈ U, s ∈ C.work mode → mode.fine s →
      ∀ z ∈ K, 0 < m z.1 ∧ p s z = tx (m z.1) 0 ∧ R.Matches (C.f s z).val (m z.1)

lemma Powered.mono {C : NewsBook} {mode : Mode} {p : SNews → Param → V 4}
    {K K' : Set Param} {U U' : Set SNews} {G}
    (h : C.Powered mode p K U G) (hK : K' ⊆ K) (hU : U' ⊆ U) :
    C.Powered mode p K' U' G where
  strength hm _ hs _ hz := h.strength hm _ (hU hs) _ (hK hz)
  mass := by
    obtain ⟨m,R,hG,hm,h⟩ := h.mass
    exact ⟨m,R,hG,hm,fun _ hs hw hf _ hz => h _ (hU hs) hw hf _ (hK hz)⟩

end NewsBook

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
