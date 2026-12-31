module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeCalibration
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverInterface

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeOpenSkyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Deck.ThirdRibbonTubeDelivery

-- internal

/-!
# Calibrated builds and prefix determinism

See `Calibration`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

public section
noncomputable section

open Ribbon

theorem calibration : Usually Calibration := /-impl-/ calibration₀

/-- Retarded determination from host germs through a closed prefix. -/
@[expose] def Retarded [Epoch] : Prop :=
  ∀ {D D' : Reed 0} {l : ℋ Kit.Lens} {A A' : ℋ Rail}
    {σ σ' : ℋ (X 0 → Seed)} (hi : ℋ ℝ),
    D.Builds l A σ → D'.Builds l A' σ' →
    Ev (σ D.p = σ' D'.p) →
    Ev ((D.L D.p).pose = (D'.L D'.p).pose) →
    Ev (hi ≤ A.c.hi ∧ hi ≤ A'.c.hi) →
    (∀ x : ℋ (X 4), On A x → Ev (x 3 ≤ hi) →
      Ev (∀ᶠ z in nhds ((D.draw A σ D.p).emb x + A.c.offset),
        (D.L D.p).G z = (D'.L D'.p).G z ∧ (D.L D.p).a z = (D'.L D'.p).a z)) →
    { D.test A with hi }.Agree D.p (D.draw A σ) (D'.draw A' σ')

theorem retarded : Usually Retarded := /-impl-/ by
  apply Deck.via_salon
  intro _ _ _ h D D' l A A' σ σ' hi hb hb' hs hp ht hg
  simp only [Deck.draw_eq] at hg
  refine Deck.Films.agree ⟨h.etch hb, h.etch hb', ?_, hs, hp, ht, hg⟩
  rcases hb.loom with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases hb'.loom with ⟨e', _⟩ | ⟨e', _⟩ <;>
    (change @A = _ at e; change @A' = _ at e'; subst A A'; exact Ev.all ⟨rfl, rfl, rfl⟩)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
