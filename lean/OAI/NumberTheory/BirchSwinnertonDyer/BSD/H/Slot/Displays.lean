module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Primary.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H2.Atlas.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Plan
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot.Compare


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
open P2 P2.Count P2.Primary Model

theorem displays (t : Tariff) :
    ∃ k : ℕ, ∀ {σ : Scale} {F : Level} {A : Plan σ F} (S : Fleet A t)
      {c : Coords σ}, cap F c = 1 → ∀ {W : ℝ}, 0 < W →
      ∀ (e : S.world.Display c W),
        A.Panel (X := wire F c W) (fun v ↦ logPeriod v.p) e →
        S.world.Displays t.r k e := by
  exact ⟨t.key, fun {_ _ _} S {_} hc {_} hw _ panel =>
    ⟨panel.weight, panel.jump, fun {_} [_] {_} hl => ⟨_, S.thread hc hl panel hw⟩⟩⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Slot
