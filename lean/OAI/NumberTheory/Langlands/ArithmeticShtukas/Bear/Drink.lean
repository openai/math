module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.PoseSale
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ember
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Funds.Kiln

/-! Wet flight rain pays Era. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications PIT Cube _root_.Filter Cuisine Supply Emission Tide UV
open scoped Ac Topology

variable {I : Type} {K : Ac.{0}} [Tensor K]
variable {T : Theme I} {x : Years K T} {m : T.Records} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {F : Face} {d : Deck U} {r : Radian x}

private lemma white {w : Qty} (h : F.Sunray w) (u : ∃ i, F.slots = {i}) : F.White w := by
  refine ⟨h.supports, h.nonneg, fun j hj => ?_⟩
  obtain ⟨i, li⟩ := h.nonempty
  have hi := Qty.lit_subset h.supports li
  obtain ⟨k, hk⟩ := u
  rw [hk, Finset.mem_singleton] at hi hj
  rw [hj, ← hi]
  exact (Qty.mem_lit h.supports _).mp li

theorem drink [OpenWater] [HarborCore] [Forge.BurstLaw]
    (g : r.t.Funds U F r.a m p s d) : Hydrated r U m F := by
  refine ⟨g.writes.laws.toChecks, ?_⟩
  rintro y _ ⟨h, rfl⟩ z hz A hA
  have pitch : XP.Live F r.a y 0 := XP.live_zero g.lit.pos (white h g.lit.unary)
  obtain ⟨n, φ, a, f, _⟩ := (Ridge.rain ⟨_, g⟩).simple _ _ pitch _ hz _ hA
  exact ⟨n, φ,
    dry_admits_of_wet (o := r.t.office F r.a m) g.lit.pledge.flat g.lit.pos a,
    f, a.1, a.1.launch_all _, _, _, wet_ok a ⊥⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
