module
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Gray
public import OAI.NumberTheory.BSD.RADCOM.C02.Enlarge.Result

public section
namespace OAI.NumberTheory.BSD.RADCOM.Enlarge
open OAI.NumberTheory.HeckeWeil.G C02

class Transfer : Prop where
  extend {F : Frame} [Copies F] [Full F] {S : Signals F}
      {τ : Type} {α : τ → Type} [∀ t, Fintype (α t)] {σ : Type 1} [Nonempty σ]
      {D₀ : ℕ → ℕ} {req : τ → Sep.Request} {r : σ → Meter S τ}
      {pt : ∀ a, Paint (r a).W α}
      (h : Ready D₀ req r pt)
      {k : Fixed r} (hr : k.Raises pt)
      (p : Plant k D₀ req)
      (g : Grove r p.D) (fixed : ∀ L, k.has (g.y L))
      (calibrate : ∀ t, g.apex (twig F p.D t) = p.seed t)
      (s : ∀ a, Gray g a) (recipes : Recipes s) :
    Nonempty (Result D₀ r pt)

theorem provideEnlargeAPI [Raising] [Planting] [Combining]
    [Assignment] [Transfer] : EnlargeAPI where
  enlarge h := by
    obtain ⟨k, hs, hr⟩ := Raising.fixed h
    obtain ⟨p⟩ := Planting.plant h hs
    obtain ⟨g, hf, hseed⟩ := Combining.combine k p.D p.seed p.fixed p.capped
    obtain ⟨s, recipes⟩ := Assignment.build h.center h.tight h.win h.fuse g
    exact Transfer.extend h hr p g hf hseed s recipes

end OAI.NumberTheory.BSD.RADCOM.Enlarge
