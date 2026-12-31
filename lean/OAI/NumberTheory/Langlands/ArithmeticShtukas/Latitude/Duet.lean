module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.Clearance.Local
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Choice

/-!
# Cost domain for two slots at fixed climate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude

open LatticeModifications Clearance Supply
open Filter Topology

variable {Leg : Type} [Fintype Leg]
variable {c : ClockData Leg}

theorem choice_mild {G : Face} {fc : Col → c.Color}
    {K} (h : ∀ a ∈ G, K ∈ 𝓝 (fc a)) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), Mild ⟨K,σ⟩ G fc :=
  G.eventually_all.mpr fun _ ha => choice_balmy (h _ ha)

/-- One domain for the entire limiting palette, two arbitrary reference rays. -/
theorem duet {G X Y : Face} {fc : Col → c.Color}
    {a : X → ℚ} {b : Y → ℚ} {p : ℕ} {ord}
    (strict : ∀ i ∈ G, c.Strict ord (fc i))
    (spread : ∀ i ∈ G, c.Spread (Real.log p) (fc i))
    (left : X ⊆ G) (right : Y ⊆ G)
    (xs : Function.Surjective (c.polar (fun i : X => fc i)))
    (ys : Function.Surjective (c.polar (fun i : Y => fc i)))
    (ap : ∀ i, 0 < a i) (bp : ∀ i, 0 < b i) :
    ∃ D : Domain c, D.Good ∧ D.Strict p ord ∧ Mild D G fc ∧
      Lush D X fc a ∧ Lush D Y fc b := by
  obtain ⟨d,g,s,-,mem⟩ := Domain.local_choice (z := fun i : G => fc i)
    (fun i => strict i i.2) (fun i => spread i i.2) zero_lt_one
  have h : ∀ i ∈ G, d.K ∈ 𝓝 (fc i) := fun i hi => mem ⟨i,hi⟩
  obtain ⟨σ, ⟨gd, mild⟩, lx, ly⟩ := (((choice_good g.compact g.basic).and
    (choice_mild h)).and ((choice_fertile xs (fun i => h _ (left i.2)) ap).and
      (choice_fertile ys (fun i => h _ (right i.2)) bp))).exists
  exact ⟨_, gd, s, mild, lx, ly⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude
