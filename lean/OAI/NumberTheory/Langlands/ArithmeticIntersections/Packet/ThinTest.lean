module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Thin
public import OAI.NumberTheory.Langlands.JordanTime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripPack.DarbouxLower

/-!
# Testing thin strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G]

omit [T2Space G] [SecondCountableTopology G] in
private theorem local_test {f : Profile G} {x z : TimeGroup G} {b : ℝ} (e : b < f.lower x) :
    ∃ U ∈ 𝓝 x, ∀ t : Strip G, t.age = b → closure t.cell.set ⊆ U →
      (∀ v ∈ t.cell.set, t.age ≤ f v) ∧
        ∀ᶠ s in thin z, Test (f.right z⁻¹) s t := by
  obtain ⟨a, ba, ae⟩ := exists_between e
  let l := ((𝓝 (0 : ℝ)) ×ˢ (𝓝 z)) ×ˢ 𝓝 x
  have h : Tendsto (fun p => p.2 * p.1.2⁻¹) l (𝓝 (x * z⁻¹)) :=
    tendsto_snd.mul (tendsto_snd.comp tendsto_fst).inv
  have m : Tendsto (fun p => p.2 * p.1.2⁻¹ * z) l (𝓝 x) := by
    simpa using h.mul_const z
  have k : Tendsto (fun p => b + p.1.1 / scale (p.2 * p.1.2⁻¹)) l (𝓝 b) := by
    simpa [Function.comp_def] using
      ((tendsto_fst.comp tendsto_fst).div
        (continuous_scale.continuousAt.tendsto.comp h) (scale_ne_zero _)).const_add b
  have g := (k.eventually (eventually_lt_nhds ba)).and
    (m.eventually (f.lowerSemicontinuous_lower x a ae))
  obtain ⟨A, hA, U, hU, covers⟩ := mem_prod_iff.mp g
  obtain ⟨B, hB, V, hV, sub⟩ := mem_prod_iff.mp hA
  refine ⟨_, inter_mem hU (f.lowerSemicontinuous_lower x b e), ?_⟩
  rintro t rfl mt
  refine ⟨fun v hv => (mt (subset_closure hv)).2.le.trans (f.lower_le v), ?_⟩
  filter_upwards [(tendsto_age_thin z).mono_right nhdsWithin_le_nhds hB,
    (tendsto_cell_thin z).eventually (Cell.eventually_closure_subset hV)] with s sb sv
  rw [test_iff_lt_lower, Profile.lower_right]
  intro r hr v hv
  rw [Profile.right_apply, inv_inv]
  have p := @covers ((s.age, r), v) ⟨sub ⟨sb, sv hr⟩, (mt hv).1⟩
  exact p.1.trans p.2

/-- Atoms under a Jordan profile, each making a test with the shrinking strip. -/
theorem exists_pack_test {f : Profile G} (hf : f.Jordan) (z : TimeGroup G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : StripPack G, B.profile ≤ f ∧ f.mass - ε < B.profile.mass ∧
      ∀ᶠ s in thin z, ∀ i, Test (f.right z⁻¹) s (B.strip i) := by
  let P (c : Cell G) (b : ℝ) := ∀ h : 0 < b,
    (∀ v ∈ c.set, b ≤ f v) ∧ ∀ᶠ s in thin z, Test (f.right z⁻¹) s ⟨c, b, h⟩
  have m : ∀ᵐ x ∂kappa G, ∀ b, 0 < b → b < f x → ∃ U ∈ 𝓝 x, ∀ c : Cell G,
      closure c.set ⊆ U → P c b := by
    filter_upwards [hf.lower_ae_eq] with x hx
    intro b _ e
    obtain ⟨U, u, k⟩ := local_test (z := z) (show b < f.lower x from hx.symm ▸ e)
    exact ⟨U, u, fun c sub h => k ⟨c, b, h⟩ rfl sub⟩
  obtain ⟨B, k, mass⟩ := StripPack.exists_lower_sum f P m hε
  exact ⟨B, B.profile_le (fun i => (k i (B.strip i).pos).1), mass,
    eventually_all.mpr fun i => (k i (B.strip i).pos).2⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
