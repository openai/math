module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Blocks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.StripRight

/-!
# Matching strip pieces uniformly near a shift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]

open TimeGroup Filter _root_.MeasureTheory Topology

omit [T2Space G] [SecondCountableTopology G] in
private theorem fine (P : Cell G → Prop) (hf : Cell.Fine P)
    (g : TimeGroup G) :
    Cell.Fine fun c => P (c.right g) ∧ ∀ d : Cell G, closure d.set ⊆ c.set → P d := by
  intro x
  obtain ⟨U, hU, hu⟩ := hf x
  obtain ⟨V, hV, hv⟩ := hf (x * g)
  refine ⟨U ∩ (· * g) ⁻¹' V, inter_mem hU ((continuous_id.mul continuous_const).continuousAt hV),
    fun c hc => ⟨hv _ ?_, fun d hd => hu d (fun _ hx => (hc (subset_closure (hd hx))).1)⟩⟩
  rw [Cell.closure_right]
  intro y hy
  have : y * g⁻¹ * g ∈ V := (hc hy).2
  simpa using this

/-- Pair disjoint pieces through a shift g (source to target by right
multiplication). Robust inclusion for nearby shifts; source nearly covered. -/
theorem Patch.exists_pair (s t : Strip G) (P : Cell G → Prop) (hf : Cell.Fine P)
    (g : TimeGroup G) (hg : MapsTo (· * g) s.cell.set t.cell.set) (ε : ℝ) (hε : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (X : Patch I s) (Y : Patch I t),
      s.profile.mass - X.pack.profile.mass ≤ ε ∧
      (∀ k, P (X.cell k)) ∧ (∀ k, P (Y.cell k)) ∧
      ∀ᶠ u in 𝓝 g, ∀ k, MapsTo (· * u) (closure (X.cell k).set) (Y.cell k).set := by
  obtain ⟨D, hD⟩ := s.cell.exists_subdivision (fine P hf g)
  let Y : Patch D.ι t := {
    cell k := (D.part k).right g
    subset k y hy := by
      have : y * g⁻¹ * g ∈ t.cell.set := hg (D.subset k hy)
      simpa using this
    disjoint := fun _ _ ne => (D.disjoint ne).preimage _
  }
  let n : ℝ := Fintype.card D.ι
  have hn : 0 < n + 1 := by unfold n; positivity
  let δ := ε / (n + 1)
  have hδ := div_pos hε hn
  choose c hc hsub using fun k => (D.part k).exists_trim
    (sub_lt_self _ (div_pos hδ s.pos))
  let X : Patch D.ι s := {
    cell := c
    subset k := subset_closure.trans ((hsub k).trans (D.subset k))
    disjoint := fun _ _ ne => (D.disjoint ne).mono
      (subset_closure.trans (hsub _)) (subset_closure.trans (hsub _))
  }
  refine ⟨_, inferInstance, X, Y, ?_, fun k => (hD k).2 _ (hsub k), fun k => (hD k).1, ?_⟩
  · let B := D.pack (fun _ => s.age) (fun _ => s.pos)
    have mass : B.profile.mass = s.profile.mass := integral_congr_ae (D.pack_ae s.pos)
    rw [← mass, B.mass_profile, X.pack.mass_profile]
    change (∑ k : D.ι, (B.strip k).mass) - ∑ k : D.ι, (X.strip k).mass ≤ ε
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : D.ι, δ := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [Strip.mass_eq, Strip.mass_eq]
        change (D.part k).area * s.age - (c k).area * s.age ≤ δ
        rw [← sub_mul, ← le_div_iff₀ s.pos]
        exact (sub_lt_comm.mp (hc k)).le
      _ = n * δ := by simp [n]
      _ ≤ (n + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := mul_div_cancel₀ _ hn.ne'
  · refine eventually_all.mpr fun k => ?_
    exact (X.cell k).isCompact.eventually_forall_of_forall_eventually
      (fun y hy => (continuous_snd.mul continuous_fst).continuousAt
        ((Y.cell k).isOpen.mem_nhds (by
          change y * g * g⁻¹ ∈ (D.part k).set
          simpa using hsub k hy)))

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
