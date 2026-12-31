module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Put
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
import OAI.NumberTheory.Langlands.CutsGap

/-!
# Stage fee extends to every cell
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata

open scoped NNReal
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Space}
  {ι : Type} [LinearOrder ι] {T : Stage G ι S}
open _root_.MeasureTheory TimeGroup Filter Topology
variable (T) (p : Pack)

theorem len_join {K : Type} (s : Finset K) {a} (X : K → S.pred a) :
    S.len (s.sup X) ≤ ∑ k ∈ s, S.len (X k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sup_insert, Finset.sum_insert hk]
    exact (le_add_of_nonneg_right (S.mono.nonneg (X k ⊓ s.sup X))).trans
      ((S.len.sup_add_inf _ _).le.trans (add_le_add le_rfl ih))

theorem gauge_join (g : S.Gauge) {K : Type} (s : Finset K) {a} (X : K → S.pred a) :
    g (s.sup X) ≤ ∑ k ∈ s, g (X k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sup_insert, Finset.sum_insert hk]
    exact (g.sup_le _ _).trans (add_le_add le_rfl ih)

theorem fee [T2Space G] (c : Cell G) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, put T p j (c.strip a) ≤ X ∧
        p.size * S.len X ≤ (c.strip a).mass + a * ε ∧
        T.gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε) := by
  obtain ⟨D, hD⟩ := c.exists_subdivision (T.fine p 1)
  let n : ℝ := Fintype.card D.ι
  have hn : 0 < n + 1 := by unfold n; positivity
  let δ := ε / (n + 1)
  have hδ : 0 < δ := div_pos hε hn
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_all.mpr (fun i => T.fee p (D.part i) (hD i) δ hδ)] with a ha fee
  change 0 < a at ha
  have err : (∑ _ : D.ι, a * δ) ≤ a * ε := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ ha.le
    calc
      n * δ ≤ (n + 1) * δ := by gcongr; linarith
      _ = ε := mul_div_cancel₀ _ hn.ne'
  intro j
  let B := D.pack (fun _ => a) (fun _ => ha)
  have le : B.profile ≤ c.strip a :=
    B.profile_le (fun i x hx => by
      rw [c.strip_apply, indicator_of_mem (D.subset i hx)]
      exact le_max_left _ _)
  have hm : B.profile.mass = (c.strip a).mass :=
    integral_congr_ae (D.pack_ae ha)
  choose X hx hl hg using fun i => fee i j
  refine ⟨Finset.univ.sup X, ?_, ?_, ?_⟩
  · rw [← put_congr T p j le hm, put_pack]
    exact Finset.sup_le (fun i hi => (hx i).trans (Finset.le_sup (f := X) hi))
  · apply le_trans (mul_le_mul_of_nonneg_left (len_join _ X) p.size_pos.le)
    rw [Finset.mul_sum]
    apply le_trans (Finset.sum_le_sum (fun i _ => hl i))
    rw [Finset.sum_add_distrib, ← hm, B.mass_profile]
    exact add_le_add le_rfl err
  · apply (gauge_join _ _ X).trans
    apply le_trans (Finset.sum_le_sum (fun i _ => hg i))
    rw [← ENNReal.ofReal_sum_of_nonneg, Finset.sum_add_distrib]
    · apply ENNReal.ofReal_le_ofReal
      exact add_le_add (B.moment_profile.symm.le.trans (Profile.moment_le_moment le)) err
    · exact fun i _ => add_nonneg (Profile.moment_nonneg _) (mul_nonneg ha.le hδ.le)

end Strata
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
