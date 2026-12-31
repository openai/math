module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cell.Subdivision
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MPSmall
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS
import OAI.NumberTheory.Langlands.RawPP.Height.HeightBasic
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Weak fees on all cells
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} [LinearOrder ι] {S : Space} (T : Forum G ι S)

private def Has (p : Pack) (j : ι) (f : Profile G) (u r : ℝ) : Prop :=
  ∃ X, p.size * dist (T.slot p (.single j f)) X ≤ u ∧ T.gauge j X ≤ ENNReal.ofReal r

private theorem join {κ : Type} (p : Pack) (j : ι) (f : κ → Profile G) (u r : κ → ℝ)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, Has T p j (f i) (u i) (r i))
    (s : Finset κ) :
    Has T p j (s.sup f) (s.sum u) (s.sum r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change Has T p j 0 0 0
    exact ⟨⊥, by simp [T.mds.zero], by simp⟩
  | @insert i s e ih =>
    rw [Finset.sup_insert, Finset.sum_insert e, Finset.sum_insert e]
    obtain ⟨X, hx, bx⟩ := h i
    obtain ⟨Y, hy, by'⟩ := ih
    refine ⟨X ⊔ Y, ?_, ?_⟩
    · rw [MP.single_sup, T.slot_sup]
      apply le_trans _ (add_le_add hx hy)
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right dist_nonneg).trans (dist_sup_add_dist_inf ..))
        p.size_pos.le
    · rw [ENNReal.ofReal_add (hr i) (Finset.sum_nonneg (fun i _ => hr i))]
      exact ((T.gauge j).sup_le ..).trans (add_le_add bx by')

theorem Forum.weak_any [T2Space G] (h : T.Weak) (p : Pack) (c : Cell G)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ j : ι,
      ∃ X, p.size * dist (T.slot p (.single j (c.strip a))) X ≤ a * ε ∧
        T.gauge j X ≤ ENNReal.ofReal ((c.strip a).moment + a * ε) := by
  obtain ⟨D, gd⟩ := c.exists_subdivision (T.fine p 1)
  let n : ℝ := Fintype.card D.ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  let δ := ε / (n + 1)
  have hd : 0 < δ := by positivity
  filter_upwards [eventually_mem_nhdsWithin, eventually_all.mpr
    (fun i => h p _ (gd i) δ hd)] with a ha b j
  have ha : 0 < a := ha
  let B := D.pack (fun _ => a) (fun _ => ha)
  have k := join T p j (fun i => (B.strip i).profile) (fun _ => a * δ)
    (fun i => (B.strip i).profile.moment + a * δ)
    (fun i => add_nonneg (Profile.moment_nonneg _) (mul_pos ha hd).le)
    (fun i => b i j) Finset.univ
  rw [← B.profile_eq_sup, Finset.sum_add_distrib, ← B.moment_profile, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at k
  have mo : B.profile.moment = (c.strip a).moment :=
    integral_congr_ae ((D.pack_ae ha).mono fun _ hx => congrArg (_ * ·) hx)
  have eq : T.slot p (.single j B.profile) = T.slot p (.single j (c.strip a)) := by
    apply dist_le_zero.mp
    apply (mul_le_mul_iff_right₀ p.size_pos).mp
    rw [mul_zero]
    apply (T.mds.interp p).dist_le _ _ |>.trans
    rw [MP.dist_single]
    apply le_of_eq
    rw [Profile.dist_eq_zero_iff]
    exact D.pack_ae ha
  have small : n * (a * δ) ≤ a * ε := by
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha.le
    -- n δ ≤ ε
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
      (mul_div_cancel₀ ε (by positivity : n + 1 ≠ 0)).le
  rw [mo] at k
  rw [← eq]
  obtain ⟨X, hx, bx⟩ := k
  exact ⟨X, hx.trans small, bx.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl small))⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
