module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Invariant averaging of arbitrary nonnegative extended real functions

Used for Paper 9 width-averaged gap. On a discrete abelian group,
existence via convolution by geometric weights: instead of a small
boundary mass estimate, enforce *multiplicative* approximate invariance
for any finite list of translations. This avoids truncations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Filter Topology
open scoped ENNReal

namespace InvariantMean

variable {G : Type*} [AddCommGroup G]

private def tr (t : G) (f : G → ℝ≥0∞) : G → ℝ≥0∞ := fun x => f (x + t)

private def Balance (m : (G → ℝ≥0∞) → ℝ≥0∞) (t : G) (r : ℝ≥0∞) :=
  ∀ f, r * m (tr t f) ≤ m f

private abbrev Request (G : Type*) := G × Set.Iio (1 : ℝ≥0∞)

private theorem finite (s : Finset (Request G)) :
    ∃ m : (G → ℝ≥0∞) → ℝ≥0∞,
      (∀ a, m (fun _ => a) = a) ∧ Monotone m ∧
      (∀ f g, m (f + g) = m f + m g) ∧
      ∀ v ∈ s, Balance m v.1 v.2.1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun f => f 0, fun _ => rfl, fun _ _ h => h _, fun _ _ => rfl, by simp⟩
  | @insert v s _ ih =>
    rcases v with ⟨t, r, hr⟩
    change r < 1 at hr
    obtain ⟨m, hc, hm, ha, hs⟩ := ih
    let k (n : ℕ) := (1 - r) * r ^ n
    have sk : ∑' n, k n = 1 := by
      dsimp [k]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric,
        ENNReal.mul_inv_cancel (tsub_pos_of_lt hr).ne' (by simp)]
    let avg (f) := ∑' n, k n * m (tr (n • t) f)
    refine ⟨avg, ?_, ?_, ?_, ?_⟩
    · intro a
      change ∑' n, k n * m (fun _ => a) = a
      rw [hc, ENNReal.tsum_mul_right, sk, one_mul]
    · intro f g h
      exact ENNReal.tsum_le_tsum fun _ => mul_le_mul_right (hm (fun _ => h _)) _
    · intro f g
      dsimp [avg]
      rw [← ENNReal.tsum_add]
      exact tsum_congr fun n => by rw [← mul_add, ← ha]; rfl
    · intro v hv f
      dsimp [avg]
      rw [← ENNReal.tsum_mul_left]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · calc
          _ = ∑' n, k (n + 1) * m (tr ((n + 1) • t) f) := by
            refine tsum_congr fun n => ?_
            rw [← mul_assoc]
            congr 1
            · change r * k n = _
              dsimp [k]
              rw [pow_succ]; ac_rfl
            · congr 1; ext; simp [tr, add_smul, add_assoc]
          _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective
            (fun n => k n * m (tr (n • t) f))
      · refine ENNReal.tsum_le_tsum fun n => ?_
        rw [mul_left_comm]
        refine mul_le_mul_right ?_ _
        have he : tr (n • t) (tr v.1 f) = tr v.1 (tr (n • t) f) := by
          ext
          simp [tr, add_right_comm]
        rw [he]
        exact hs v hv _

/-- Existence of the invariant mean. -/
theorem exists_mean (G : Type*) [AddCommGroup G] :
    ∃ m : (G → ℝ≥0∞) → ℝ≥0∞,
      (∀ a, m (fun _ => a) = a) ∧ Monotone m ∧
      (∀ f g, m (f + g) = m f + m g) ∧
      ∀ t f, m (fun x => f (x + t)) = m f := by
  classical
  choose a ac am aa ab using (finite (G := G))
  let u : Ultrafilter (Finset (Request G)) := Ultrafilter.of atTop
  let m f := (u.map (fun s => a s f)).lim
  have h (f) : Tendsto (fun s => a s f) u (𝓝 (m f)) :=
    (u.map _).le_nhds_lim
  refine ⟨m, fun c => tendsto_nhds_unique (h _) ?_, fun f g hfg =>
    le_of_tendsto_of_tendsto' (h f) (h g) (fun s => am s hfg),
    fun f g => tendsto_nhds_unique (h _) ?_, ?_⟩
  · simpa only [ac] using tendsto_const_nhds
  · simpa only [aa] using (h f).add (h g)
  have bound (t : G) (f) : m (tr t f) ≤ m f := by
    let K := Set.Iio (1 : ℝ≥0∞)
    have top : ⨆ k : K, k.val = 1 :=
      le_antisymm (iSup_le fun k => k.2.le) (le_of_forall_lt_imp_le_of_dense fun k hk =>
        le_iSup (fun k : K => k.val) ⟨k, hk⟩)
    rw [← one_mul (m (tr t f)), ← top, ENNReal.iSup_mul]
    refine iSup_le fun k => ?_
    refine le_of_tendsto_of_tendsto (ENNReal.Tendsto.const_mul (h _) ?_) (h f) ?_
    · exact .inr ((show k.val < 1 from k.2).trans ENNReal.one_lt_top).ne
    · exact Ultrafilter.of_le atTop <| eventually_atTop.2
        ⟨{(t, k)}, fun s hs => ab s _ (hs (Finset.mem_singleton_self _)) f⟩
  intro t f
  have cancel : tr (-t) (tr t f) = f := by ext; simp [tr]
  have h := bound (-t) (tr t f)
  rw [cancel] at h
  exact le_antisymm (bound t f) h

end InvariantMean

namespace InvariantMean

/-- Mean with translation invariance, extending limits along an approach. -/
structure Average (G : Type*) [AddCommGroup G] where
  val : (G → ℝ≥0∞) → ℝ≥0∞
  const (a) : val (fun _ => a) = a
  mono : Monotone val
  add (f g) : val (f + g) = val f + val g
  shift (t f) : val (fun x => f (x + t)) = val f

theorem exists_average {G : Type*} [AddCommGroup G] {α : Type*}
    (l : Filter α) [l.NeBot] (d : α → G) :
    ∃ A : Average G, ∀ f a,
      (∀ x, Tendsto (fun t => f (d t + x)) l (𝓝 a)) → A.val f = a := by
  obtain ⟨m, hc, hm, ha, hs⟩ := exists_mean G
  let u := Ultrafilter.of l
  let q (f : G → ℝ≥0∞) x := (u.map (fun t => f (d t + x))).lim
  have tend (f) (x) : Tendsto (fun t => f (d t + x)) u (𝓝 (q f x)) :=
    (u.map _).le_nhds_lim
  have lim (f) (a) (h : ∀ x, Tendsto (fun t => f (d t + x)) l (𝓝 a)) :
      m (q f) = a := by
    have : q f = fun _ => a := funext fun x =>
      tendsto_nhds_unique (tend f x) ((h x).mono_left (Ultrafilter.of_le l))
    rw [this, hc]
  refine ⟨⟨fun f => m (q f), fun a => lim (fun _ => a) a (fun _ => tendsto_const_nhds),
    ?_, ?_, ?_⟩, lim⟩
  · exact fun f g h => hm fun x =>
      le_of_tendsto_of_tendsto' (tend f x) (tend g x) (fun _ => h _)
  · intro f g
    have : q (f + g) = q f + q g := funext fun x =>
      tendsto_nhds_unique (tend _ _) ((tend f x).add (tend g x))
    rw [this, ha]
  · intro t f
    have : q (fun x => f (x + t)) = fun x => q f (x + t) := by
      ext
      simp only [q, add_assoc]
    rw [this, hs]

end InvariantMean
end OAI.NumberTheory.Langlands.BlochKato
