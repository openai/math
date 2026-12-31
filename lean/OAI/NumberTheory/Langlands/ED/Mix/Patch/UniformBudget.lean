module

public import OAI.NumberTheory.Langlands.ED.Mix.Patch
import OAI.NumberTheory.Langlands.UFrame.Saturation
import Mathlib.Tactic.Linarith

/-! # Taking mixed inequalities to the limit -/

public section

namespace OAI.NumberTheory.Langlands.ED.Mix.Patch

open ArithmeticIntersections Filter Topology

variable {I : Type} {U : UFrame I} [U.CI]

private theorem uniform_chain {K : Type} [Nonempty K] (P : I → K → ℕ → Prop)
    (mono : ∀ i k, Monotone (P i k))
    (h : ∀ k : I → K, ∃ n, ∀ᶠ i in U.f, P i (k i) n) :
    ∃ n, ∀ᶠ i in U.f, ∀ k, P i k n := by
  by_contra bad
  have hh (n) : ∀ᶠ i in U.f, ∃ k, ∀ m < n, ¬ P i k m := by
    have e : ∀ᶠ i in U.f, ¬ ∀ k, P i k n :=
      Ultrafilter.eventually_not.mpr fun g => bad ⟨n,g⟩
    exact e.mono fun i k =>
      (not_forall.mp k).imp fun x f m hm g => f (mono i x hm.le g)
  obtain ⟨k,hk⟩ := U.saturation_nat (P := fun i n k => ¬ P i k n) hh
  obtain ⟨n,hn⟩ := h k
  exact Ultrafilter.eventually_not.mp (hk n) hn

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]
  {R : I → Arith} {X : ∀ i, Z → Patch (R i)}
  {u : ℝ} {d : Z → ℝ} (hc : Continuous d)
  (h : ∀ {z : I → Z} {r}, Tendsto z U.f (𝓝 r) →
    IsCompact (closure (Set.range z)) → Sound U (fun i => X i (z i)) u (d r))
include h hc

theorem uniform_budget {K : Set Z} (hk : IsCompact K) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ i in U.f, ∀ z ∈ K, (X i z).Budget n (u + δ) (d z + ε) := by
  rcases K.eq_empty_or_nonempty with rfl | kne
  · exact ⟨0,fun _ _ => .of_forall fun _ z hz => hz.elim⟩
  have := kne.to_subtype
  have step (z : I → K) :
      ∃ r, Tendsto (fun i => d (z i)) U.f (𝓝 (d r)) ∧ Sound U (fun i => X i (z i)) u (d r) := by
    have cl := closure_minimal (Set.range_subset_iff.mpr (fun i => (z i).property)) hk.isClosed
    obtain ⟨r,_,hr⟩ := hk.ultrafilter_le_nhds' (U.ultra.map fun i => (z i : Z))
      (show ∀ᶠ i in U.f, (z i : Z) ∈ K from .of_forall fun i => (z i).property)
    exact ⟨r,hc.continuousAt.tendsto.comp hr, h hr (hk.of_isClosed_subset isClosed_closure cl)⟩
  let P (i) (z : K) (n : ℕ) := (X i z).Budget n (X i z).rank (d z + ε)
  have mono (i z) : Monotone (P i z) :=
    fun _ _ le t => t.mono (Nat.cast_le.mpr le) le_rfl le_rfl (Nat.cast_nonneg _)
  have seq (z : I → K) : ∃ n, ∀ᶠ i in U.f, P i (z i) n := by
    obtain ⟨r,ht,hs⟩ := step z
    obtain ⟨n,hb⟩ := hs.budget _ (half_pos he)
    obtain ⟨m,hm⟩ := exists_nat_gt n
    refine ⟨m, ?_⟩
    filter_upwards [hb,ht.eventually_const_lt (sub_lt_self _ (half_pos he))] with i a b
    exact a.mono hm.le le_rfl (by linarith) (Nat.cast_nonneg _)
  obtain ⟨n,hn⟩ := uniform_chain P mono seq
  refine ⟨n,fun δ hδ => ?_⟩
  have rk : ∀ᶠ i in U.f, ∀ z : K, (X i z).rank < u + δ := by
    refine U.eventually_forall.mpr fun z => ?_
    obtain ⟨_,_,hs⟩ := step z
    exact hs.rank.eventually_lt_const (lt_add_of_pos_right _ hδ)
  exact (hn.and rk).mono fun i ⟨a,b⟩ z hz =>
    (a ⟨z,hz⟩).mono le_rfl (b ⟨z,hz⟩).le le_rfl (Nat.cast_nonneg _)

theorem uniform_compare {K : Set Z} (hk : IsCompact K)
    {Y : ∀ i, Patch (R i)} {s t : ℝ} (hy : Sound U Y s t)
    (m a b C : ℝ) (hu : 0 ≤ u)
    (cost : ∀ (i) (n v ε : ℝ), 0 ≤ n → 0 ≤ v → 0 < ε →
      (∀ z ∈ K, (X i z).Budget n v (d z + ε)) →
      (Y i).rank ≤ m * v ∧
        (Y i).d ≤ ↑(v * a + (b + ε * m) + (n+C) * (m * v - (Y i).rank))) :
    s ≤ m * u ∧ (s = m * u → t ≤ u * a + b) := by
  have pos (x : ℝ) : ∀ᶠ δ in 𝓝[>] x, x < δ := self_mem_nhdsWithin
  have step (ε : ℝ) (he : 0 < ε) :
      s ≤ m * u ∧ (s = m * u → t ≤ u * a + (b + ε * m)) := by
    obtain ⟨n,hn⟩ := uniform_budget hc h hk he
    let q (v r : ℝ) := v * a + (b + ε * m) + (n+C) * (m * v - r)
    have up : ∀ᶠ v in 𝓝[>] u, s ≤ m * v ∧ t ≤ q v s := by
      filter_upwards [pos u] with v hv
      have hδ := hn _ (sub_pos.mpr hv)
      rw [add_sub_cancel] at hδ
      have e := hδ.mono fun i h => cost i _ v _ (Nat.cast_nonneg _) (hu.trans hv.le) he h
      refine ⟨le_of_tendsto hy.rank (e.mono fun _ p => p.1), ?_⟩
      have cq : Continuous (fun r => (q v r : EReal)) :=
        EReal.continuous_coe_iff.mpr (by unfold q; fun_prop)
      exact EReal.coe_le_coe_iff.mp (le_of_tendsto_of_tendsto hy.degree
        (cq.continuousAt.tendsto.comp hy.rank) (e.mono fun _ p => p.2))
    refine ⟨ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds
      ((continuous_const.mul continuous_id).tendsto u)) (up.mono fun _ p => p.1), ?_⟩
    have cq : Continuous (fun v => q v s) := by unfold q; fun_prop
    have lim := ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (cq.tendsto u))
      (up.mono fun _ p => p.2)
    intro e
    simpa [q,e] using lim
  refine ⟨(step 1 zero_lt_one).1, fun e => ?_⟩
  have cq : Continuous (fun ε => u * a + (b + ε * m)) := by fun_prop
  simpa using ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (cq.tendsto 0))
    ((pos 0).mono fun ε he => (step ε he).2 e)

end OAI.NumberTheory.Langlands.ED.Mix.Patch
