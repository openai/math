module
import Mathlib.Topology.Algebra.Group.ContinuousDiv
public import OAI.NumberTheory.BSD.RADCOM.Rank.On.Window

/-!
# Finite character for common lower bounds of large rank
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.IsRankOn
open OrderDual Set Filter Topology

variable {L : Type*} [Lattice L] [SupSet L] [InfSet L] {a b : L} {r : L → ℝ}
  (h : IsRankOn a b r)
include h

theorem tendsto_rank_iSup {ι : Type*} [Preorder ι] [Nonempty ι] {f : ι → L}
    (hf : ∀ i, f i ∈ Icc a b) (mono : Monotone f) :
    Tendsto (fun i => r (f i)) atTop (𝓝 (r (⨆ i, f i))) := by
  have t := h.tendsto_of_lub hf (h.iSup_mem hf) mono
    (h.lub (range_nonempty _) (range_subset_iff.mpr hf))
  have e : r (⨆ i, f i) - 0 = r (⨆ i, f i) := sub_zero _
  rw [← e]
  apply (t.const_sub (r (⨆ i, f i))).congr
  intro i
  rw [rankDist, inf_eq_left.mpr (h.le_iSup hf i),
    sup_eq_right.mpr (h.le_iSup hf i), sub_sub_cancel]

theorem tendsto_rank_iInf {ι : Type*} [Preorder ι] [Nonempty ι] {f : ι → L}
    (hf : ∀ i, f i ∈ Icc a b) (anti : Antitone f) :
    Tendsto (fun i => r (f i)) atTop (𝓝 (r (⨅ i, f i))) := by
  have t : Tendsto (fun i => -r (f i)) atTop (𝓝 (-r (⨅ i, f i))) :=
    h.dual.tendsto_rank_iSup (f := fun i => toDual (f i))
      (fun i => dual_mem_Icc (hf i)) anti
  simpa only [neg_neg] using t.neg

/-- Upper semicontinuity along a directed net, with the limit replaced by
a cut satisfying every eventual constant upper bound. -/
theorem exists_upper_limit {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {f : ι → L} (hf : ∀ i, f i ∈ Icc a b) :
    ∃ x ∈ Icc a b,
      (∀ y, (∀ᶠ i in atTop, f i ≤ y) → x ≤ y) ∧
      ∀ c, (∀ᶠ i in atTop, c ≤ r (f i)) → c ≤ r x := by
  let g (i : ι) := ⨆ j : Ici i, f j
  have hg (i) : g i ∈ Icc a b := h.iSup_mem (fun _ => hf _)
  have le {i j} (hij : i ≤ j) : f j ≤ g i :=
    h.le_iSup (f := fun j : Ici i => f j) (fun _ => hf _) ⟨j,hij⟩
  have anti : Antitone g := fun _ _ hij => h.iSup_le (fun _ => hf _)
    (fun j => le (hij.trans j.property))
  refine ⟨⨅ i, g i, h.iInf_mem hg, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := eventually_atTop.mp hy
    exact (h.iInf_le hg i).trans (h.iSup_le (fun _ => hf _) (fun j => hi _ j.property))
  · intro c hc
    exact ge_of_tendsto (h.tendsto_rank_iInf hg anti)
      (hc.mono fun i hci => hci.trans (h.mono (hf i) (hg i) (le le_rfl)))

theorem exists_lower_bound {ι : Type*} (f : ι → L) (c : ℝ)
    (hfin : ∀ s : Finset ι, ∃ x ∈ Icc a b, (∀ i ∈ s, x ≤ f i) ∧ c ≤ r x) :
    ∃ x ∈ Icc a b, (∀ i, x ≤ f i) ∧ c ≤ r x := by
  classical
  choose x hx le ge using hfin
  obtain ⟨y,hy,h₁,h₂⟩ := h.exists_upper_limit hx
  refine ⟨y,hy,fun i => h₁ _ ?_, h₂ _ (.of_forall ge)⟩
  exact (eventually_ge_atTop ({i} : Finset ι)).mono fun s hs => le s i (hs (by simp))

end OAI.NumberTheory.BSD.RADCOM.IsRankOn
