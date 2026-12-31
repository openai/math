module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.LinkChange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Venue.Width

/-!
# Limit by varying edges one at a time

Strengthen induction to all width sequences tending to any target widths.
This cooperates with our perturbation lemma (for a small but *fixed* bump
on one side of the comparison).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cen

open ArithmeticIntersections Arith TimeGroup Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R]
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {p : PrimePlaces R} {s : Sample p G}
variable [T2Space G] [SecondCountableTopology G]
variable [KernelAPI]

open Ctx

variable {T U V : Room R} {I : Type} [LinearOrder I] [Fintype I]

namespace Venue

variable [HighAPI]
variable (B : Venue s T I) (hn : T.Neutral)
include hn

lemma convergence {M : Source s} (hc : Comparison M)
    (k : I → ℝ) (P : Link I → LProfile G)
    {α : Type} {l : Filter α}
    (N : α → I → Source s) (w : α → I → ℝ) (Q : α → Link I → LProfile G)
    (hw : Tendsto w l (𝓝 k))
    (hQ : ∀ i, ∃ err : α → ℝ, Tendsto err l (𝓝 0) ∧
      ∀ᶠ n in l, Close M (Q n i) (P i) (err n)) :
    Tendsto (fun n => B.volume (N n) (w n) (Q n)) l
      (𝓝 (B.volume (fun _ => M) k P)) := by
  let V := B.volume fun _ => M
  let mix (S : Finset (Link I)) n i := if i ∈ S then Q n i else P i
  suffices ∀ S, Tendsto (fun n => V (w n) (mix S n)) l (𝓝 (V k P)) by
    refine (this Finset.univ).congr (fun n => ?_)
    rw [show mix Finset.univ n = Q n by ext i; simp [mix]]
    exact B.volume_eq hn ..
  intro S
  induction S using Finset.induction_on generalizing w k with
  | empty =>
      rw [show mix ∅ = fun _ => P by ext n i; simp [mix]]
      exact B.tendsto_fixed hn P _ hw
  | @insert i S hi ih =>
      obtain ⟨err,he,hclose⟩ := hQ i
      let old := mix S
      let new := mix (insert i S)
      have away n d (h : d ≠ i) : old n d = new n d := by simp [old,new,mix,h]
      have close' : ∀ᶠ n in l, Close M (new n i) (old n i) (err n) := by
        simpa [old,new,mix,hi] using hclose
      let fac δ n := 1 - err n / δ / δ
      have hf δ : Tendsto (fac δ) l (𝓝 1) := by
        simpa using (((he.div_const δ).div_const δ).const_sub 1)
      apply tendsto_order.2
      constructor
      · intro a ha
        have hb : Tendsto (fun δ => V (k - bump i δ) P) (𝓝[>] 0) (𝓝 (V k P)) :=
          B.tendsto_fixed hn P _ (by simpa using (tendsto_bump i).const_sub k)
        obtain ⟨δ, hval : a < _, hδ : 0 < δ⟩ :=
          ((hb.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
        have ht : Tendsto (fun n => fac δ n * V (w n - bump i δ) (old n)) l
            (𝓝 (V (k - bump i δ) P)) := by
          simpa using (hf δ).mul (ih _ _ (hw.sub_const (bump i δ)))
        filter_upwards [ht.eventually (lt_mem_nhds hval), close'] with n hn' hn''
        refine lt_of_lt_of_le hn' ?_
        simpa only [sub_add_cancel] using
          B.change hn hc i (away n) hn''.pays hδ (w n - bump i δ)
      · intro a ha
        have hb : Tendsto (fun δ => V (k + bump i δ) P) (𝓝[>] 0) (𝓝 (V k P)) :=
          B.tendsto_fixed hn P _ (by simpa using (tendsto_bump i).const_add k)
        obtain ⟨δ, hval : _ < a, hδ : 0 < δ⟩ :=
          ((hb.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
        have ht : Tendsto (fun n => V (w n + bump i δ) (old n) / fac δ n) l
            (𝓝 (V (k + bump i δ) P)) := by
          simpa using! (ih _ _ (hw.add_const (bump i δ))).div (hf δ) one_ne_zero
        filter_upwards [ht.eventually (gt_mem_nhds hval), close',
          (hf δ).eventually (lt_mem_nhds zero_lt_one)] with n hn' hn'' hfac
        refine lt_of_le_of_lt ((le_div_iff₀' hfac).mpr ?_) hn'
        exact B.change hn hc i (fun d h => (away n d h).symm) hn''.paid hδ (w n)

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
