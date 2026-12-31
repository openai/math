module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cen.Extract

/-!
# Continuity in widths and tape independence

Change one slot at a time. At fixed other slots, normalized rank depends only
on that slot's width, continuously and monotonically: query there.
Use width bracketing to combine coordinates.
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

open Function

variable [HighAPI]
variable (B : Venue s T I) (hn : T.Neutral) (P : Link I → LProfile G)
include hn

lemma one_cont (x : I → Slot s) (i : I) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧
      ∀ y : I → Slot s, (∀ j, j ≠ i → x j = y j) → B.rank y P = f (y i).w := by
  obtain ⟨U, hu, W, c, hc, h⟩ := B.one_seat P hn x i
  let g (q : Slot s) := rk (W.cut q) / q.mu
  have hg (q) : Tendsto (fun z => cap z U.space (W.opp z) q.w) (high G) (𝓝 (g q)) :=
    (laws s).query hu W q
  let slot (u : ℝ) := (x i).M.seat u
  refine ⟨fun u => g (slot u) / c, ?_, ?_, ?_⟩
  · apply Continuous.div_const
    let K : NNReal := ⟨U.space.rank, (rk_nonneg (⊤ : U.space.Cut)).trans_eq (Sb.rk_top _)⟩
    apply LipschitzWith.continuous (K := K)
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.dist_eq, mul_comm]
    exact le_of_tendsto' ((hg (slot u)).sub (hg (slot v))).abs fun z =>
      abs_cap_sub ..
  · intro u v huv
    exact div_le_div_of_nonneg_right
      (le_of_tendsto_of_tendsto' (hg (slot u)) (hg (slot v)) fun _ =>
        cap_monotone _ _ _ huv) hc.le
  · intro y hy
    exact (h y hy).trans (congrArg (· / c) (tendsto_nhds_unique (hg (y i)) (hg (slot _))))

lemma rank_le (x y : I → Slot s) (i : I)
    (h : ∀ j, j ≠ i → x j = y j) (hw : (x i).w ≤ (y i).w) :
    B.rank x P ≤ B.rank y P := by
  obtain ⟨f, _, hm, hf⟩ := B.one_cont hn P x i
  rw [hf y h, hf x (by simp)]
  exact hm hw

lemma tendsto_rank {α : Type} {l : Filter α}
    (y : α → I → Slot s) (x : I → Slot s)
    (hx : ∀ i, Tendsto (fun n => (y n i).w) l (𝓝 (x i).w)) :
    Tendsto (fun n => B.rank (y n) P) l (𝓝 (B.rank x P)) := by
  suffices ∀ S : Finset I, (∀ n j, j ∉ S → y n j = x j) →
      Tendsto (fun n => B.rank (y n) P) l (𝓝 (B.rank x P)) from
    this Finset.univ (by simp)
  intro S hS
  induction S using Finset.induction_on generalizing y x with
  | empty =>
      have h : y = fun _ => x := funext fun n => funext fun j => hS n j (by simp)
      rw [h]; exact tendsto_const_nhds
  | @insert i S _ ih =>
      obtain ⟨f, hc, _, hf⟩ := B.one_cont hn P x i
      let fixAt u (z : I → Slot s) := update z i ((x i).M.seat u)
      have width u z : (fixAt u z i).w = u := by simp [fixAt, Source.seat]
      have away u z j (h : j ≠ i) : fixAt u z j = z j := update_of_ne h _ _
      have ih' u : Tendsto (fun n => B.rank (fixAt u (y n)) P) l (𝓝 (f u)) := by
        have hv : B.rank (fixAt u x) P = f u := by
          rw [hf _ (fun j h => (away _ _ _ h).symm), width]
        rw [← hv]
        apply ih
        · intro j
          by_cases h : j = i
          · simp only [h, width]
            exact tendsto_const_nhds
          simpa only [away _ _ _ h] using hx j
        · intro n j hj
          by_cases h : j = i
          · simp [h, fixAt]
          rw [away _ _ _ h, away _ _ _ h, hS n j (by simp [h, hj])]
      rw [hf x (by simp)]
      apply tendsto_order.2
      constructor
      · intro a ha
        have ht : Tendsto f (𝓝[<] (x i).w) _ := (hc.tendsto _).mono_left nhdsWithin_le_nhds
        obtain ⟨u, hu, hu' : u < _⟩ :=
          ((ht.eventually (lt_mem_nhds ha)).and self_mem_nhdsWithin).exists
        filter_upwards [(ih' u).eventually (lt_mem_nhds hu),
          (hx i).eventually (lt_mem_nhds hu')] with n hn' hwidth
        refine lt_of_lt_of_le hn' (B.rank_le hn P _ _ i (away _ _) ?_)
        rw [width]; exact le_of_lt hwidth
      · intro a ha
        have ht : Tendsto f (𝓝[>] (x i).w) _ := (hc.tendsto _).mono_left nhdsWithin_le_nhds
        obtain ⟨u, hu, hu' : _ < u⟩ :=
          ((ht.eventually (gt_mem_nhds ha)).and self_mem_nhdsWithin).exists
        filter_upwards [(ih' u).eventually (gt_mem_nhds hu),
          (hx i).eventually (gt_mem_nhds hu')] with n hn' hwidth
        refine lt_of_le_of_lt (B.rank_le hn P _ _ i (fun j h => (away _ _ j h).symm) ?_) hn'
        rw [width]; exact le_of_lt hwidth

lemma tendsto_fixed {α : Type} {l : Filter α}
    (M : I → Source s) {w : α → I → ℝ} {k : I → ℝ} (hw : Tendsto w l (𝓝 k)) :
    Tendsto (fun n => B.volume M (w n) P) l (𝓝 (B.volume M k P)) :=
  B.tendsto_rank hn P _ _ (fun i => (tendsto_pi_nhds.mp hw i).add_const _)

lemma volume_eq (M N : I → Source s) (k : I → ℝ) :
    B.volume M k P = B.volume N k P := by
  apply tendsto_nhds_unique (l := pure ()) tendsto_const_nhds
  exact B.tendsto_rank hn P _ _ (fun i => tendsto_const_nhds)

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Cen
