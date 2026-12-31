module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Edge.Blend
public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Covering a band of blend levels

In a complete ranked lattice, finite closed intervals covering the
threshold parameters yield an upper bound at their endpoints. One
cannot simply distribute a limiting cut over all exact parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Edge
open Filter Topology
open scoped RankMetric

variable {L : Type*} [CompleteLattice L]

lemma closed_ge (f : Score L) : Closed f.ge := f.ge_eq

lemma closed_iInf {ι : Sort*} {f : ι → ℝ → L} (h : ∀ i, Closed (f i)) :
    Closed (fun t => ⨅ i, f i t) := by
  refine closed_of_iff fun t x => ?_
  simp only [le_iInf_iff]
  exact ⟨fun hx s hs i => (hx i).trans ((h i).anti hs.le),
    fun hx i => (h i).iff.mpr (fun s hs => hx s hs i)⟩

variable {d e : ℝ → L} {t : ℝ}

lemma Closed.extend (hd : Closed d) {x} (h : ∀ ε : ℝ, 0 < ε → x ≤ d (t-ε)) :
    x ≤ d t := hd.iff.mpr fun _ hs => by simpa using h _ (sub_pos.mpr hs)

variable [Ranked L] [CutOK L]

lemma Closed.tendsto_tick [MetricSpace L] [RankMetric L] (hd : Closed d) (t : ℝ) :
    Tendsto (fun n => d (tick t n)) atTop (𝓝 (d t)) := by
  rw [hd.tick_eq t]
  exact tendsto_atTop_iInf (hd.anti.comp_monotone (tick_strict t).monotone)

lemma Closed.sup (hd : Closed d) (he : Closed e) : Closed (fun s => d s ⊔ e s) := by
  let := Ranked.metricSpace L
  intro t
  rw [close_tick (fun _ _ h => sup_le_sup (hd.anti h) (he.anti h))]
  exact tendsto_nhds_unique ((hd.tendsto_tick t).sup_nhds (he.tendsto_tick t))
    (tendsto_atTop_iInf (fun _ _ h => sup_le_sup (hd.anti ((tick_strict t).monotone h))
      (he.anti ((tick_strict t).monotone h))))

variable {ι : Type*} [Finite ι]

lemma closed_iSup {f : ι → ℝ → L} (h : ∀ i, Closed (f i)) :
    Closed (fun t => ⨆ i, f i t) := by
  classical
  have hh (s : Finset ι) : Closed (fun t => s.sup fun i => f i t) := by
    induction s using Finset.induction_on with
    | empty => exact closed_const _
    | @insert i s _ ih =>
      simp only [Finset.sup_insert]
      exact (h i).sup ih
  let := Fintype.ofFinite ι
  simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using hh Finset.univ

lemma blend_cover (hd : Closed d) (he : Closed e) {A B : ℝ} (hab : A ≤ B)
    (hD : ∀ s > B, d s = ⊥) (hE : ∀ t > -A, e t = ⊥)
    (l r : ι → ℝ) (cov : ∀ z ∈ Set.Icc A B, ∃ i, z ∈ Set.Icc (l i) (r i)) :
    blend d e 0 ≤ ⨆ i, d (l i) ⊓ e (-r i) := by
  let f t := ⨆ i, d (t - -l i) ⊓ e (t - r i)
  have hf : Closed f := closed_iSup fun i => (hd.shift _).inf (he.shift _)
  suffices blend d e 0 ≤ f 0 by simpa [f]
  refine hf.iff.mpr fun u hu => blend_le_of hu fun s t hst => ?_
  rcases le_or_gt s B with hs|hs
  · rcases le_or_gt t (-A) with ht|ht
    · obtain ⟨i,h₁,h₂⟩ := cov (max s A) ⟨le_max_right ..,max_le hs hab⟩
      have hl : u - -l i ≤ s := by
        rcases le_max_iff.mp h₁ with h|h <;> linarith
      have hr : u - r i ≤ t := by linarith [(le_max_left _ _).trans h₂]
      exact le_iSup_of_le i (inf_le_inf (hd.anti hl) (he.anti hr))
    · rw [hE _ ht, inf_bot_eq]
      exact bot_le
  · rw [hD _ hs, bot_inf_eq]
    exact bot_le

end Edge

end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
