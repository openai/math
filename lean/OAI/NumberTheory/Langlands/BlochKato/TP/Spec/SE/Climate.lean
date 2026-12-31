module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Normal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.Gap

/-!
# Measure inputs for SE

Abstract properties of intensity measure in momentum coordinates.
Side fee estimates used for shelling, and a scaling limit on boxes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open MeasureTheory Filter Topology

variable {ι : Type}

/-- Side fee estimates at fixed aspect. Any job of fee height k ≤ h,
on a plot restricted to r<h and to a positive-side tail or strip. -/
structure Temperate (μ : Measure (Mom ι)) (e : Aspect) (C : ℝ) : Prop where
  pos : 0 < C
  tail (j : Side ι) (s : Plot ι) {a k h t : ℝ} :
    0 < a → 0 < h → k ≤ h → 0 < t →
    (∀ ξ ∈ s.inside, rad ξ < h ∧ t < (side e j).val ξ) →
    s.fee μ a k ≤ C * h^2 / t^2
  strip (j : Side ι) (s : Plot ι) {a k h t u : ℝ} :
    0 < a → 0 < h → k ≤ h → 0 < t → t ≤ u →
    (∀ ξ ∈ s.inside, rad ξ < h ∧ (side e j).val ξ ∈ Set.Ioo t u) →
    s.fee μ a k ≤ C * h^2 * (u - t) / t^3

def walls (q : Rect ι) : Face ι → ℝ :=
  edges q.lo q.hi q.box

variable [Fintype ι]

def packetMass (μ : Measure (Mom ι)) (e : Aspect) (q : Rect ι) :=
  (block e (walls q)).mass μ 0

structure Climate (μ : Measure (Mom ι)) : Prop where
  side (e : Aspect) : ∃ C, Temperate μ e C
  scaling (e : Aspect) (q : Rect ι) {s a : ℝ} : 0 < s → a ≤ q.lo/s →
    (block e (fun j => walls q j / s)).mass μ a = packetMass μ e q
  zoom :
    ∃ (e : ℕ → Aspect) (m : ℕ → ℝ), Tendsto (fun n => (e n).val) atTop (𝓝 0) ∧
      (∀ n, 0 < m n) ∧
      ∀ q : Rect ι, Tendsto (fun n => packetMass μ (e n) q / m n) atTop (𝓝 q.mass)

theorem packet_rad {q : Rect ι} {e : Aspect} {ξ : Mom ι}
    (h : ξ ∈ (block e (walls q)).inside) : rad ξ ∈ Set.Ioo q.lo q.hi := by
  replace h := (inside_block ..).mp h
  constructor
  · simpa [normal, walls, edges] using h (none,false)
  · simpa [normal, walls, edges] using h (none,true)

theorem packet_region {q : Rect ι} {a : ℝ} (ha : a ≤ q.lo) (e : Aspect) :
    (block e (walls q)).region a = (block e (walls q)).inside := by
  ext ξ
  exact and_iff_right_of_imp (fun h => ha.trans_lt (packet_rad h).1)

theorem packet_fee {q : Rect ι} {a : ℝ} (ha : a ≤ q.lo)
    (μ : Measure (Mom ι)) (e : Aspect) (k : ℝ) :
    (block e (walls q)).fee μ a k =
      packetMass μ e q + k * μ.real (block e (walls q)).inside := by
  rw [Plot.fee, packetMass, Plot.mass, Plot.mass, packet_region ha, packet_region q.pos.le]

theorem Climate.choose {μ : Measure (Mom ι)} (h : Climate μ)
    {σ τ : Type*} [Fintype σ] [Fintype τ] {P : σ → Rect ι} {Q : τ → Rect ι}
    (hb : (∑ j, (Q j).mass) < ∑ i, (P i).mass)
    {d : ℝ} (hd : 0 < d) :
    ∃ e : Aspect, e.val < d ∧
      (∑ j, packetMass μ e (Q j)) < ∑ i, packetMass μ e (P i) := by
  obtain ⟨e,m,he,hm,hq⟩ := h.zoom
  have hlo := tendsto_finsetSum Finset.univ (fun j _ => hq (Q j))
  have hhi := tendsto_finsetSum Finset.univ (fun i _ => hq (P i))
  obtain ⟨n,hn,hn'⟩ := ((he.eventually (gt_mem_nhds hd)).and (hlo.eventually_lt hhi hb)).exists
  exact ⟨e n, hn, by simpa only [← Finset.sum_div, div_lt_div_iff_of_pos_right (hm n)] using hn'⟩

omit [Fintype ι] in
theorem Temperate.signed {μ : Measure (Mom ι)} {e : Aspect} {C : ℝ}
    (ht : Temperate μ e C)
    (j : Side ι) (s : Plot ι) {a k h t u d : ℝ}
    (ha : 0 < a) (hh : 0 < h) (hk : k ≤ h) (hd : 0 < d) (htu : t ≤ u)
    (hor : d ≤ t ∨ u ≤ -d)
    (hw : ∀ ξ ∈ s.inside, rad ξ < h ∧ (side e j).val ξ ∈ Set.Ioo t u) :
    s.fee μ a k ≤ C * h^2 * (u - t) / d^3 := by
  have := ht.pos
  have := sub_nonneg.mpr htu
  rcases hor with h₀|h₀
  · refine (ht.strip j s ha hh hk (hd.trans_le h₀) htu hw).trans ?_
    gcongr
  · have hd' : d ≤ -u := by linarith
    refine (ht.strip (flipSide j) s ha hh hk (hd.trans_le hd') (neg_le_neg htu) ?_).trans ?_
    · intro ξ hξ
      obtain ⟨hl,hlo,hhi⟩ := hw ξ hξ
      rw [side_flip, Ray.val_op]
      exact ⟨hl, neg_lt_neg hhi, neg_lt_neg hlo⟩
    · rw [neg_sub_neg]
      gcongr

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
