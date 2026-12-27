module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT.Midpoint
import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Set _root_.Filter Filter Topology

/-! # Geodesic convexity and strong minimization -/

variable {X : Type*} [MetricSpace X]

/-- Variance bound via strong convexity.

Here candidates can carry extra data beyond their location `g i`.
No closure assumption: the center is the limit of positions of a minimizing sequence.
-/
theorem exists_center [CompleteSpace X] {ι : Type*} [Nonempty ι]
    (g : ι → X) (f : ι → ℝ)
    (hb : BddBelow (range f))
    (h : ∀ i j t, t ∈ Icc (0:ℝ) 1 →
      ∃ k, f k ≤ (1-t)*f i + t*f j - t*(1-t)*dist (g i) (g j) ^ 2) :
    ∃ x : X, (∃ u : ℕ → ι, Tendsto (g ∘ u) atTop (𝓝 x) ∧
        Tendsto (f ∘ u) atTop (𝓝 (⨅ i, f i))) ∧
      ∀ i, (⨅ j, f j) + dist x (g i) ^ 2 ≤ f i := by
  let F := ⨅ i, f i
  obtain ⟨s,_,hs,hs'⟩ := exists_seq_tendsto_sInf (range_nonempty f) hb
  choose u hu using hs'
  have hf : Tendsto (fun n => f (u n)) atTop (𝓝 F) :=
    hs.congr (fun n => (hu n).symm)
  have bound (i j : ι) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      F ≤ (1-t)*f i + t*f j - t*(1-t)*dist (g i) (g j) ^ 2 := by
    obtain ⟨k,hk⟩ := h i j t ht
    exact ciInf_le_of_le hb k hk
  have hc : CauchySeq (fun n => g (u n)) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    have hp : F < F + ε^2/4 := lt_add_of_pos_right _ (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hf).2 _ hp)
    refine ⟨N, fun m hm n hn => (sq_lt_sq₀ dist_nonneg hε.le).mp ?_⟩
    linarith only [bound (u m) (u n) in_half, hN m hm, hN n hn]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, ⟨u,hx,hf⟩, fun i => ?_⟩
  have hl : Tendsto (fun t => F + (1-t)*dist x (g i)^2) (𝓝[>] 0)
      (𝓝 (F + dist x (g i)^2)) := by
    simpa using (((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_sub 1).mul_const
      (dist x (g i)^2)).const_add F

  apply le_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have h0 : F ≤ (1-t)*F + t*f i - t*(1-t)*dist x (g i) ^ 2 :=
    ge_of_tendsto' (((hf.const_mul _).add_const _).sub
      (((hx.dist tendsto_const_nhds).pow 2).const_mul _))
      (fun n => bound (u n) i ⟨ht.1.le,ht.2⟩)
  apply le_of_mul_le_mul_left _ ht.1
  linarith only [h0]

/-- Closed midpoint-stable subsets containing 0 and 1 contain [0,1]. -/
theorem interval_of_mid {s : Set ℝ} (h : IsClosed s)
    (h0 : 0 ∈ s) (h1 : 1 ∈ s)
    (hm : ∀ x ∈ s, ∀ y ∈ s, (x+y)/2 ∈ s) : Icc (0:ℝ) 1 ⊆ s := by
  have hmid : HasMid s := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨⟨(x+y)/2, hm x hx y hy⟩, ?_⟩
    change IsMix (1/2) x y ((x+y)/2)
    rw [IsMix, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      show x - (x+y)/2 = (x-y)/2 by ring, show (x+y)/2-y = (x-y)/2 by ring, abs_div]
    norm_num
    exact le_of_eq (by ring)
  intro t ht
  obtain ⟨⟨x,hx⟩,he⟩ := hmid.hasMix ht ⟨0,h0⟩ ⟨1,h1⟩
  change IsMix t 0 1 x at he
  rw [IsMix, Real.dist_eq, Real.dist_eq, Real.dist_eq] at he
  norm_num [abs_le] at he
  have : x = t := by linarith [he.1.2,he.2.1]
  exact this ▸ hx

section
variable [Busemann X]

/-- Geodesically convex subset. -/
structure MixClosed (s : Set X) : Prop where
  mix_mem : ∀ ⦃t : ℝ⦄, t ∈ Icc (0:ℝ) 1 → ∀ ⦃x y : X⦄, x ∈ s → y ∈ s → mix t x y ∈ s

attribute [class] MixClosed

namespace MixClosed
variable {s : Set X} {x y : X}

theorem mem (h : MixClosed s) (hx : x ∈ s) (hy : y ∈ s) (t : ℝ) :
    mix t x y ∈ s := by
  simpa using h.mix_mem (clip_mem t) hx hy

theorem mid_mem (h : MixClosed s) (hx : x ∈ s) (hy : y ∈ s) :
    mid x y ∈ s := h.mix_mem in_half hx hy

instance univ : MixClosed (univ : Set X) := ⟨fun _ _ _ _ _ _ => trivial⟩

theorem inter {t : Set X} (hs : MixClosed s) (ht : MixClosed t) :
    MixClosed (s ∩ t) :=
  ⟨fun _ h _ _ hx hy => ⟨hs.mix_mem h hx.1 hy.1, ht.mix_mem h hx.2 hy.2⟩⟩

theorem iInter {ι : Sort*} {f : ι → Set X} (h : ∀ i, MixClosed (f i)) :
    MixClosed (⋂ i, f i) :=
  ⟨fun _ ht _ _ hx hy => mem_iInter.mpr fun i =>
    (h i).mix_mem ht (mem_iInter.mp hx i) (mem_iInter.mp hy i)⟩

theorem closedBall (x : X) (r : ℝ) : MixClosed (Metric.closedBall x r) := by
  constructor
  intro t ht a b ha hb
  rw [Metric.mem_closedBall, dist_comm] at ha hb ⊢
  refine (dist_mix_le ht x a b).trans ?_
  linarith only [mul_le_mul_of_nonneg_left ha (in_flip ht).1, mul_le_mul_of_nonneg_left hb ht.1]

theorem closure (h : MixClosed s) : MixClosed (closure s) := by
  constructor
  intro t ht x y hx hy
  refine closure_minimal (t := (mix t x) ⁻¹' (_root_.closure s)) ?_ ?_ hy
  · intro b hb
    exact MapsTo.closure (f := fun a => mix t a b)
      (fun _ ha => h.mix_mem ht ha hb)
      (continuous_const.catMix continuous_id' continuous_const) hx
  · exact isClosed_closure.preimage (continuous_const.catMix continuous_const continuous_id')

theorem of_mid (hc : IsClosed s)
    (h : ∀ x ∈ s, ∀ y ∈ s, mid x y ∈ s) : MixClosed s := by
  constructor
  intro t ht x y hx hy
  let S := Icc (0:ℝ) 1 ∩ {t | mix t x y ∈ s}
  refine (interval_of_mid (s:=S) ?_ ?_ ?_ ?_ ht).2
  · exact isClosed_Icc.inter
      (hc.preimage (continuous_id'.catMix continuous_const continuous_const))
  · simpa [S]
  · simpa [S]
  · rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
    rw [show (a+b)/2=(1-1/2)*a+(1/2)*b by ring]
    refine ⟨in_combo ha hb in_half, ?_⟩
    simp only [_root_.Set.mem_ofPred]
    rw [← mix_mix ha hb in_half]
    exact h _ ha' _ hb'

instance [h : MixClosed s] : Busemann s where
  exists_mix ht x y := ⟨⟨_, h.mix_mem ht x.property y.property⟩, isMix_mix ht x.val y.val⟩
  dist_mix_mix_le ht := by
    intro x y z x' y' z' h h'
    exact Busemann.dist_mix_mix_le (X:=X) (z:=z.val) ht h h'

end MixClosed

@[simp] theorem coe_mix {s : Set X} [MixClosed s] (t : ℝ) (x y : s) :
    (mix t x y : s).val = mix t x.val y.val :=
  IsMix.unique (z:=(mix t x y : s).val) (isMix_mix_clip t x y)
    (clip_mem _) (isMix_mix_clip ..)

@[simp] theorem coe_mid {s : Set X} [MixClosed s] (x y : s) :
    (mid x y : s).val = mid x.val y.val := coe_mix ..

end

instance [CAT0 X] {s : Set X} [MixClosed s] : CAT0 s where
  exists_strong {t} ht x y := by
    refine ⟨mix t x y, fun a => ?_⟩
    simpa only [Subtype.dist_eq, coe_mix] using dist_mix_sq_le ht a.val x.val y.val

section
variable [Busemann X] {s : Set X} {f : X → ℝ}

/-- Minimize a lower semicontinuous strongly convex function. Domain need not
be closed if sublevels are closed. -/
theorem MixClosed.exists_min [CompleteSpace X]
    (hs : MixClosed s) (hne : s.Nonempty)
    (hb : BddBelow (f '' s))
    (hc : ∀ a, IsClosed {x | x ∈ s ∧ f x ≤ a})
    (h : ∀ x ∈ s, ∀ y ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      f (mix t x y) ≤ (1-t)*f x + t*f y - t*(1-t)*dist x y^2) :
    ∃ x ∈ s, ∀ y ∈ s, f x + dist x y^2 ≤ f y := by
  have := hne.to_subtype
  obtain ⟨x, ⟨u,hx,hf⟩, hu⟩ := exists_center (Subtype.val : s → X) (fun x => f x.val)
    (hb.mono (by rintro _ ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩))
    (fun x y t ht => ⟨⟨_,hs.mix_mem ht x.property y.property⟩,
      h _ x.property _ y.property _ ht⟩)
  have hg (a : ℝ) (ha : (⨅ x : s, f x.val) < a) : x ∈ s ∧ f x ≤ a := by
    apply (hc a).mem_of_tendsto hx
    filter_upwards [(tendsto_order.mp hf).2 a ha] with n hn using ⟨(u n).property, hn.le⟩
  refine ⟨x,(hg _ (lt_add_one _)).1, fun y hy => ?_⟩
  exact (add_le_add (le_of_forall_gt_imp_ge_of_dense (fun a ha => (hg a ha).2)) le_rfl).trans
    (hu ⟨y,hy⟩)

theorem exists_strong_min [CompleteSpace X] [Nonempty X]
    (hc : Continuous f) (hb : BddBelow (range f))
    (h : ∀ x y, ∀ t ∈ Icc (0:ℝ) 1,
      f (mix t x y) ≤ (1-t)*f x + t*f y - t*(1-t)*dist x y^2) :
    ∃ x, ∀ y, f x + dist x y^2 ≤ f y := by
  simpa using MixClosed.univ.exists_min (f:=f) univ_nonempty (by simpa)
    (fun a => by simpa using isClosed_le hc (continuous_const (y:=a)))
    (fun x _ y _ => h x y)

end

theorem MixClosed.exists_project [CAT0 X] [CompleteSpace X] {s : Set X}
    (hs : MixClosed s) (hc : IsClosed s) (hne : s.Nonempty) (x : X) :
    ∃ p ∈ s, ∀ y ∈ s, dist x p^2 + dist p y^2 ≤ dist x y^2 :=
  hs.exists_min (f:=fun y => dist x y^2) hne
    ⟨0, by rintro _ ⟨y,_,rfl⟩; exact sq_nonneg _⟩
    (fun _ => hc.inter (isClosed_le ((continuous_const.dist continuous_id').pow 2)
      continuous_const))
    (fun y _ z _ _ ht => dist_mix_sq_le ht x y z)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.CAT
