module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Kill
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Net

/-!
# Matched meshes

Build thin samples (`Kill`) from nets, with prescribed subfamily.
Given two compact surfaces and a patch identification, build a mesh
on each, agreeing on any prescribed compact subpatch.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

section
variable {S : Type} [MetricSpace S] [Surface S]
variable {T : Type} [MetricSpace T] [Surface T]

/-- Corresponding holes (through depth 2). -/
structure Corresponds (p : Patch S T) (a : Hole S) (b : Hole T) : Prop where
  source (z : ℂ) : ‖z‖ ≤ Real.exp 2 → a.map z ∈ p.source
  map (z : ℂ) : ‖z‖ ≤ Real.exp 2 → p (a.map z) = b.map z

namespace Corresponds
variable {p : Patch S T} {a : Hole S} {b : Hole T}

lemma center (h : Corresponds p a b) : p a.center = b.center :=
  h.map 0 (by simp; positivity)

lemma symm (h : Corresponds p a b) : Corresponds p.symm b a where
  source z hz := by rw [← h.map z hz]; exact p.map_source (h.source z hz)
  map z hz := by rw [← h.map z hz]; exact p.left_inv (h.source z hz)

lemma disk (h : Corresponds p a b) : MapsTo p a.disk b.disk := by
  rintro _ ⟨z,hz,rfl⟩
  rw [h.map z ((mem_closedBall_zero_iff.mp hz).trans (Real.one_le_exp (by norm_num)))]
  exact mem_image_of_mem _ hz

end Corresponds

structure Aligned (p : Patch S T) (K : Set S) (s : Sample S) (t : Sample T) : Prop where
  forward (i) : s.center i ∈ K → ∃ j, Corresponds p (s.H.hole i) (t.H.hole j)
  backward (j) : t.center j ∈ p '' K → ∃ i, Corresponds p (s.H.hole i) (t.H.hole j)

lemma aligned_refl (K : Set S) (s : Sample S) : Aligned (Patch.refl S) K s s := by
  have h i : Corresponds (Patch.refl S) (s.H.hole i) (s.H.hole i) :=
    ⟨fun _ _ => trivial, fun _ _ => rfl⟩
  exact ⟨fun i _ => ⟨i, h i⟩, fun i _ => ⟨i, h i⟩⟩

lemma Sample.center_injective (s : Sample S) : Function.Injective s.center := by
  intro i j h
  unfold center at h
  by_contra hij
  exact disjoint_left.mp (s.H.disjoint hij) (s.H.hole i).center_disk
    (by rw [h]; exact (s.H.hole j).center_disk)

end

namespace Mesh

section
variable {S : Type} [MetricSpace S] [Surface S]

/-- Size constraints on a single hole. -/
structure Small (a : Hole S) (h : ℝ) : Prop where
  domain : closedBall 0 (Real.exp 2) ⊆ a.map.source
  outer : a.map '' closedBall 0 (Real.exp 2) ⊆ closedBall a.center (h^11)
  inner : closedBall a.center (h^13) ⊆ a.disk

private lemma hole (L : ℝ≥0) :
    ∀ᶠ h in tiny, ∀ c : Chart S, Standard c 1 L → ∃ a : Hole S, Small a h ∧ a.center = c 0 ∧
      ∀ z : ℂ, ‖z‖ ≤ Real.exp 2 →
        ‖((h^12:ℝ):ℂ) * z‖ ≤ 1 ∧ a.map z = c (((h^12:ℝ):ℂ) * z) := by
  filter_upwards [tiny_Ioo zero_lt_one, tiny_dom (Real.exp 2) 12 0,
    tiny_dom (L * Real.exp 2) 12 11, tiny_dom L 13 12] with h hh he ho hi c hc
  have hp : 0 < h^12 := pow_pos hh.1 _
  have hl : h^12 ≤ 1 := pow_le_one₀ hh.1.le hh.2.le
  rw [pow_zero, mul_comm] at he
  let a := zoomHole hp ((closedBall_subset_closedBall hl).trans hc.domain)
  have e : a.center = c 0 := by simp [a, Hole.center, zoomHole, zoomChart]
  refine ⟨a, ⟨zoomChart_domain hp ((closedBall_subset_closedBall he).trans hc.domain), ?_, ?_⟩,
    e, ?_⟩
  · rw [e, show a.map = zoomChart c 0 hp from rfl, zoomChart_image]
    refine (hc.outer he).trans (closedBall_subset_closedBall ?_)
    rwa [mul_comm (h^12), ← mul_assoc]
  · rw [e]
    unfold a
    rw [zoomHole_disk]
    exact fun _ hx => hc.inner hl ((mul_le_mul_of_nonneg_left hx L.2).trans hi)
  · intro z hz
    refine ⟨?_, by simp [a, zoomHole, zoomChart]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    exact (mul_le_mul_of_nonneg_left hz hp.le).trans he

end

lemma compact_all {A B : Type*} [TopologicalSpace A] {l : Filter B} {P : B → A → Prop}
    {K : Set A} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ u ∈ 𝓝 x, ∀ᶠ b in l, ∀ y ∈ u, P b y) :
    ∀ᶠ b in l, ∀ x ∈ K, P b x := by
  classical
  choose! u hu hh using h
  obtain ⟨t,ht,ht'⟩ := hK.elim_nhds_subcover u hu
  filter_upwards [eventually_all.mpr (fun x : t => hh x (ht _ x.2))] with b hb y hy
  obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (ht' hy)
  exact hb ⟨x,hx⟩ y hxy

private lemma pair_hole
    {S : Type} [MetricSpace S] [Surface S] [GoodMetric S]
    {T : Type} [MetricSpace T] [Surface T] [GoodMetric T]
    (p : Patch S T) {K : Set S} (hK : IsCompact K) (hp : K ⊆ p.source) :
    ∀ᶠ h in tiny, ∀ x ∈ K, ∃ (a : Hole S) (b : Hole T),
      Small a h ∧ Small b h ∧ a.center = x ∧ Corresponds p a b := by
  refine compact_all hK (fun x hx => ?_)
  obtain ⟨c,hc,rfl,hm⟩ := exists_chart_ball x (1+1) (p.source_mem_nhds (hp hx))
  have hd : closedBall 0 (1+1) ⊆ (c.trans p).source :=
    fun _ hz => ⟨hc hz, hm (mem_image_of_mem _ hz)⟩
  obtain ⟨L,-,hL⟩ := c.uniform_shift (isCompact_closedBall 0 1) zero_lt_one
    (by rwa [cthickening_closedBall zero_le_one zero_le_one])
  obtain ⟨M,-,hM⟩ := (c.trans p).uniform_shift (isCompact_closedBall 0 1) zero_lt_one
    (by rwa [cthickening_closedBall zero_le_one zero_le_one])
  refine ⟨c '' closedBall 0 1, c.image_mem_nhds (hc (by norm_num))
    (closedBall_mem_nhds _ zero_lt_one), ?_⟩
  filter_upwards [hole (S:=S) L, hole (S:=T) M] with h h₁ h₂
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha,e,ea⟩ := h₁ _ (hL z hz)
  obtain ⟨b,hb,-,eb⟩ := h₂ _ (hM z hz)
  refine ⟨a,b,ha,hb,by simpa using e, ?_, ?_⟩
  · intro w hw
    rw [(ea w hw).2, Patch.shift_apply]
    refine hm (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr ?_))
    exact (norm_add_le ..).trans (add_le_add (mem_closedBall_zero_iff.mp hz) (ea w hw).1)
  · intro w hw
    rw [(ea w hw).2, (eb w hw).2]
    simp

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [Nonempty S]

variable (S) in
private lemma make (C : ℝ) (hC : 0 < C) :
    ∀ᶠ h in tiny, ∀ {ι : Type} [Finite ι] (a : ι → Hole S),
      (∀ i, Small (a i) h) →
      (Pairwise fun i j => C*h^4 ≤ dist (a i).center (a j).center) →
      (∀ x, ∃ i, dist x (a i).center ≤ h^3) →
      ∃ s : Sample S, Thin s h ∧ range s.H.hole = range a := by
  obtain ⟨B,hB,hpack⟩ := compact_pack (isCompact_univ (X:=S))
  filter_upwards [tiny_Ioo zero_lt_one, tiny_dom (3/C) 11 4, tiny_dom C 4 0,
    tiny_dom (B/C^2) 1 0] with h hh hd hl hb ι _ a ha hsep hcov
  have hp := hh.1
  have h₁ : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  have hdj (r : ℝ) (hr : r ≤ Real.exp 2) : Pairwise fun i j =>
      Disjoint ((a i).map '' closedBall 0 r) ((a j).map '' closedBall 0 r) := by
    intro i j hij
    have ht : h^11 + h^11 < C*h^4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀' hC] at hd
      linarith [show 0 < h^11 by positivity]
    have hm k := (image_mono (closedBall_subset_closedBall hr)).trans (ha k).outer
    exact (closedBall_disjoint_closedBall (ht.trans_le (hsep hij))).mono (hm i) (hm j)
  have : Nonempty ι := (hcov (Classical.ofNonempty)).nonempty
  let s : Sample S := ⟨ι, ⟨a, hdj 1 h₁⟩⟩
  have ho i z (hz : ‖z‖ ≤ Real.exp 2) : dist ((a i).map z) (a i).center ≤ h^11 :=
    (ha i).outer (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz))
  refine ⟨s, ⟨⟨hp, hh.2, hcov, ⟨fun i => (ha i).domain, hdj _ le_rfl⟩,
    fun i z hz => (ho i z hz).trans (pow_le_pow_of_le_one hp.le hh.2.le (by decide)),
    fun i => (ha i).inner⟩, ho, ?_⟩, rfl⟩
  let := Fintype.ofFinite ι
  rw [pow_zero] at hl
  have hbound := hpack (by positivity) hl Finset.univ (fun i => (a i).center) (by simp)
    (fun _ _ _ _ h => hsep h)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at hbound
  rw [pow_zero, pow_one] at hb
  change Nat.card ι * h^9 ≤ 1
  calc
    _ = (Nat.card ι * (C*h^4)^2) / C^2 * h := by field_simp
    _ ≤ _ := le_trans (by gcongr) hb

variable (S) in
private lemma fill (C : ℝ) (hC : 0 < C) :
    ∀ᶠ h in tiny, ∀ (K : Set S) {ι : Type} [Finite ι] (a : ι → Hole S),
      (∀ i, Small (a i) h) →
      (Pairwise fun i j => C*h^4 ≤ dist (a i).center (a j).center) →
      (∀ x ∈ K, ∃ i, dist x (a i).center ≤ h^3) →
      ∃ s : Sample S, Thin s h ∧ (∀ i, a i ∈ range s.H.hole) ∧
        ∀ j, s.center j ∈ K → s.H.hole j ∈ range a := by
  obtain ⟨L,-,hL⟩ := compact_standard (isCompact_univ (X:=S)) zero_lt_one
  filter_upwards [make S C hC, hole (S:=S) L, tiny_Ioo zero_lt_one, tiny_dom C 4 3]
    with h hm hf hh hd K ι _ a ha hs hc
  let u := {x | x ∉ K ∧ ∀ i, C*h^4 ≤ dist x (a i).center}
  obtain ⟨n,hn,hu,hs',hc'⟩ := exists_net (isCompact_univ.totallyBounded.subset (subset_univ u))
    (mul_pos hC (pow_pos hh.1 4))
  have : Finite n := hn.to_subtype
  have hf' (x : n) : ∃ b : Hole S, Small b h ∧ b.center = x := by
    obtain ⟨c,e,hc⟩ := hL x trivial
    obtain ⟨b,hb,e',-⟩ := hf c hc
    exact ⟨b,hb,e'.trans e⟩
  choose b hb e using hf'
  let d : ι ⊕ n → Hole S := Sum.elim a b
  obtain ⟨s,hthin,he⟩ := hm d (by rintro (i|x); exact ha i; exact hb x) (by
    rintro (i|x) (j|y) h
    · exact hs (fun e => h (by rw [e]))
    · simpa [d, e, dist_comm] using (hu y.2).2 i
    · simpa [d,e] using (hu x.2).2 j
    · simpa [d,e] using (hs' x.2 y.2 (fun e => h (congrArg Sum.inr (Subtype.ext e)))).le)
    (by
      intro x
      by_cases hx : x ∈ K
      · obtain ⟨i,hi⟩ := hc x hx
        exact ⟨.inl i, hi⟩
      by_cases h' : ∀ i, C*h^4 ≤ dist x (a i).center
      · obtain ⟨y,hy,h⟩ := hc' x ⟨hx,h'⟩
        exact ⟨.inr ⟨y,hy⟩, by simpa [d,e] using h.trans hd⟩
      · push Not at h'
        obtain ⟨i,hi⟩ := h'
        exact ⟨.inl i, hi.le.trans hd⟩)
  refine ⟨s, hthin, fun i => by rw [he]; exact ⟨.inl i,rfl⟩, fun j hj => ?_⟩
  have hmem := mem_range_self (f:=s.H.hole) j
  rw [he] at hmem
  obtain ⟨i|x,hi⟩ := hmem
  · exact ⟨i,hi⟩
  · exfalso
    apply (hu x.2).1
    unfold Sample.center at hj
    rwa [← e, show b x = _ from hi]

variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [Nonempty T]

lemma aligned (p : Patch S T) {K : Set S} (hK : IsCompact K) (hp : K ⊆ p.source) :
    ∀ᶠ h in tiny, ∃ (s : Sample S) (t : Sample T), Thin s h ∧ Thin t h ∧ Aligned p K s t := by
  obtain ⟨L,hL⟩ := (p.hol.mono hp).lipschitz hK
  have hp' : p '' K ⊆ p.symm.source :=
    image_subset_iff.mpr fun _ hx => p.map_source (hp hx)
  obtain ⟨M,hM⟩ := (p.symm.hol.mono hp').lipschitz
    (hK.image_of_continuousOn (p.continuousOn.mono hp))
  filter_upwards [pair_hole p hK hp, fill S 1 zero_lt_one,
    fill T ((M:ℝ)+1)⁻¹ (by positivity), tiny_Ioo zero_lt_one, tiny_dom L 4 3]
    with h hf hs ht hh hd
  obtain ⟨n,hn,hu,hsep,hcov⟩ := exists_net hK.totallyBounded (pow_pos hh.1 4)
  have := hn.to_subtype
  choose a b ha hb e he using fun x : n => hf x (hu x.2)
  have eb x : (b x).center = p x := by rw [← (he x).center, e]
  obtain ⟨s,hs,hs₁,hs₂⟩ := hs K a ha
    (by
      intro i j h
      simpa [e] using (hsep i.2 j.2 (Subtype.val_injective.ne h)).le)
    (by
      intro x hx
      obtain ⟨y,hy,h⟩ := hcov x hx
      refine ⟨⟨y,hy⟩, ?_⟩
      rw [e]; exact h.trans (pow_le_pow_of_le_one hh.1.le hh.2.le (by decide)))
  obtain ⟨t,ht,ht₁,ht₂⟩ := ht (p '' K) b hb
    (by
      intro i j h
      rw [inv_mul_le_iff₀ (by positivity), eb, eb]
      have hd := hM.dist_le_mul _ (mem_image_of_mem _ (hu i.2)) _ (mem_image_of_mem _ (hu j.2))
      rw [p.left_inv (hp (hu i.2)), p.left_inv (hp (hu j.2))] at hd
      exact ((hsep i.2 j.2 (Subtype.val_injective.ne h)).le.trans hd).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))
    (by
      rintro _ ⟨x,hx,rfl⟩
      obtain ⟨y,hy,h⟩ := hcov x hx
      refine ⟨⟨y,hy⟩, ?_⟩
      rw [eb]
      exact ((hL.dist_le_mul x hx y (hu hy)).trans (mul_le_mul_of_nonneg_left h L.2)).trans hd)
  refine ⟨s,t,hs,ht,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx⟩ := hs₂ i hi
    obtain ⟨j,hj⟩ := ht₁ x
    exact ⟨j, by rw [hj, ← hx]; exact he x⟩
  · intro j hj
    obtain ⟨x,hx⟩ := ht₂ j hj
    obtain ⟨i,hi⟩ := hs₁ x
    exact ⟨i, by rw [hi, ← hx]; exact he x⟩

variable (S) in
lemma exists_thin : ∀ᶠ h in tiny, ∃ s : Sample S, Thin s h :=
  (aligned (Patch.refl S) isCompact_empty (empty_subset _)).mono
    (by rintro _ ⟨s,_,hs,-⟩; exact ⟨s,hs⟩)

end Mesh
end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
