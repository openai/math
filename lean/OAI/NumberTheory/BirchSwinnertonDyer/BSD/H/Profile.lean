module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Placement


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology

namespace BSD.H

open scoped RealInnerProductSpace

/-- Concave piecewise-affine function on base coordinates,
represented as a finite lower envelope. -/
def IsRoof (g : Plane → ℝ) : Prop :=
  ∃ s : Set (Pair Base), s.Finite ∧
    (∀ q p, p ∈ s → g q ≤ p.eval q.fst) ∧ (∀ q, ∃ p ∈ s, g q = p.eval q.fst)

def IsProfile (f : Plane → ℝ) : Prop :=
  (∃ g : Plane → ℝ, IsRoof g ∧ g 0 < 0 ∧ ∀ q, f q = max 0 (g q)) ∧
    ∃ C, ∀ q, f q ≤ C

namespace IsRoof

variable {f g : Plane → ℝ}

lemma congr (hf : IsRoof f) (e : ∀ q, f q = g q) : IsRoof g := (funext e) ▸ hf

lemma pair (p : Pair Base) : IsRoof (fun q ↦ p.eval q.fst) :=
  ⟨{p}, Set.finite_singleton p, by simp, by simp⟩

lemma const (b : ℝ) : IsRoof (fun _ ↦ b) :=
  (pair (0,b)).congr fun _ ↦ by simp [Pair.eval]

lemma inner (x : Base) : IsRoof (fun q ↦ ⟪x, q.fst⟫) :=
  (pair (x,0)).congr fun _ ↦ by simp [Pair.eval]

lemma slope (e : Axis) (a : ℝ) : IsRoof (fun q ↦ a * horizontal e q) :=
  (inner (a • (e : Base))).congr fun _ ↦ by rw [real_inner_smul_left, horizontal_fst]

lemma axis (e : Axis) : IsRoof (horizontal e) :=
  (slope e 1).congr fun _ ↦ one_mul _

lemma min (hf : IsRoof f) (hg : IsRoof g) : IsRoof (fun q ↦ min (f q) (g q)) := by
  rcases hf with ⟨s, hs, lo, has⟩
  rcases hg with ⟨t, ht, lo', has'⟩
  refine ⟨s ∪ t, hs.union ht, fun q p hp ↦ hp.elim (fun h ↦ min_le_of_left_le (lo q p h))
    (fun h ↦ min_le_of_right_le (lo' q p h)), fun q ↦ ?_⟩
  rcases le_total (f q) (g q) with h | h
  · obtain ⟨p,hp,e⟩ := has q
    exact ⟨p,.inl hp,(min_eq_left h).trans e⟩
  · obtain ⟨p,hp,e⟩ := has' q
    exact ⟨p,.inr hp,(min_eq_right h).trans e⟩

lemma add (hf : IsRoof f) (hg : IsRoof g) : IsRoof (fun q ↦ f q + g q) := by
  rcases hf with ⟨s, hs, lo, has⟩
  rcases hg with ⟨t, ht, lo', has'⟩
  refine ⟨(fun p ↦ p.1 + p.2) '' (s ×ˢ t), (hs.prod ht).image _, ?_, fun q ↦ ?_⟩
  · rintro q _ ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
    simpa using add_le_add (lo q a ha) (lo' q b hb)
  · obtain ⟨a,ha,e⟩ := has q
    obtain ⟨b,hb,e'⟩ := has' q
    exact ⟨a+b, ⟨(a,b), ⟨ha,hb⟩, rfl⟩, by simp [e,e']⟩

lemma sub_const (hf : IsRoof f) (c : ℝ) : IsRoof (fun q ↦ f q - c) :=
  hf.add (const (-c))

lemma mul (hf : IsRoof f) {a : ℝ} (ha : 0 ≤ a) : IsRoof (fun q ↦ a * f q) := by
  rcases hf with ⟨s, hs, lo, has⟩
  refine ⟨(a • ·) '' s, hs.image _, ?_, fun q ↦ ?_⟩
  · rintro q _ ⟨x,hx,rfl⟩
    simpa using mul_le_mul_of_nonneg_left (lo q x hx) ha
  · obtain ⟨x,hx,e⟩ := has q
    exact ⟨_, ⟨x,hx,rfl⟩, by simp [e]⟩

lemma continuous (hf : IsRoof f) : Continuous f := by
  rcases hf with ⟨s,hs,lo,has⟩
  have hn : hs.toFinset.Nonempty := by
    obtain ⟨p,hp,_⟩ := has 0
    exact ⟨p,by simpa⟩
  refine (Continuous.finset_inf'_apply (f := fun p q ↦ p.eval (WithLp.fst q)) hn
    (fun p _ ↦ p.continuous_eval.comp (by fun_prop))).congr (fun q ↦ le_antisymm ?_ ?_)
  · obtain ⟨p,hp,h⟩ := has q
    exact (Finset.inf'_le _ (hs.mem_toFinset.mpr hp)).trans h.ge
  · exact Finset.le_inf' _ _ (fun p hp ↦ lo q p (hs.mem_toFinset.mp hp))

lemma rotate (hf : IsRoof f) (R : Base ≃ₗᵢ[ℝ] Base) :
    IsRoof (fun q ↦ f (Span.map R.symm.toLinearIsometry q)) := by
  rcases hf with ⟨s,hs,lo,has⟩
  refine ⟨(Pair.mapX R) '' s, hs.image _, ?_, fun q ↦ ?_⟩
  · rintro q _ ⟨p,hp,rfl⟩
    simpa [Pair.eval, R.inner_map_eq_flip]
      using lo (Span.map R.symm.toLinearIsometry q) p hp
  · obtain ⟨p,hp,e⟩ := has (Span.map R.symm.toLinearIsometry q)
    exact ⟨_, ⟨p,hp,rfl⟩, by simp [Pair.eval, R.inner_map_eq_flip, e]⟩

end IsRoof

namespace IsProfile

variable {f g : Plane → ℝ}

lemma congr (hf : IsProfile f) (e : ∀ q, f q = g q) : IsProfile g := (funext e) ▸ hf

lemma of_roof (hf : IsRoof f) (h : f 0 < 0) (c : ℝ) (hc : ∀ q, f q ≤ c) :
    IsProfile (fun q ↦ max 0 (f q)) :=
  ⟨⟨_,hf,h,fun _ ↦ rfl⟩, max 0 c, fun q ↦ max_le_max_left _ (hc q)⟩

lemma capped (hf : IsRoof f) (h : f 0 < 0) (c : ℝ) :
    IsProfile (fun q ↦ max 0 (min (f q) c)) :=
  of_roof (hf.min (.const c)) ((min_le_left _ _).trans_lt h) c (fun _ ↦ min_le_right ..)

lemma zero : IsProfile (fun _ ↦ 0) :=
  (of_roof (.const (-1)) (by norm_num) (-1) fun _ ↦ le_rfl).congr (fun _ ↦ by norm_num)

lemma nonneg (hf : IsProfile f) (q) : 0 ≤ f q := by
  obtain ⟨_,_,_,e⟩ := hf.1
  rw [e]; exact le_max_left ..

lemma continuous (hf : IsProfile f) : Continuous f := by
  obtain ⟨_,hr,_,e⟩ := hf.1
  rw [funext e]
  exact continuous_const.max hr.continuous

lemma away (hf : IsProfile f) : ∀ᶠ q in 𝓝 0, f q = 0 := by
  obtain ⟨_,hr,h,e⟩ := hf.1
  filter_upwards [hr.continuous.continuousAt.eventually (gt_mem_nhds h)] with q hq
  exact (e q).trans (max_eq_left hq.le)

lemma bounded (hf : IsProfile f) : ∃ C, ∀ q, f q ≤ C := hf.2

lemma rotate (hf : IsProfile f) (R : Base ≃ₗᵢ[ℝ] Base) :
    IsProfile (fun q ↦ f (Span.map R.symm.toLinearIsometry q)) := by
  obtain ⟨⟨g,hg,h,e⟩,C,hC⟩ := hf
  exact ⟨⟨_,hg.rotate R,by simpa, fun _ ↦ e _⟩, C,fun _ ↦ hC _⟩

lemma mul (hf : IsProfile f) {a : ℝ} (ha : 0 ≤ a) : IsProfile (fun q ↦ a * f q) := by
  obtain ⟨⟨g,hg,h,e⟩,C,hC⟩ := hf
  rcases ha.eq_or_lt with rfl | ha'
  · simpa using zero
  refine ⟨⟨_,hg.mul ha,mul_neg_of_pos_of_neg ha' h, fun q ↦ ?_⟩, a*C,
    fun q ↦ mul_le_mul_of_nonneg_left (hC q) ha⟩
  simpa [e] using mul_max_of_nonneg (0:ℝ) (g q) ha

end IsProfile

end BSD.H

end OAI.NumberTheory.BirchSwinnertonDyer
