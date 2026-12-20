module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public noncomputable section

open scoped RealInnerProductSpace

namespace OAI.NumberTheory.HeckeWeil.Prism

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace Motzkin

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Non-strict version of existence between two finite sets. -/
private lemma between (s t : Finset ℝ) (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ∃ c, (∀ x ∈ s, x ≤ c) ∧ (∀ y ∈ t, c ≤ y) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · obtain ⟨c, hc⟩ := t.bddBelow
    exact ⟨c, by simp, fun _ hy => hc hy⟩
  · exact ⟨s.max' hs, s.le_max', h _ (s.max'_mem _)⟩

/-- Eliminate one slope. With the finite set fixed before the objective,
the inequality can be applied simultaneously for all parameters. -/
lemma one (s : Finset E) (D : E →ₗ[ℝ] ℝ) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ a, ∀ x ∈ s, L x + D x * a ≤ r := by
  classical
  let flat := s.filter (fun x => D x = 0)
  let lo := s.filter (fun x => D x < 0)
  let hi := s.filter (fun x => 0 < D x)
  let mix (x y : E) :=
    (D y / (D y - D x)) • x + (-D x / (D y - D x)) • y
  refine ⟨flat ∪ Finset.image₂ mix lo hi, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨hz, hD⟩ := Finset.mem_filter.mp hz
      exact ⟨subset_convexHull ℝ _ hz, hD⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_image₂.mp hz
      obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hy'⟩ := Finset.mem_filter.mp hy
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      dsimp [mix]
      constructor
      · apply convex_convexHull ℝ _ (subset_convexHull ℝ _ hx) (subset_convexHull ℝ _ hy)
        · exact div_nonneg hy'.le hd.le
        · exact div_nonneg (neg_nonneg.mpr hx'.le) hd.le
        · rw [← add_div, ← sub_eq_add_neg, div_self hd.ne']
      · simp only [map_add, map_smul, smul_eq_mul]
        ring
  · intro L r h
    let bound (x : E) := (r - L x) / D x
    have hb : ∀ u ∈ lo.image bound, ∀ v ∈ hi.image bound, u ≤ v := by
      intro _ hu _ hv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      specialize h _ (Finset.mem_union_right _ (Finset.mem_image₂.mpr ⟨_, hx, _, hy, rfl⟩))
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hd : 0 < D y - D x := sub_pos.mpr (hx'.trans hy')
      simp only [mix, map_add, map_smul, smul_eq_mul] at h
      field_simp at h
      dsimp only [bound]
      rw [← neg_div_neg_eq (r - L x), div_le_div_iff₀ (neg_pos.mpr hx') hy']
      linarith only [h]
    obtain ⟨a, hlo, hhi⟩ := between _ _ hb
    refine ⟨a, fun x hx => ?_⟩
    rcases lt_trichotomy (D x) 0 with hD | hD | hD
    · have := hlo _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((div_le_iff_of_neg' hD).mp this)
    · simpa [hD] using h x (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hD⟩))
    · have := hhi _ (Finset.mem_image_of_mem bound (Finset.mem_filter.mpr ⟨hx, hD⟩))
      exact add_le_of_le_sub_left ((le_div_iff₀' hD).mp this)

lemma eliminate (s : Finset E) (D : E →ₗ[ℝ] V) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  classical
  let d (v : V) : E →ₗ[ℝ] ℝ :=
    { toFun := fun x => ⟪D x, v⟫
      map_add' := by intros; simp [inner_add_left]
      map_smul' := by intros; simp [real_inner_smul_left] }
  have aux (W : Finset V) :
      ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ ∀ w ∈ W, d w x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
    induction W using Finset.induction with
    | empty => exact ⟨s, fun x hx => ⟨subset_convexHull ℝ _ hx, by simp⟩,
        fun _ _ h => ⟨0, by simpa⟩⟩
    | @insert v W _ ih =>
      obtain ⟨s', hs', elim₀⟩ := ih
      obtain ⟨t, ht, elim₁⟩ := one s' (d v)
      refine ⟨t, fun x hx => ?_, fun L r h => ?_⟩
      · obtain ⟨hx, hv⟩ := ht x hx
        refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx,
          fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv
        exact convexHull_min (fun y hy => (hs' y hy).2 w hw)
          ((convex_singleton _).linear_preimage (d w)) hx
      · obtain ⟨b, hb⟩ := elim₁ L r h
        obtain ⟨P, hP⟩ := elim₀ (L + b • d v) r fun x hx => by
          simpa [mul_comm] using hb x hx
        refine ⟨b • v + P, fun x hx => ?_⟩
        rw [inner_add_right, real_inner_smul_right, ← add_assoc]
        exact hP x hx
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨t, ht, elim⟩ := aux (Finset.univ.image e)
  refine ⟨t, fun x hx => ⟨(ht x hx).1, ?_⟩, elim⟩
  rw [← e.sum_repr' (D x)]
  exact Finset.sum_eq_zero fun i hi => by
    have : ⟪D x, e i⟫ = 0 := (ht x hx).2 _ (Finset.mem_image_of_mem _ hi)
    rw [real_inner_comm, this, zero_smul]

end Motzkin

namespace Pair

/-- Finite matching theorem for pairs. -/
lemma matching (s t : Finset (Pair V)) :
    ∃ u : Finset (Pair V × Pair V),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set (Pair V)) ∧
        x.2 ∈ convexHull ℝ (t : Set (Pair V)) ∧ x.1.site = x.2.site) ∧
      ∀ (X : V) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ (Pair V) (Pair V)) -
    siteLinear.comp (LinearMap.fst ℝ (Pair V) (Pair V))
  obtain ⟨u, hu, elim⟩ := Motzkin.eliminate (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair V × Pair V)) ⊆
        convexHull ℝ (s : Set (Pair V)) ×ˢ convexHull ℝ (t : Set (Pair V)) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ℝ (Pair V) (Pair V))) r h
    refine ⟨X - Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]

variable {s t : Finset (Pair V)}

/-- Finitely many matches above any minorant of the infimal convolution. -/
lemma matches_cover (hs : s.Nonempty) (ht : t.Nonempty)
    {f : V → ℝ} (hf : ∀ P Q, f (P + Q) ≤ s.sup' hs pl P + t.sup' ht pl Q) :
    ∃ u : Finset (Pair V × Pair V), u.Nonempty ∧
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set (Pair V)) ∧
        x.2 ∈ convexHull ℝ (t : Set (Pair V)) ∧ x.1.site = x.2.site) ∧
      ∀ X, ∃ x ∈ u, f X ≤ x.1 X + x.2.b := by
  obtain ⟨u, hu, elim⟩ := matching s t
  have le (X r) (hr : ∀ x ∈ u, x.1 X + x.2.b ≤ r) : f X ≤ r := by
    obtain ⟨P, Q, rfl, h⟩ := elim X r hr
    apply (hf P Q).trans
    rw [PL.sup'_apply, PL.sup'_apply]
    obtain ⟨p, hp, ep⟩ := s.exists_mem_eq_sup' hs (fun p => p.pl P)
    obtain ⟨q, hq, eq⟩ := t.exists_mem_eq_sup' ht (fun q => q.pl Q)
    rw [ep, eq]
    exact h p hp q hq
  have hn : u.Nonempty := by
    by_contra he
    obtain ⟨r, hr⟩ := exists_lt (f 0)
    exact hr.not_ge (le _ _ (fun x hx => (he ⟨x, hx⟩).elim))
  refine ⟨u, hn, hu, fun X => ?_⟩
  obtain ⟨x, hx, hx'⟩ := u.exists_max_image (fun x => x.1 X + x.2.b) hn
  exact ⟨x, hx, le X _ hx'⟩

/-- Any pair below an envelope is dominated by interpolation in the convex
hull (same site, possibly lower intercept). -/
lemma dominated_of_le {a : Pair V} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set (Pair V)), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair V := ⟨a.site, 0⟩
  have h (P Q) : a (P + Q) ≤ s.sup' hs pl P + q.pl Q := by
    refine le_trans ?_ (add_le_add (ha P) le_rfl)
    simp [q, apply_def, inner_add_right, add_right_comm]
  obtain ⟨u, -, hu, k⟩ := matches_cover hs (Finset.singleton_nonempty q) (f := a)
    (by simpa using h)
  obtain ⟨x, hx, he⟩ := k 0
  obtain ⟨h₁, h₂, e⟩ := hu x hx
  have : x.2 = q := by simpa using h₂
  rw [this] at e he
  exact ⟨_, h₁, e, by simpa [q] using he⟩

end Pair

end OAI.NumberTheory.HeckeWeil.Prism
