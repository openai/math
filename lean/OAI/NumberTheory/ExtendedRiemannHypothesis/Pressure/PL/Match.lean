module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.PL.Cvx

/-!
# Matching affine pairs

For finite sets of pairs `s` and `t`, Fourier--Motzkin elimination supplies a
finite set of matches in the convex hulls (`Pair.matching`). Any upper bound on
the matched evaluations at `X` can be realized as an upper bound for all
`p ∈ s`, `q ∈ t` on a common splitting `P + Q = X` of the momentum. We'll use it
both for exact infimal convolution and to recognize affine minorants of finite
maxima (needed to interpolate taps).
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis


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

lemma plane (s : Finset E) (D : E →ₗ[ℝ] Plane) :
    ∃ t : Finset E, (∀ x ∈ t, x ∈ convexHull ℝ (s : Set E) ∧ D x = 0) ∧
      ∀ (L : E →ₗ[ℝ] ℝ) (r : ℝ), (∀ x ∈ t, L x ≤ r) →
        ∃ P, ∀ x ∈ s, L x + ⟪D x, P⟫ ≤ r := by
  let d (i : Fin 2) := (EuclideanSpace.projₗ i).comp D
  obtain ⟨s', hs', elim₀⟩ := one s (d 0)
  obtain ⟨t, ht, elim₁⟩ := one s' (d 1)
  refine ⟨t, ?_, ?_⟩
  · intro x hx
    obtain ⟨hx, h₁⟩ := ht x hx
    have h₀ : d 0 x = 0 :=
      convexHull_min (fun y hy => (hs' y hy).2)
        ((convex_singleton _).linear_preimage (d 0)) hx
    refine ⟨convexHull_min (fun y hy => (hs' y hy).1) (convex_convexHull ..) hx, ?_⟩
    ext i
    fin_cases i
    · exact h₀
    · exact h₁
  · intro L r h
    obtain ⟨b, hb⟩ := elim₁ L r h
    obtain ⟨a, ha⟩ := elim₀ (L + b • d 1) r fun x hx => by
      simpa [mul_comm] using hb x hx
    refine ⟨!₂[a, b], fun x hx => ?_⟩
    specialize ha x hx
    change L x + b * D x 1 + D x 0 * a ≤ r at ha
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    linarith only [ha]

end Motzkin

namespace Pair

/-- Finite matching theorem for pairs. -/
lemma matching (s t : Finset Pair) :
    ∃ u : Finset (Pair × Pair),
      (∀ x ∈ u, x.1 ∈ convexHull ℝ (s : Set Pair) ∧
        x.2 ∈ convexHull ℝ (t : Set Pair) ∧ x.1.site = x.2.site) ∧
      ∀ (X : Plane) (r : ℝ), (∀ x ∈ u, x.1 X + x.2.b ≤ r) →
        ∃ P Q, P + Q = X ∧ ∀ p ∈ s, ∀ q ∈ t, p P + q Q ≤ r := by
  let D := siteLinear.comp (LinearMap.snd ℝ Pair Pair) -
    siteLinear.comp (LinearMap.fst ℝ Pair Pair)
  obtain ⟨u, hu, elim⟩ := Motzkin.plane (s ×ˢ t) D
  refine ⟨u, ?_, ?_⟩
  · have h : convexHull ℝ ((s ×ˢ t : Finset _) : Set (Pair × Pair)) ⊆
        convexHull ℝ (s : Set Pair) ×ˢ convexHull ℝ (t : Set Pair) := by
      refine convexHull_min ?_ ((convex_convexHull ..).prod (convex_convexHull ..))
      rw [Finset.coe_product]
      apply Set.prod_mono (subset_convexHull ..) (subset_convexHull ..)
    intro x hx
    obtain ⟨hx, he⟩ := hu _ hx
    exact ⟨(h hx).1, (h hx).2, (sub_eq_zero.mp he).symm⟩
  · intro X r h
    obtain ⟨Q, hQ⟩ := elim ((evalLinear X).comp (LinearMap.fst ..) +
      bLinear.comp (LinearMap.snd ..)) r h
    refine ⟨X-Q, Q, sub_add_cancel .., fun p hp q hq => ?_⟩
    specialize hQ (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    change p X + q.b + ⟪q.site - p.site, Q⟫ ≤ r at hQ
    simp only [apply_def, inner_sub_left, inner_sub_right] at hQ ⊢
    linarith only [hQ]

variable {s : Finset Pair}

/-- Any pair below an envelope is dominated by interpolation in the convex
hull (same site, possibly lower intercept). -/
lemma dominated_of_le {a : Pair} (hs : s.Nonempty) (ha : a.pl ≤ s.sup' hs Pair.pl) :
    ∃ p ∈ convexHull ℝ (s : Set Pair), p.site = a.site ∧ a.b ≤ p.b := by
  let q : Pair := ⟨a.site, -a.b⟩
  obtain ⟨u, hu, elim⟩ := matching s {q}
  -- If all matches cost at most `r` at zero, then `0 ≤ r` by elimination.
  have h (r) (hr : ∀ x ∈ u, x.1 0 + x.2.b ≤ r) : 0 ≤ r := by
    obtain ⟨P, Q, e, h⟩ := elim 0 r hr
    have he : Q = -P := by linear_combination (norm := abel) e
    subst Q
    have hp := ha P
    rw [PL.sup'_apply] at hp
    obtain ⟨p, hp', hp⟩ := (Finset.le_sup'_iff hs).mp hp
    specialize h p hp' q (Finset.mem_singleton_self _)
    have : q (-P) = -a P := by simp [q, apply_def]; ring
    rw [this] at h
    change a P ≤ p P at hp
    linarith only [h, hp]
  have hn : u.Nonempty := by
    by_contra hempty
    specialize h (-1) (fun _ hx => (hempty ⟨_, hx⟩).elim)
    linarith
  obtain ⟨x, hx, hmax⟩ := u.exists_max_image (fun x => x.1 0 + x.2.b) hn
  specialize h _ hmax
  obtain ⟨h₁, h₂, he⟩ := hu x hx
  have hq : x.2 = q := by simpa using h₂
  rw [hq] at h he
  exact ⟨_, h₁, he, sub_nonneg.mp (by simpa [q, sub_eq_add_neg] using h)⟩

lemma mem_of_le {A : Set Pair} (hA : Convex ℝ A)
    (down : ∀ x a b, b ≤ a → Pair.mk x a ∈ A → Pair.mk x b ∈ A)
    (hs : s.Nonempty) (h : (s : Set Pair) ⊆ A)
    {p : Pair} (hp : p.pl ≤ s.sup' hs Pair.pl) : p ∈ A := by
  obtain ⟨q, hq, e, hb⟩ := dominated_of_le hs hp
  apply down p.site q.b p.b hb
  rw [← e]
  exact convexHull_min h hA hq

lemma convex_setOf_pl_le (f : PL) : Convex ℝ {p : Pair | p.pl ≤ f} := by
  intro p hp q hq a b ha hb e P
  simp only [pl_apply, add_apply, smul_apply]
  calc
    _ ≤ a * f P + b * f P :=
      add_le_add (mul_le_mul_of_nonneg_left (hp P) ha)
        (mul_le_mul_of_nonneg_left (hq P) hb)
    _ = _ := by rw [← add_mul, e, one_mul]

lemma pl_le_of_mem_convexHull (hs : s.Nonempty) {p : Pair}
    (hp : p ∈ convexHull ℝ (s : Set Pair)) : p.pl ≤ s.sup' hs Pair.pl :=
  convexHull_min (fun _ h => Finset.le_sup' Pair.pl h) (convex_setOf_pl_le _) hp

lemma pl_le_iff (p q : Pair) :
    p.pl ≤ q.pl ↔ p.site = q.site ∧ p.b ≤ q.b := by
  constructor
  · intro h
    obtain ⟨r, hr, he, hb⟩ := dominated_of_le (a := p) (Finset.singleton_nonempty q) (by simpa)
    have : r = q := by simpa using hr
    subst r
    exact ⟨he.symm, hb⟩
  · rintro ⟨he, hb⟩ P
    simpa [apply_def, he]

end Pair
end OAI.NumberTheory.ExtendedRiemannHypothesis
