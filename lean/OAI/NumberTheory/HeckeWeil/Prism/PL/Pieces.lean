module

public import OAI.NumberTheory.HeckeWeil.Prism.PL.Basic

/-!
# PL slices

We choose finitely many affine pieces of a PL function $f$, with slopes
controlled by its Lipschitz constant, such that for any $x,y$ some piece
dominates $f$ at $x$ and is dominated at $y$. In particular at each $x$
we can exhibit a subset of pieces whose infimum touches $f$ from below.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism

open Set Filter
open scoped RealInnerProductSpace Topology NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace PL

/-- `f` is cut from the finite family of affines `S`. -/
def Covered (f : PL V) (S : Finset (Pair V)) : Prop :=
  ∀ x : V, ∃ p ∈ S, f x = p x

lemma exists_covered (f : PL V) : ∃ S, f.Covered S := by
  classical
  induction f using PL.induction with
  | pair p => exact ⟨{p}, fun _ => ⟨p, Finset.mem_singleton_self _, rfl⟩⟩
  | sup _ _ hf hg => exact binary _ _ _ hf hg (fun _ => max_choice ..)
  | inf _ _ hf hg => exact binary _ _ _ hf hg (fun _ => min_choice ..)
where
  binary (f g k : PL V) (hf : ∃ S, f.Covered S) (hg : ∃ T, g.Covered T)
      (h : ∀ x, k x = f x ∨ k x = g x) : ∃ S, k.Covered S := by
    classical
    obtain ⟨S, hS⟩ := hf
    obtain ⟨T, hT⟩ := hg
    refine ⟨S ∪ T, fun x => ?_⟩
    rcases h x with e | e
    · obtain ⟨p, hp, he⟩ := hS x
      exact ⟨p, Finset.mem_union_left _ hp, e.trans he⟩
    · obtain ⟨q, hq, he⟩ := hT x
      exact ⟨q, Finset.mem_union_right _ hq, e.trans he⟩

private lemma no_new_piece (f : PL V) (S : Finset (Pair V)) (x : V) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ S, f y = p y → f x = p x := by
  apply S.eventually_all.mpr
  intro p _
  by_cases h : f x = p x
  · exact Eventually.of_forall fun _ _ => h
  · have hc : IsClosed {y | f y = p y} :=
      isClosed_eq f.continuous p.lipschitz.continuous
    filter_upwards [hc.isOpen_compl.mem_nhds h] with y hy using fun e => (hy e).elim

/-- In a minimal cover each piece is active alone locally. -/
lemma exists_genuine (f : PL V) :
    ∃ S, f.Covered S ∧ ∀ p ∈ S, ∃ x, f =ᶠ[𝓝 x] (p : V → ℝ) := by
  classical
  obtain ⟨S, hS, hmin⟩ := wellFounded_lt.has_min {S | f.Covered S} f.exists_covered
  refine ⟨S, hS, fun p hp => ?_⟩
  have hn : ¬ f.Covered (S.erase p) :=
    fun hc => hmin _ hc (Finset.erase_ssubset hp)
  unfold Covered at hn
  push Not at hn
  obtain ⟨x, hx⟩ := hn
  refine ⟨x, ?_⟩
  filter_upwards [no_new_piece f S x] with y hy
  obtain ⟨q, hq, eq⟩ := hS y
  have : q = p := by
    by_contra ne
    exact hx q (Finset.mem_erase.mpr ⟨ne, hq⟩) (hy q hq eq)
  subst q; exact eq

/-- Pieces in such a cover inherit the Lipschitz bound. -/
lemma exists_short_cover (f : PL V) {L : ℝ≥0} (h : LipschitzWith L f) :
    ∃ S, f.Covered S ∧ ∀ p ∈ S, ‖p.site‖ ≤ L := by
  obtain ⟨S, hS, gen⟩ := f.exists_genuine
  refine ⟨S, hS, fun p hp => ?_⟩
  obtain ⟨x, he⟩ := gen p hp
  have hn : Tendsto (fun t : ℝ => x + t • p.site) (𝓝[>] 0) (𝓝 x) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun t : ℝ => x + t • p.site) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)
  obtain ⟨t, ht, eq⟩ := (eventually_mem_nhdsWithin.and (hn.eventually he)).exists
  change 0 < t at ht
  have ex := he.eq_of_nhds
  have d := (le_abs_self (f (x + t • p.site) - f x)).trans (h.dist_le_mul (x + t • p.site) x)
  rw [eq, ex, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
    Pair.apply_def, Pair.apply_def, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at d
  by_contra! hlt
  have := mul_lt_mul_of_pos_right hlt (mul_pos ht (L.coe_nonneg.trans_lt hlt))
  linarith only [this, d]

/-- Crossing lemma; the key for writing `f` in lattice normal form. -/
lemma Covered.cross {f : PL V} {S : Finset (Pair V)} (h : f.Covered S) (x y : V) :
    ∃ p ∈ S, f x ≤ p x ∧ p y ≤ f y := by
  obtain ⟨p, hp, he⟩ := h x
  let T := S.filter (fun p => f x ≤ p x)
  obtain ⟨m, hm, hlo⟩ := T.exists_min_image (·.eval y) ⟨p, Finset.mem_filter.mpr ⟨hp, he.le⟩⟩
  obtain ⟨ms, mx⟩ := Finset.mem_filter.mp hm
  refine ⟨m, ms, mx, ?_⟩
  by_contra! hy
  -- Last time f is at least the line joining f(x) to m(y).
  let z (t : ℝ) := (1 - t) • x + t • y
  let L (t : ℝ) := (1 - t) * f x + t * m y
  have zc : Continuous z := by unfold z; fun_prop
  have hc : IsClosed {t | L t ≤ f (z t)} :=
    isClosed_le (by unfold L; fun_prop) (f.continuous.comp zc)
  obtain ⟨s, ⟨⟨hs0, hs1⟩, hs⟩, hmax⟩ :=
    ((isCompact_Icc (a := 0) (b := 1)).inter_right hc).exists_isGreatest
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp [z, L]⟩
  change L s ≤ f (z s) at hs
  have hs1 : s < 1 := hs1.lt_of_ne (by rintro rfl; exact hy.not_ge (by simpa [L, z] using hs))
  have cn : Tendsto z (𝓝[>] s) (𝓝 (z s)) := zc.continuousWithinAt
  obtain ⟨t, ⟨ht, ht1⟩, hpersist⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs1)).and
      (cn.eventually (no_new_piece f S (z s)))).exists
  have hlt : f (z t) < L t := lt_of_not_ge fun e =>
    ht.not_ge (hmax ⟨⟨hs0.trans ht.le, ht1.le⟩, e⟩)
  obtain ⟨q, hq, eq⟩ := h (z t)
  have chord (u : ℝ) : q (z u) = (1 - u) * q x + u * q y := by
    simp [z, Pair.apply_def, inner_add_right, real_inner_smul_right]
    ring
  rw [hpersist _ hq eq, chord] at hs
  rw [eq, chord] at hlt
  unfold L at hs hlt
  -- q crosses the line, so q(x) ≥ f(x), thus q(y) ≥ m(y) by minimality.
  have ht0 := hs0.trans_lt ht
  have qx : f x ≤ q x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht)
    linear_combination t * hs + s * hlt.le
  have qy := hlo q (Finset.mem_filter.mpr ⟨hq, qx⟩)
  exact hlt.not_ge (add_le_add (mul_le_mul_of_nonneg_left qx (sub_nonneg.mpr ht1.le))
    (mul_le_mul_of_nonneg_left qy ht0.le))

end PL

end OAI.NumberTheory.HeckeWeil.Prism
