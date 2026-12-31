module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoEnd
import Mathlib.Order.Interval.Set.SurjOn -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular

-- internal

/-!
# Endpoint and endless-curve API

The definitions use a few model parameter intervals like `Icc 0 1` or all ℝ.
Here we provide tools for working with nonempty intervals in general:
* `Causal.le_top` and variants include a limiting endpoint in a causal segment.
* `Based.ends_botOf`, `Cauchy.hit_endless`, `hit_domPlus` for applications
  of Cauchy and related conditions.

Reduction by reparametrization: a monotone surjection from ℝ onto the interval
is already continuous and carries tails to tails. This even handles endpoints
in the interval (constant tail).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S : ST} {x : ℝ → S} {I : Set ℝ} {p : S} {D : Set S} {a : ℝ}

-- begin internal
-- Parametrize the part to the right of a, according as the endpoint is
-- included, open finite, or infinite. We can have pauses.

private lemma paramRight (hi : I.OrdConnected) (ha : a ∈ I) :
    ∃ f : ℝ → ℝ, Monotone f ∧ (∀ t ≤ 0, f t = a) ∧
      (∀ t, f t ∈ I) ∧ ∀ y ∈ I, a ≤ y → ∃ t ≥ 0, f t = y := by
  by_cases hb : BddAbove I
  · let b := sSup I
    have hab : a ≤ b := le_csSup hb ha
    by_cases he : b ∈ I
    · refine ⟨fun t => min (a + max 0 t) b,
        fun _ _ h => min_le_min (by gcongr) le_rfl, ?_, ?_, ?_⟩
      · intro t ht; simp only [max_eq_left ht, add_zero, min_eq_left hab]
      · intro t
        exact hi.out ha he ⟨le_min (le_add_of_nonneg_right (le_max_left ..)) hab,
          min_le_right ..⟩
      · intro y hy hy'
        exact ⟨y - a, sub_nonneg.mpr hy', by
          simp only [max_eq_right (sub_nonneg.mpr hy'), add_sub_cancel,
            min_eq_left (show y ≤ b from le_csSup hb hy)]⟩
    · have hlt {y} (hy : y ∈ I) : y < b :=
        (le_csSup hb hy).lt_of_ne (fun e => he ((show y = b from e) ▸ hy))
      have hd : 0 < b - a := sub_pos.mpr (hlt ha)
      let f := fun t => b - (b - a) / (max 0 t + 1)
      have hm : Monotone f := fun _ _ h => sub_le_sub_left (by gcongr) _
      have hzero (t : ℝ) (ht : t ≤ 0) : f t = a := by
        simp only [f, max_eq_left ht, zero_add, div_one, sub_sub_cancel]
      refine ⟨f, hm, hzero, ?_, ?_⟩
      · intro t
        obtain ht | ht := le_total t 0
        · rw [hzero _ ht]; exact ha
        · have hl : f t < b := sub_lt_self _ (by positivity)
          obtain ⟨y, hy, hty⟩ := exists_lt_of_lt_csSup ⟨_, ha⟩ hl
          exact hi.out ha hy ⟨(hzero 0 le_rfl).symm.le.trans (hm ht), hty.le⟩
      · intro y hy hy'
        have hp := sub_pos.mpr (hlt hy)
        have ht : 0 ≤ (b - a) / (b - y) - 1 :=
          sub_nonneg.mpr ((one_le_div hp).mpr (sub_le_sub_left hy' _))
        exact ⟨_, ht, by
          dsimp only [f]
          rw [max_eq_right ht, sub_add_cancel,
            div_div_cancel₀ hd.ne', sub_sub_cancel]⟩
  · refine ⟨fun t => a + max 0 t, fun _ _ h => by beta_reduce; gcongr, ?_, ?_, ?_⟩
    · intro t ht; simp only [max_eq_left ht, add_zero]
    · intro t
      obtain ⟨y, hy, hl⟩ := not_bddAbove_iff.mp hb (a + max 0 t)
      exact hi.out ha hy ⟨le_add_of_nonneg_right (le_max_left ..), hl.le⟩
    · intro y hy hy'
      exact ⟨y - a, sub_nonneg.mpr hy', by
        simp only [max_eq_right (sub_nonneg.mpr hy'), add_sub_cancel]⟩

private lemma mono_map_top {A B : Type*} [LinearOrder A] [LinearOrder B] [Nonempty A]
    {f : A → B} (hm : Monotone f) (h : Function.Surjective f) :
    map f atTop = atTop := by
  rw [map_atTop_eq]
  refine Eq.trans ?_ (h.iInf_comp fun b => principal (Ici b))
  refine iInf_congr fun a => congrArg principal ?_
  exact Subset.antisymm (image_subset_iff.mpr fun _ hx => hm hx)
    (surjOn_Ici_of_monotone_surjective hm h a)

-- end internal

/-- Monotone surjective parametrization of any nonempty interval by ℝ,
with specified origin. -/
lemma exists_reparam (hi : I.OrdConnected) (ha : a ∈ I) :
    ∃ f : ℝ → ℝ, Continuous f ∧ Monotone f ∧ range f = I ∧ f 0 = a ∧
      Filter.map f atBot = botOf I ∧ Filter.map f atTop = topOf I := /-impl-/ by
  let J := {t | -t ∈ I}
  have hj : J.OrdConnected := ⟨fun _ hx _ hy _ h =>
    hi.out hy hx ⟨neg_le_neg h.2, neg_le_neg h.1⟩⟩
  have hja : -a ∈ J := show - -a ∈ I from (neg_neg a).symm ▸ ha
  obtain ⟨r, rm, r0, ri, rs⟩ := paramRight hi ha
  obtain ⟨l, lm, l0, li, ls⟩ := paramRight hj hja
  let f := fun t => r t - l (-t) - a
  have hm : Monotone f := fun _ _ h =>
    sub_le_sub (sub_le_sub (rm h) (lm (neg_le_neg h))) le_rfl
  have hr (t : ℝ) (ht : 0 ≤ t) : f t = r t := by
    dsimp only [f]
    rw [l0 _ (neg_nonpos.mpr ht), sub_neg_eq_add, add_sub_cancel_right]
  have hl (t : ℝ) (ht : t ≤ 0) : f t = -l (-t) := by
    dsimp only [f]
    rw [r0 _ ht, sub_right_comm, sub_self, zero_sub]
  have ran : range f = I := by
    apply le_antisymm
    · rintro _ ⟨t, rfl⟩
      rcases le_total 0 t with h | h
      · rw [hr t h]; exact ri t
      · rw [hl t h]; exact li _
    · intro y hy
      rcases le_total a y with h | h
      · obtain ⟨t, ht, rfl⟩ := rs y hy h
        exact ⟨_, hr t ht⟩
      · have hm' : - -y ∈ I := (neg_neg y).symm ▸ hy
        obtain ⟨t, ht, e⟩ := ls _ hm' (neg_le_neg h)
        exact ⟨-t, by rw [hl _ (neg_nonpos.mpr ht), neg_neg, e, neg_neg]⟩
  let g : ℝ → I := fun t => ⟨f t, ran ▸ mem_range_self t⟩
  have gm : Monotone g := fun _ _ h => hm h
  have gs : Function.Surjective g := by
    rintro ⟨y, hy⟩
    obtain ⟨t, rfl⟩ := show y ∈ range f from ran.symm ▸ hy
    exact ⟨t, rfl⟩
  refine ⟨f, continuous_subtype_val.comp (gm.continuous_of_surjective gs), hm, ran, ?_, ?_, ?_⟩
  · rw [hr 0 le_rfl, r0 0 le_rfl]
  · change map (Subtype.val ∘ g) atBot = map Subtype.val atBot
    have e : map g atBot = atBot :=
      mono_map_top (A := ℝᵒᵈ) (B := OrderDual I) gm.dual gs
    rw [← map_map, e]
  · change map (Subtype.val ∘ g) atTop = map Subtype.val atTop
    rw [← map_map, mono_map_top gm gs]

lemma Causal.leIn_top (hx : S.Causal x I) (hs : S.Regular 1)
    (hi : I.OrdConnected) (ha : a ∈ I) (hm : MapsTo x I D)
    (hp : p ∈ S.pts) (hd : p ∈ D) (ht : Tendsto x (topOf I) (𝓝 p)) :
    S.LeIn D (x a) p := /-impl-/ by
  obtain ⟨f, fc, fm, fr, f0, _, ftop⟩ := exists_reparam hi ha
  -- Compactify the upper end by running f on -t⁻¹-1 for -1 ≤ t < 0.
  let g (t : ℝ) := -t⁻¹ + -1
  have gc : ContinuousOn g (Iio 0) :=
    (continuousOn_id.inv₀ (fun _ hu => (mem_Iio.mp hu).ne)).neg.add continuousOn_const
  have gm : MonotoneOn g (Iio 0) := fun _ hs _ ht h =>
    add_le_add_left (neg_le_neg ((inv_le_inv_of_neg ht hs).mpr h)) _
  have gt : Tendsto g (𝓝[<] 0) atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_neg_atBot_atTop.comp tendsto_inv_nhdsLT_zero)
  have fi (t) : f t ∈ I := fr ▸ mem_range_self _
  let y := fun t => if t < 0 then x (f (g t)) else p
  have hy : EqOn y (x ∘ (f ∘ g)) (Iio 0) := fun _ h => ite_eq_left h
  have hc : S.Causal y (Iio 0) :=
    (hx.comp (fc.comp_continuousOn gc) (fun _ _ => fi _) (fm.comp_monotoneOn gm)).congr hy
  have ya : y (-1) = x a := by
    simp only [y, g, ite_eq_left neg_one_lt_zero, inv_neg, inv_one, neg_add_cancel, f0]
  have y0 : y 0 = p := ite_eq_right (lt_irrefl _)
  have yt : ContinuousOn y (Iic 0) := by
    intro t ht0
    obtain h | rfl := lt_or_eq_of_le (show t ≤ 0 from ht0)
    · exact (hc.cont _ h).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h))
    · rw [← Iio_insert]
      apply ContinuousWithinAt.insert
      rw [ContinuousWithinAt, y0]
      exact (ht.comp ((show Tendsto f atTop (topOf I) from ftop.le).comp gt)).congr'
        (mem_of_superset self_mem_nhdsWithin (fun _ h => (hy h).symm))
  have ym (t) : y t ∈ S.pts ∩ D := by
    dsimp only [y]
    split
    · exact ⟨hx.maps (fi _), hm (fi _)⟩
    · exact ⟨hp, hd⟩
  have hc' := hc.of_dense hs ordConnected_Iio Iio_subset_Iic_self
    (by rw [closure_Iio]) (fun t _ => (ym t).1) yt
  rw [← ya, ← y0]
  exact hc'.leIn neg_one_lt_zero.le Icc_subset_Iic_self (fun t _ => (ym t).2)

lemma Causal.le_top (hx : S.Causal x I) (hs : S.Regular 1)
    (hi : I.OrdConnected) (ha : a ∈ I)
    (hp : p ∈ S.pts) (ht : Tendsto x (topOf I) (𝓝 p)) :
    S.Le (x a) p := /-impl-/ by
  exact hx.leIn_top hs hi ha hx.maps hp hp ht

lemma Causal.leIn_bot (hx : S.Causal x I) (hs : S.Regular 1)
    (hi : I.OrdConnected) (ha : a ∈ I) (hm : MapsTo x I D)
    (hp : p ∈ S.pts) (hd : p ∈ D) (ht : Tendsto x (botOf I) (𝓝 p)) :
    S.LeIn D p (x a) := /-impl-/ by
  obtain ⟨f, fc, fm, fr, f0, fbot, _⟩ := exists_reparam hi ha
  let g := f ∘ Neg.neg
  have gi (t) : g t ∈ I := fr ▸ mem_range_self _
  have h : S.rev.Causal (x ∘ g) univ :=
    hx.comp_rev hs (fc.comp continuous_neg).continuousOn (fun _ _ => gi _)
      (fun _ _ _ _ h => fm (neg_le_neg h))
  have ht' : Tendsto (x ∘ g) (topOf univ) (𝓝 p) := by
    have hh : map g (topOf univ) = botOf I := by
      rw [topOf_univ, ← map_map, map_neg_atTop, fbot]
    exact ht.comp hh.le
  have hsr : S.rev.Regular 1 := hs.rev
  have e := (h.leIn_top hsr ordConnected_univ (mem_univ 0)
    (fun t _ => hm (gi t)) hp hd ht').unrev hs
  simpa only [g, Function.comp_apply, neg_zero, f0] using e

lemma Causal.le_bot (hx : S.Causal x I) (hs : S.Regular 1)
    (hi : I.OrdConnected) (ha : a ∈ I)
    (hp : p ∈ S.pts) (ht : Tendsto x (botOf I) (𝓝 p)) :
    S.Le p (x a) := /-impl-/ by
  exact hx.leIn_bot hs hi ha hx.maps hp hp ht

-- begin internal

private lemma reparam (hx : S.Causal x I) (hi : I.OrdConnected) (ha : a ∈ I) :
    ∃ f : ℝ → ℝ, (∀ t, f t ∈ I) ∧ Monotone f ∧ f 0 = a ∧ S.Causal (x ∘ f) univ ∧
      (S.Ends (x ∘ f) atBot → S.Ends x (botOf I)) ∧
      (S.Ends (x ∘ f) atTop → S.Ends x (topOf I)) := by
  obtain ⟨f, fc, fm, fr, f0, fbot, ftop⟩ := exists_reparam hi ha
  have fi (t) : f t ∈ I := fr ▸ mem_range_self _
  refine ⟨f, fi, fm, f0, hx.comp fc.continuousOn (fun t _ => fi t) (fm.monotoneOn _), ?_, ?_⟩
  · rw [← fbot]
    exact fun ⟨p, hp, e⟩ => ⟨p, hp, tendsto_map'_iff.mpr e⟩
  · rw [← ftop]
    exact fun ⟨p, hp, e⟩ => ⟨p, hp, tendsto_map'_iff.mpr e⟩

-- end internal

lemma Based.ends_botOf (h : S.Based) (hx : S.Causal x I)
    (hi : I.OrdConnected) (hne : I.Nonempty) :
    S.Ends x (botOf I) := /-impl-/ by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, _, _, _, hc, hb, _⟩ := reparam hx hi ha
  exact hb (h _ (hc.mono (subset_univ _)))

lemma Cauchy.hit_endless (h : S.Cauchy D) (hx : S.Causal x I)
    (hi : I.OrdConnected) (hne : I.Nonempty)
    (hb : ¬ S.Ends x (botOf I)) (ht : ¬ S.Ends x (topOf I)) :
    ∃ t ∈ I, x t ∈ D := /-impl-/ by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, fi, _, _, hc, hb', ht'⟩ := reparam hx hi ha
  obtain ⟨t, hmem⟩ := h.hit _ hc (hb.imp hb') (ht.imp ht')
  exact ⟨_, fi t, hmem⟩

lemma hit_domPlus (hx : S.Causal x I)
    (hi : I.OrdConnected) (hb : ¬ S.Ends x (botOf I))
    (ha : a ∈ I) (hd : x a ∈ S.DomPlus D) :
    ∃ t ∈ I, t ≤ a ∧ x t ∈ D := /-impl-/ by
  obtain ⟨f, fi, fm, f0, hc, hb', _⟩ := reparam hx hi ha
  obtain ⟨t, ht, hmem⟩ := hd.2 _ (hc.mono (subset_univ _)) (congrArg x f0) (hb.imp hb')
  exact ⟨_, fi t, (fm ht).trans f0.le, hmem⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
