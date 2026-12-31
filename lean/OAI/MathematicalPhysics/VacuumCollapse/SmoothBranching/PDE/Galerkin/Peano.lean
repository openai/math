module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Compact Euler argument

Elementary compactness device for constructing the evolution: Euler steps with uniformly
small velocity error in a pointwise-compact class give an exact solution there. Used on
high Sobolev balls, with the state variables evaluated in ordinary coordinates; no topology
on the class other than pointwise convergence is needed.

We package chains of steps using a two-point mean value inequality with an intermediate
witness; this composes exactly and passes to limits. Working on arbitrary finite sets of
times avoids interpolation assumptions on the maintained class.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin

set_option autoImplicit false

open Filter Set Topology

/-! ## Chaining steps -/

private lemma erase_extreme {S : Finset ℝ} {τ : ℝ} (hτ : τ ∈ S) {y : ℝ} (hy : y ∈ S)
    (hne : y ≠ τ) :
    ∃ p ∈ S, τ ≠ p ∧ ∃ q ∈ S.erase p, ∀ x ∈ S.erase p, q ∈ uIcc x p := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨p, hp, hmin⟩ := S.exists_min_image id ⟨τ, hτ⟩
    have ne : τ ≠ p := ((show p ≤ y from hmin _ hy).trans_lt h).ne'
    refine ⟨p, hp, ne, ?_⟩
    obtain ⟨q, hq, prev⟩ :=
      (S.erase p).exists_min_image id ⟨τ, Finset.mem_erase.mpr ⟨ne, hτ⟩⟩
    exact ⟨q, hq, fun _ hx ↦ mem_uIcc.mpr (.inr ⟨hmin _ (Finset.mem_of_mem_erase hq), prev _ hx⟩)⟩
  · obtain ⟨p, hp, hmax⟩ := S.exists_max_image id ⟨τ, hτ⟩
    have ne : τ ≠ p := (h.trans_le (hmax _ hy)).ne
    refine ⟨p, hp, ne, ?_⟩
    obtain ⟨q, hq, prev⟩ :=
      (S.erase p).exists_max_image id ⟨τ, Finset.mem_erase.mpr ⟨ne, hτ⟩⟩
    exact ⟨q, hq, fun _ hx ↦ mem_uIcc.mpr (.inl ⟨prev _ hx, hmax _ (Finset.mem_of_mem_erase hq)⟩)⟩

-- Finite grids. Extend across any gap by bisection, then peel off a time at the edge.

private lemma chain_finite {I : Set ℝ} (hI : I.OrdConnected) {τ : ℝ} {M : Type*}
    (D : ℝ → Set M) {v : M} (hv : v ∈ D τ)
    (R : ℝ → M → ℝ → M → Prop)
    (refl : ∀ {t}, t ∈ I → ∀ {a}, a ∈ D t → R t a t a)
    (symm : ∀ {t a s b}, R t a s b → R s b t a)
    (trans : ∀ {t a s b r c}, s ∈ uIcc t r → R t a s b → R s b r c → R t a r c)
    {δ : ℝ} (hδ : 0 < δ)
    (small : ∀ {t s}, t ∈ I → s ∈ I → t ∈ uIcc τ s → |s - t| ≤ δ →
      ∀ {a}, a ∈ D t → ∃ b ∈ D s, R t a s b)
    (S : Finset ℝ) (hτ : τ ∈ S) (hS : ↑S ⊆ I) :
    ∃ u : ℝ → M, u τ = v ∧ (∀ t ∈ S, u t ∈ D t) ∧
        ∀ t ∈ S, ∀ s ∈ S, R t (u t) s (u s) := by
  have grow (k : ℕ) : ∀ {t s}, t ∈ I → s ∈ I → t ∈ uIcc τ s → |s - t| ≤ 2 ^ k * δ →
      ∀ {a}, a ∈ D t → ∃ b ∈ D s, R t a s b := by
    induction k with
    | zero => simpa only [pow_zero, one_mul] using @small
    | succ k ih =>
      intro t s ht hs hts gap a ha
      rw [pow_succ] at gap
      let m := (t + s) / 2
      have mid : m ∈ uIcc t s ∧ t ∈ uIcc τ m ∧ m ∈ uIcc τ s := by
        simp only [mem_uIcc, m]
        rcases mem_uIcc.mp hts with h | h
        · refine ⟨.inl ⟨?_, ?_⟩, .inl ⟨h.1, ?_⟩, .inl ⟨?_, ?_⟩⟩ <;> linarith only [h.1, h.2]
        · refine ⟨.inr ⟨?_, ?_⟩, .inr ⟨?_, h.2⟩, .inr ⟨?_, ?_⟩⟩ <;> linarith only [h.1, h.2]
      have hm := hI.uIcc_subset ht hs mid.1
      have g : |(s - t) / 2| ≤ 2 ^ k * δ := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith only [gap]
      obtain ⟨b, hb, hab⟩ := ih ht hm mid.2.1
        (by rw [show m - t = (s - t) / 2 by dsimp [m]; ring]; exact g) ha
      obtain ⟨c, hc, hbc⟩ := ih hm hs mid.2.2
        (by rw [show s - m = (s - t) / 2 by dsimp [m]; ring]; exact g) hb
      exact ⟨c, hc, trans mid.1 hab hbc⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ t ∈ S, t = τ
    · refine ⟨fun _ ↦ v, rfl, ?_, ?_⟩
      · intro t ht; obtain rfl := h t ht; exact hv
      · intro t ht s hs; rw [h _ ht, h _ hs]; exact refl (hS hτ) hv
    push Not at h
    obtain ⟨y, hy, hne⟩ := h
    obtain ⟨p, hp, ne, q, hq, between⟩ := erase_extreme hτ hy hne
    have ht := Finset.mem_erase.mpr ⟨ne, hτ⟩
    obtain ⟨u, hu, good, chain⟩ :=
      ih (S.erase p) (Finset.erase_ssubset hp) ht (fun _ hx ↦ hS (Finset.mem_of_mem_erase hx))
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (|p - q| / δ) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨w, hw, link⟩ := grow k (hS (Finset.mem_of_mem_erase hq)) (hS hp)
      (between _ ht) ((div_le_iff₀ hδ).mp hk.le) (good _ hq)
    have along x (hx : x ∈ S.erase p) := trans (between x hx) (chain _ hx _ hq) link
    refine ⟨fun x ↦ if x = p then w else u x, (ite_eq_right ne).trans hu, ?_, ?_⟩
    · intro t ht
      beta_reduce
      split
      · subst t; exact hw
      · exact good _ (Finset.mem_erase.mpr ⟨by assumption, ht⟩)
    · intro t ht s hs
      beta_reduce
      split <;> split
      · subst t; subst s; exact refl (hS hp) hw
      · subst t; exact symm (along s (Finset.mem_erase.mpr ⟨by assumption, hs⟩))
      · subst s; exact along t (Finset.mem_erase.mpr ⟨by assumption, ht⟩)
      · exact chain _ (Finset.mem_erase.mpr ⟨by assumption, ht⟩)
          _ (Finset.mem_erase.mpr ⟨by assumption, hs⟩)

/-! ## Mean value witness -/

variable {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {K : Set (X → E)} {F : ℝ → (X → E) → X → E}

-- A Lipschitz secant with a witness for the slope residual against each trial slope.

private structure Sec (K : Set (X → E)) (F : ℝ → (X → E) → X → E)
    (M ε t : ℝ) (a : X → E) (s : ℝ) (b : X → E) : Prop where
  lip : ∀ x, dist (b x) (a x) ≤ M * |s - t|
  witness : ∀ x z, ∃ r ∈ uIcc t s, ∃ w ∈ K,
    (∀ y, dist (w y) (a y) ≤ M * |s - t|) ∧
    (∀ y, dist (w y) (b y) ≤ M * |s - t|) ∧
    dist (b x - s • z) (a x - t • z) ≤ (dist (F r w x) z + ε) * |s - t|

variable {M ε t s p : ℝ} {a b c : X → E}

private lemma dist_residual (x y z : E) (s t : ℝ) :
    dist (x - s • z) (y - t • z) = ‖x - y - (s - t) • z‖ := by
  rw [dist_eq_norm, sub_smul]; congr 1; abel

private lemma sec_of_step (ha : a ∈ K) (hM : 0 ≤ M)
    (lip : ∀ x, dist (b x) (a x) ≤ M * |s - t|)
    (err : ∀ x, ‖b x - a x - (s - t) • F t a x‖ ≤ ε * |s - t|) :
    Sec K F M ε t a s b := by
  refine ⟨lip, fun x z ↦ ⟨t, left_mem_uIcc, a, ha, ?_, ?_, ?_⟩⟩
  · intro; rw [dist_self]; exact mul_nonneg hM (abs_nonneg _)
  · intro; rw [dist_comm]; apply lip
  · rw [dist_residual,
      show b x - a x - (s - t) • z =
          (s - t) • (F t a x - z) + (b x - a x - (s - t) • F t a x) by rw [smul_sub]; abel,
      add_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ (err x))
    rw [norm_smul, Real.norm_eq_abs, dist_eq_norm, mul_comm]

private lemma Sec.symm (h : Sec K F M ε t a s b) : Sec K F M ε s b t a := by
  constructor
  · intro; rw [dist_comm, abs_sub_comm]; apply h.lip
  intro x z
  obtain ⟨r, hr, w, hw, ha, hb, last⟩ := h.witness x z
  rw [uIcc_comm, abs_sub_comm]
  exact ⟨r, hr, w, hw, hb, ha, (dist_comm ..).trans_le last⟩

public lemma split_gap {t p s : ℝ} (hp : p ∈ uIcc t s) : |s - t| = |s - p| + |p - t| := by
  rcases mem_uIcc.mp hp with hp | hp
  · rw [abs_of_nonneg (sub_nonneg.mpr (hp.1.trans hp.2)), abs_of_nonneg (sub_nonneg.mpr hp.2),
        abs_of_nonneg (sub_nonneg.mpr hp.1)]
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr (hp.1.trans hp.2)), abs_of_nonpos (sub_nonpos.mpr hp.1),
        abs_of_nonpos (sub_nonpos.mpr hp.2)]
    ring

private lemma sec_trans (hM : 0 ≤ M) (hp : p ∈ uIcc t s)
    (h : Sec K F M ε t a p c) (g : Sec K F M ε p c s b) :
    Sec K F M ε t a s b := by
  have split := split_gap hp
  constructor
  · intro x
    rw [split, mul_add]
    exact (dist_triangle _ (c x) _).trans (add_le_add (g.lip x) (h.lip x))
  intro x z
  obtain ⟨r, hr, u, hu, ua, uc, l⟩ := h.witness x z
  obtain ⟨r', hr', v, hv, vc, vb, l'⟩ := g.witness x z
  have both := (dist_triangle _ _ _).trans (add_le_add l' l)
  rw [split]
  -- Adopt whichever witness gave the weaker estimate.
  rcases le_total (dist (F r u x) z) (dist (F r' v x) z) with e | e
  · refine ⟨r', uIcc_subset_uIcc_right hp hr', v, hv, ?_, ?_, ?_⟩
    · intro y
      rw [mul_add]
      exact (dist_triangle ..).trans (add_le_add (vc y) (h.lip y))
    · intro y
      rw [mul_add]
      exact (vb y).trans (le_add_of_nonneg_right (mul_nonneg hM (abs_nonneg _)))
    · rw [mul_add]
      exact both.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (add_le_add e le_rfl) (abs_nonneg _)))
  · refine ⟨r, uIcc_subset_uIcc_left hp hr, u, hu, ?_, ?_, ?_⟩
    · intro y
      rw [mul_add]
      exact (ua y).trans (le_add_of_nonneg_left (mul_nonneg hM (abs_nonneg _)))
    · intro y
      rw [mul_add, add_comm]
      exact (dist_triangle ..).trans (add_le_add (uc y) ((dist_comm ..).trans_le (g.lip y)))
    · rw [mul_add]
      exact both.trans (add_le_add
        (mul_le_mul_of_nonneg_right (add_le_add e le_rfl) (abs_nonneg _)) le_rfl)

/-! ## Compactness -/

private lemma derivative {I : Set ℝ} (hI : I.OrdConnected)
    (cont : ContinuousOn (Function.uncurry F) (I ×ˢ K))
    {J : Type*} {l : Filter J} [l.NeBot] {ε : J → ℝ}
    {v : J → ℝ → X → E} {u : ℝ → X → E}
    (herr : Tendsto ε l (𝓝 0))
    (conv : ∀ s ∈ I, Tendsto (fun j ↦ v j s) l (𝓝 (u s)))
    (ht : I ∈ 𝓝 t) (hut : u t ∈ K)
    (sec : ∀ s ∈ I, ∀ᶠ j in l, Sec K F M (ε j) t (v j t) s (v j s))
    (x : X) :
    HasDerivAt (fun s ↦ u s x) (F t (u t) x) t := by
  -- pass to the limit in secants (s close to t, then large approximation index)
  let z := F t (u t) x
  have tI := mem_of_mem_nhds ht
  let L := (𝓝 t).curry l
  have S : Tendsto Prod.fst L (𝓝 t) := fun _ h ↦
    show ∀ᶠ s in 𝓝 t, ∀ᶠ _ in l, _ from Eventually.mono h (fun _ hs ↦ eventually_const.mpr hs)
  have N : Tendsto Prod.snd L l := fun _ h ↦
    show ∀ᶠ _ in 𝓝 t, ∀ᶠ _ in l, _ from eventually_const.mpr h
  have both : ∀ᶠ q in L, Sec K F M (ε q.2) t (v q.2 t) q.1 (v q.2 q.1) :=
    show ∀ᶠ s in 𝓝 t, ∀ᶠ _ in l, _ from Eventually.mono ht sec
  have : L.NeBot := by
    refine neBot_iff.mpr ?_
    intro h
    have hn : ∀ᶠ _ in L, False := by rw [h]; simp
    change (∀ᶠ _ in 𝓝 t, ∀ᶠ _ in l, False) at hn
    exact eventually_const.mp (eventually_const.mp hn)
  -- Intermediate witnesses approach (t, u t) by the Lipschitz bound.
  obtain ⟨r, hr⟩ := (both.mono fun _ h ↦ h.witness x z).choice
  obtain ⟨w, hw⟩ := (hr.mono fun _ h ↦ h.2).choice
  have rt : Tendsto r L (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (tendsto_const_nhds (x := t)).min S)
      (by simpa using (tendsto_const_nhds (x := t)).max S)
      (hr.mono fun _ h ↦ h.1.1) (hr.mono fun _ h ↦ h.1.2)
  have wt : Tendsto w L (𝓝 (u t)) := by
    rw [tendsto_pi_nhds]
    intro y
    have base := tendsto_pi_nhds.mp ((conv _ tI).comp N) y
    have err : Tendsto (fun q ↦ dist (w q y) (v q.2 t y)) L (𝓝 0) := by
      apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
        (hw.mono fun _ h ↦ h.2.1 y)
      simpa using ((S.sub_const t).abs.const_mul M)
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (Eventually.of_forall fun q ↦ dist_triangle _ (v q.2 t y) _)
    simpa using err.add (tendsto_iff_dist_tendsto_zero.mp base)
  have near : Tendsto (fun q ↦ (r q, w q)) L (𝓝[I ×ˢ K] (t, u t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨rt.prodMk_nhds wt, ?_⟩
    filter_upwards [hr, hw, S.eventually ht] with q hrq hwq hsq
    exact ⟨hI.uIcc_subset tI hsq hrq.1, hwq.1⟩
  have err : Tendsto (fun q ↦ dist (F (r q) (w q) x) z + ε q.2) L (𝓝 0) := by
    have image : Tendsto (fun q ↦ F (r q) (w q) x) L (𝓝 z) :=
      tendsto_pi_nhds.mp ((cont (t, u t) ⟨tI, hut⟩).tendsto.comp near) x
    simpa using (tendsto_iff_dist_tendsto_zero.mp image).add (herr.comp N)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro d hd
  have approx : ∀ᶠ q in L,
      dist (v q.2 q.1 x - q.1 • z) (v q.2 t x - t • z) ≤ d * |q.1 - t| := by
    filter_upwards [hw, err.eventually (gt_mem_nhds hd)] with q h (hq : _ < d)
    exact h.2.2.2.trans (mul_le_mul_of_nonneg_right hq.le (abs_nonneg _))
  have approx' : ∀ᶠ s in 𝓝 t, ∀ᶠ j in l,
      dist (v j s x - s • z) (v j t x - t • z) ≤ d * |s - t| := approx
  filter_upwards [approx', ht] with s h hs
  rw [← dist_residual, Real.norm_eq_abs]
  exact le_of_tendsto_of_tendsto
    (((tendsto_pi_nhds.mp (conv s hs) x).sub_const (s • z)).dist
      ((tendsto_pi_nhds.mp (conv t tI) x).sub_const (t • z)))
    tendsto_const_nhds h

/-- Euler stepping principle in a pointwise-compact class `K` of fields on arbitrary `X`.
In the open interval `I` one wants solutions with time derivative `F t u`, starting at `u₀` at
time `τ`. It suffices that for arbitrarily accurate approximations one can start in a class
`D τ` and repeatedly take Euler steps with small error (maintaining `D t ⊆ K`). -/
public theorem compact_euler
    {I : Set ℝ} (ho : IsOpen I) (hI : I.OrdConnected) {τ : ℝ} (hτ : τ ∈ I)
    (cp : IsCompact K) (cont : ContinuousOn (Function.uncurry F) (I ×ˢ K))
    {J : Type*} {l : Filter J} [l.NeBot]
    {ε : J → ℝ} (he : Tendsto ε l (𝓝 0)) (hM : 0 ≤ M)
    {v : J → X → E} {u₀ : X → E} (hv : Tendsto v l (𝓝 u₀))
    (step : ∀ᶠ j in l, ∃ δ > (0 : ℝ), ∃ D : ℝ → Set (X → E),
      (∀ t ∈ I, D t ⊆ K) ∧ v j ∈ D τ ∧
      ∀ t ∈ I, ∀ s ∈ I, t ∈ uIcc τ s → |s - t| ≤ δ → ∀ a ∈ D t, ∃ b ∈ D s,
        (∀ x, dist (b x) (a x) ≤ M * |s - t|) ∧
        ∀ x, ‖b x - a x - (s - t) • F t a x‖ ≤ ε j * |s - t|) :
    ∃ u : ℝ → X → E, u τ = u₀ ∧
      ∀ t ∈ I, u t ∈ K ∧ ∀ x, HasDerivAt (fun s ↦ u s x) (F t (u t) x) t := by
  classical
  let L := Ultrafilter.of (l ×ˢ (atTop : Filter (Finset ℝ)))
  have fst : Tendsto Prod.fst (L : Filter (J × Finset ℝ)) l :=
    tendsto_fst.mono_left (Ultrafilter.of_le (l ×ˢ (atTop : Filter (Finset ℝ))))
  have snd : Tendsto Prod.snd (L : Filter (J × Finset ℝ)) atTop :=
    tendsto_snd.mono_left (Ultrafilter.of_le (l ×ˢ (atTop : Filter (Finset ℝ))))
  let times (p : J × Finset ℝ) := insert τ (p.2.filter (· ∈ I))
  have ev (t) (ht : t ∈ I) : ∀ᶠ p in (L : Filter _), t ∈ times p := by
    filter_upwards [snd.eventually (eventually_ge_atTop {t})] with p hp
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hp (Finset.mem_singleton_self t), ht⟩)
  have approx : ∀ᶠ p in (L : Filter _), ∃ g : ℝ → X → E,
      g τ = v p.1 ∧ (∀ t ∈ times p, g t ∈ K) ∧
        ∀ t ∈ times p, ∀ s ∈ times p, Sec K F M (ε p.1) t (g t) s (g s) := by
    filter_upwards [fst.eventually step] with p hp
    obtain ⟨δ, hδ, D, sub, ini, small⟩ := hp
    have inI : ↑(times p) ⊆ I := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact hτ
      · exact (Finset.mem_filter.mp ht).2
    obtain ⟨g, init, good, chain⟩ := chain_finite hI D ini (Sec K F M (ε p.1))
      (by
        intro t ht a ha
        exact sec_of_step (sub _ ht ha) hM (by simp) (by simp))
      Sec.symm (fun h ↦ sec_trans hM h) hδ
      (by
        intro t s ht hs between gap a ha
        obtain ⟨b, hb, lip, err⟩ := small _ ht _ hs between gap _ ha
        exact ⟨b, hb, sec_of_step (sub _ ht ha) hM lip err⟩)
      (times p) (Finset.mem_insert_self ..) inI
    exact ⟨g, init, fun t ht ↦ sub _ (inI ht) (good _ ht), chain⟩
  obtain ⟨g, hg⟩ := approx.choice
  have limits (t) (ht : t ∈ I) : ∃ y ∈ K, Tendsto (fun p ↦ g p t) L (𝓝 y) := by
    exact cp.ultrafilter_le_nhds (L.map _) (le_principal_iff.mpr (by
      change ∀ᶠ p in (L : Filter _), g p t ∈ K
      filter_upwards [hg, ev t ht] with p hp ht' using hp.2.1 _ ht'))
  choose! u good conv using limits
  refine ⟨u, tendsto_nhds_unique_of_eventuallyEq (conv _ hτ) (hv.comp fst)
    (hg.mono fun _ h ↦ h.1), fun t ht ↦ ⟨good _ ht, ?_⟩⟩
  apply derivative hI cont (he.comp fst) conv (ho.mem_nhds ht) (good _ ht) (M := M)
  intro s hs
  filter_upwards [hg, ev t ht, ev s hs] with p hp ht' hs' using hp.2.2 _ ht' _ hs'

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Galerkin
