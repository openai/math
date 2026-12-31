module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalGlobalDef
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthChron
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthHorizonDynamics
import Mathlib.Analysis.Calculus.Deriv.Prod -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalPolygonal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalFaces -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalLocal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCompact -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI

-- internal

/-!
# Causality on each cylinder

The closed tube (`spacetime`) with temporal coordinate 0:

* Compact time slabs; `le_spacetime_limit`: closed causal relation,
  even with varying metric; `gh_spacetime`: global hyperbolicity
  in our sense allowing boundary.
* `ch_iff`: its chronology coincides with the straight-segment
  chain relation `Ch`. Persistence (`Ch.stable`) uses each link's
  strict cone inclusion and convexity of the tube.
* For `GoodSide`, the rim is a `Base` (entry face) in the outer
  cylinder; likewise after time reversal in the inner. Thus
  `GoodSide.gated` and push-up even at the boundary.
* `causal_segment`: projected ray flow.

These are single-cylinder results; no gluing or transit between
the cylinders here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

abbrev spacetime (g : GField) : ST :=
  ST.coord (tube 1) g

variable {k : ℕ∞} {s : Side} {g : GField} {x y z : X 4}

lemma regular_spacetime (h : ∀ x ∈ tube 1, GoodAt k g x) :
    (spacetime g).Regular k := /-impl-/
  ST.regular_coord_temporal (tube_thick zero_lt_one) h

lemma GoodSide.regular (h : GoodSide k s g) : (spacetime g).Regular k := /-impl-/
  regular_spacetime h.good

lemma interior_spacetime (g : GField) :
    (spacetime g).Interior x ↔ rad x < 1 := /-impl-/
  Atlas.interior_euclid.trans (by rw [tube_interior]; rfl)

lemma tempo_spacetime (h : (spacetime g).Regular 1) (hx : x ∈ tube 1) :
    (spacetime g).TempoAt (fun x => x 0) x := /-impl-/
  ST.tempoAt_time h hx

lemma time_spacetime (h : (spacetime g).Regular 1) (hl : (spacetime g).Le x y) :
    x 0 ≤ y 0 := /-impl-/
  hl.tempo fun _ => tempo_spacetime h

lemma strict_spacetime (h : (spacetime g).Regular 1) (hl : (spacetime g).Le x y)
    (hne : x ≠ y) :
    x 0 < y 0 := /-impl-/
  hl.strict h (fun _ => tempo_spacetime h) hne

/-! ## Closedness of the causal relation -/

section stability

variable {ι : Type*} {l : Ultrafilter ι} {G : ι → GField} {X' Y' : ι → X 4}

-- begin internal

private lemma le_to_slab (hg : (spacetime g).Regular 1) (h : (spacetime g).Le x y) :
    (spacetime g).LeIn (slab (Icc (x 0) (y 0))) x y := by
  obtain ⟨f, hf, m, rfl, rfl⟩ := h
  refine ⟨f, hf, fun t ht => slab_mem.mpr ⟨m ht, ?_, ?_⟩, rfl, rfl⟩
  · exact time_spacetime hg (hf.le ht.1 (Icc_subset_Icc le_rfl ht.2))
  · exact time_spacetime hg (hf.le ht.2 (Icc_subset_Icc ht.1 le_rfl))

private lemma slabs_capture
    (hx : Tendsto X' (l : Filter ι) (𝓝 x)) (hy : Tendsto Y' (l : Filter ι) (𝓝 y)) :
    ∃ K ⊆ tube 1, IsCompact K ∧
      ∀ᶠ i in (l : Filter ι), slab (Icc (X' i 0) (Y' i 0)) ⊆ K := by
  refine ⟨slab (Icc (x 0 - 1) (y 0 + 1)), fun _ h => (slab_mem.mp h).1,
    slab_compact isCompact_Icc, ?_⟩
  filter_upwards [
    (tendsto_pi_nhds.mp hx 0).eventually (le_mem_nhds (sub_lt_self _ zero_lt_one)),
    (tendsto_pi_nhds.mp hy 0).eventually (ge_mem_nhds (lt_add_one _))]
    with i lo hi z hz
  obtain ⟨hz, ht⟩ := slab_mem.mp hz
  exact slab_mem.mpr ⟨hz, Icc_subset_Icc lo hi ht⟩

private lemma choose_ev {E : Type*} [Nonempty E] {l : Filter ι} {P : ι → E → Prop}
    (h : ∀ᶠ i in l, ∃ x, P i x) : ∃ f : ι → E, ∀ᶠ i in l, P i (f i) :=
  ⟨fun i => Classical.epsilon (P i), h.mono fun _ hi => Classical.epsilon_spec hi⟩

private lemma lim_ev {E : Type*} [TopologicalSpace E] {s : Set E}
    (hs : IsCompact s) {f : ι → E} (hf : ∀ᶠ i in (l : Filter ι), f i ∈ s) :
    ∃ x ∈ s, Tendsto f (l : Filter ι) (𝓝 x) :=
  hs.ultrafilter_le_nhds' (l.map f) hf

-- end internal

/-- Closedness of the causal relation, assuming convergence of metric
values at moving points with limit between the endpoint times. -/
lemma le_spacetime_limit (hg : (spacetime g).Regular 1)
    (hx : Tendsto X' (l : Filter ι) (𝓝 x)) (hy : Tendsto Y' (l : Filter ι) (𝓝 y))
    (he : ∀ᶠ i in (l : Filter ι), (spacetime (G i)).Regular 1 ∧
      (spacetime (G i)).Le (X' i) (Y' i))
    (conv : ∀ z ∈ tube 1, x 0 ≤ z 0 → z 0 ≤ y 0 → ∀ Z,
      Tendsto Z (l : Filter ι) (𝓝 z) → (∀ᶠ i in (l : Filter ι), Z i ∈ tube 1) →
      Tendsto (fun i => G i (Z i)) (l : Filter ι) (𝓝 (g z))) :
    (spacetime g).Le x y := /-impl-/ by
  let E i := slab (Icc (X' i 0) (Y' i 0))
  obtain ⟨K, sk, ck, sub⟩ := slabs_capture hx hy
  refine (ST.limit_leIn_coord (d := fun _ => tube 1) (E := E) (g := G)
    hg sk ck ?_ ?_ hx hy).le
  · filter_upwards [he, sub] with i hi s using ⟨hi.1, s, le_to_slab hi.1 hi.2⟩
  -- To apply the coordinate limit theorem we still need uniform
  -- closeness to g(p) on a neighborhood (in the varying slab).
  -- Take a closed smaller neighborhood; a limit of counterexamples
  -- would violate closeness for g itself on this neighborhood.
  intro p hp ε hε
  obtain ⟨U, hU, u⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((ST.Regular.near hg).continuousOn p (sk hp) (Metric.ball_mem_nhds _ hε))
  obtain ⟨V, hV, cV, v⟩ := exists_mem_nhds_isClosed_subset hU
  refine ⟨V, hV, ?_⟩
  by_contra! fr
  obtain ⟨Z, hZ⟩ := choose_ev fr
  obtain ⟨z, ⟨zk, zv⟩, cv⟩ := lim_ev (f := Z) (ck.inter_right cV)
    ((hZ.and sub).mono fun _ h => And.intro (h.2 h.1.2.2.1) h.1.1)
  have span := hZ.mono fun _ h => (slab_mem.mp h.2.2.1).2
  have ct := tendsto_pi_nhds.mp cv 0
  have lim := conv z (sk zk)
    (le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hx 0) ct (span.mono fun _ => And.left))
    (le_of_tendsto_of_tendsto ct (tendsto_pi_nhds.mp hy 0) (span.mono fun _ => And.right))
    Z cv (hZ.mono fun _ h => h.2.1)
  have near := u (show z ∈ _ from ⟨v zv, sk zk⟩)
  obtain ⟨i, hi, d⟩ := (hZ.and (lim.eventually (Metric.isOpen_ball.mem_nhds near))).exists
  exact not_lt_of_ge hi.2.2.2 d

-- begin internal

private lemma lim_le (h : (spacetime g).Regular 1)
    (hx : Tendsto X' (l : Filter ι) (𝓝 x)) (hy : Tendsto Y' (l : Filter ι) (𝓝 y))
    (le : ∀ᶠ i in (l : Filter ι), (spacetime g).Le (X' i) (Y' i)) :
    (spacetime g).Le x y :=
  le_spacetime_limit (G := fun _ => g) h hx hy (le.mono fun _ e => ⟨h, e⟩)
    fun z hz _ _ _ cv m => ((ST.Regular.near h).continuousOn z hz).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨cv, m⟩)

private lemma lc_tube (g : GField) : (spacetime g).LC :=
  fun _ hp => ST.lcAt_coord _ _ hp
    (Eventually.of_forall fun _ hx => (tube_closed 1).closure_subset hx)

-- end internal

/-- Global hyperbolicity. No rim cone hypothesis needed. -/
lemma gh_spacetime (h : (spacetime g).Regular 1) : (spacetime g).GH := /-impl-/ by
  let S := spacetime g
  refine ⟨ST.strong_of_tempo h (lc_tube g) (fun _ => tempo_spacetime h), ?_, ?_⟩
  · have cl : IsClosed {z : X 4 × X 4 | S.Le z.1 z.2} := by
      apply isClosed_iff_ultrafilter.mpr
      intro z l hl m
      exact lim_le (l := l) h ((continuous_fst.tendsto z).mono_left hl)
        ((continuous_snd.tendsto z).mono_left hl) m
    exact ⟨fun z (hz : S.Le _ _) => ⟨hz.left, hz.right⟩,
      inter_subset_left.trans cl.closure_subset⟩
  · intro A B _ hA _ hB
    refine isCompact_iff_ultrafilter_le_nhds.mpr fun l hl => ?_
    have ev : ∀ᶠ z in (l : Filter (X 4)),
        (∃ x ∈ A, S.Le x z) ∧ ∃ y ∈ B, S.rev.Le y z := le_principal_iff.mp hl
    obtain ⟨X', mx⟩ := choose_ev (ev.mono fun _ => And.left)
    obtain ⟨Y', my⟩ := choose_ev (ev.mono fun _ => And.right)
    obtain ⟨x, xa, hx⟩ := lim_ev hA (mx.mono fun _ => And.left)
    obtain ⟨y, yb, hy⟩ := lim_ev hB (my.mono fun _ => And.left)
    have left := mx.mono fun _ => And.right
    have right := my.mono fun _ a => (ST.rev_le h).mp a.2
    -- Limits x, y in the compact end sets bound a fixed slab;
    -- use it for the intermediate point.
    obtain ⟨K, _, ck, sub⟩ := slabs_capture hx hy
    have bound : ∀ᶠ z in (l : Filter (X 4)), z ∈ K := by
      filter_upwards [left, right, sub] with z a b s
      exact s (slab_mem.mpr ⟨a.right, time_spacetime h a, time_spacetime h b⟩)
    obtain ⟨z, _, hz⟩ := lim_ev ck bound
    exact ⟨z, ⟨⟨x, xa, lim_le h hx hz left⟩,
      ⟨y, yb, (ST.rev_le h).mpr (lim_le h hz hy right)⟩⟩, tendsto_id'.mp hz⟩

/-! ## Chronology via polygons -/

lemma ch_iff (h : (spacetime g).Regular 1) :
    Ch g x y ↔ (spacetime g).Lt x y := /-impl-/ by
  have e : Step g = fun x y => x ∈ tube 1 ∧ y ∈ tube 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Timelike (g (x+t•(y-x))) dtCov (y-x) := by
    funext x y
    exact propext ⟨fun h => ⟨h.start, h.stop, h.time⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩
  unfold Ch
  rw [e]
  exact (ST.coord_lt_iff h (tube_convex 1)).symm

lemma Ch.le (hxy : Ch g x y) (h : (spacetime g).Regular 1) :
    (spacetime g).Le x y := /-impl-/
  ((ch_iff h).mp hxy).le h

lemma Ch.of_arc (h : (spacetime g).Regular 1) {a b : ℝ} {x v : ℝ → X 4}
    (hx : (spacetime g).Arc x v (Icc a b)) (hab : a < b) :
    Ch g (x a) (x b) := /-impl-/
  (ch_iff h).mpr (hx.lt hab Subset.rfl)

lemma Ch.of_curve (h : (spacetime g).Regular 1) {a b : ℝ} {x v : ℝ → X 4} (hab : a < b)
    (hm : MapsTo x (Icc a b) (tube 1))
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (v t) (Icc a b) t)
    (ht : ∀ t ∈ Icc a b, Timelike (g (x t)) dtCov (v t)) :
    Ch g (x a) (x b) := /-impl-/
  (ch_iff h).mpr ((ST.coord_lt_iff h (tube_convex 1)).mpr
    (ST.polygonal h (tube_convex 1) hab hm hx ht))

lemma Ch.start (h : Ch g x y) : x ∈ tube 1 := /-impl-/ by
  induction h with
  | single a => exact a.start
  | tail _ _ ih => exact ih

lemma Ch.stop (h : Ch g x y) : y ∈ tube 1 := /-impl-/ by
  cases h with
  | single a => exact a.stop
  | tail _ a => exact a.stop

lemma Ch.trans (h : Ch g x y) (h' : Ch g y z) : Ch g x z := /-impl-/
  Relation.TransGen.trans h h'

-- begin internal

private lemma step_inc (a : Step g x y) : x 0 < y 0 := by
  have p := (a.time 0 ⟨le_rfl, zero_le_one⟩).2
  simpa [dtCov] using p

-- end internal

lemma Ch.time (h : Ch g x y) : x 0 < y 0 := /-impl-/ by
  induction h with
  | single a => exact step_inc a
  | tail _ a ih => exact ih.trans (step_inc a)

-- begin internal

private lemma step_stable (h : Step g x y)
    (hx : Tendsto X' (l : Filter ι) (𝓝 x)) (hy : Tendsto Y' (l : Filter ι) (𝓝 y))
    (hm : ∀ᶠ i in (l : Filter ι), X' i ∈ tube 1 ∧ Y' i ∈ tube 1)
    (conv : ∀ z ∈ tube 1, x 0 ≤ z 0 → z 0 ≤ y 0 → ∀ Z,
      Tendsto Z (l : Filter ι) (𝓝 z) → (∀ᶠ i in (l : Filter ι), Z i ∈ tube 1) →
      Tendsto (fun i => G i (Z i)) (l : Filter ι) (𝓝 (g z))) :
    ∀ᶠ i in (l : Filter ι), Ch (G i) (X' i) (Y' i) := by
  suffices ∀ᶠ i in (l : Filter ι), ∀ t ∈ Icc (0 : ℝ) 1,
      Timelike (G i (X' i+t•(Y' i-X' i))) dtCov (Y' i-X' i) from
    (hm.and this).mono fun _ a => Relation.TransGen.single ⟨a.1.1, a.1.2, a.2⟩
  by_contra! no
  obtain ⟨T, hT⟩ := choose_ev no
  obtain ⟨t, ht, cv⟩ := lim_ev (f := T) isCompact_Icc (hT.mono fun _ a => a.1)
  have inc := sub_nonneg.mpr (step_inc h).le
  have C := tube_convex 1
  have lim := conv _ (C.add_smul_sub_mem h.start h.stop ht)
    (le_add_of_nonneg_right (mul_nonneg ht.1 inc))
    (le_sub_iff_add_le'.mp (mul_le_of_le_one_left inc ht.2))
    _ (hx.add (cv.smul (hy.sub hx)))
    ((hm.and hT).mono fun _ a => C.add_smul_sub_mem a.1.1 a.1.2 a.2.1)
  have ev := (lim.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hy.sub hx))).eventually
    (h.time t ht).eventually
  obtain ⟨i, hi, tm⟩ := (hT.and ev).exists
  exact hi.2 tm

-- end internal

/-- Persistence of chronology under convergence of metrics and endpoints. -/
lemma Ch.stable (h : Ch g x y)
    (hx : Tendsto X' (l : Filter ι) (𝓝 x)) (hy : Tendsto Y' (l : Filter ι) (𝓝 y))
    (hm : ∀ᶠ i in (l : Filter ι), X' i ∈ tube 1 ∧ Y' i ∈ tube 1)
    (conv : ∀ z ∈ tube 1, x 0 ≤ z 0 → z 0 ≤ y 0 → ∀ Z,
      Tendsto Z (l : Filter ι) (𝓝 z) → (∀ᶠ i in (l : Filter ι), Z i ∈ tube 1) →
      Tendsto (fun i => G i (Z i)) (l : Filter ι) (𝓝 (g z))) :
    ∀ᶠ i in (l : Filter ι), Ch (G i) (X' i) (Y' i) := /-impl-/ by
  induction h generalizing Y' with
  | single a => exact step_stable a hx hy hm conv
  | tail b a ih =>
    have first := ih tendsto_const_nhds (hm.mono fun _ h => ⟨h.1, a.start⟩)
      (fun z hz lo hi => conv z hz lo (hi.trans (step_inc a).le))
    have last := step_stable (G := G) a tendsto_const_nhds hy
      (hm.mono fun _ h => ⟨a.start, h.2⟩)
      (fun z hz lo hi => conv z hz ((Ch.time b).le.trans lo) hi)
    exact (first.and last).mono fun _ h => h.1.trans h.2

lemma Ch.near (h : Ch g x y) (hg : ContinuousOn g (tube 1)) :
    ∃ U ∈ 𝓝[tube 1] x, ∃ V ∈ 𝓝[tube 1] y, ∀ a ∈ U, ∀ b ∈ V, Ch g a b := /-impl-/ by
  have ev : {p : X 4 × X 4 | Ch g p.1 p.2} ∈ 𝓝[tube 1] x ×ˢ 𝓝[tube 1] y := by
    refine mem_iff_ultrafilter.mpr fun l hl => ?_
    obtain ⟨hx, mx⟩ := tendsto_nhdsWithin_iff.mp (tendsto_fst.mono_left hl)
    obtain ⟨hy, my⟩ := tendsto_nhdsWithin_iff.mp (tendsto_snd.mono_left hl)
    exact h.stable (G := fun _ => g) hx hy (mx.and my) fun z hz _ _ _ cv m =>
      (hg z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨cv, m⟩)
  obtain ⟨U, hU, V, hV, H⟩ := mem_prod_iff.mp ev
  exact ⟨U, hU, V, hV, fun a ha b hb => H (show (a, b) ∈ _ from ⟨ha, hb⟩)⟩

end stability

/-! ## Boundary causality: the rim -/

-- begin internal

private lemma rim_lt (h : GoodSide k s g) {v : X 4} (hx : rad x = 1)
    (hv : Future (g x) dtCov v) (hne : v ≠ 0) :
    s.sign * fderiv ℝ rad x v < 0 := by
  have o : Temporal (g x) := h.regular.oriented x hx.le
  have t : 0 < v 0 := by simpa [dtCov] using o.dot_pos hv hne
  have a := h.rim x _ hx (hv.smul (inv_pos.mpr t).le)
    (by simp [t.ne'])
  rw [map_smul, smul_eq_mul, mul_left_comm] at a
  exact neg_of_mul_neg_right a (inv_pos.mpr t).le

private lemma radial_base {τ : X 4 → X 4} (h : (ST.coord (tube 1) g τ).Regular 1)
    (inward : ∀ x, rad x = 1 → ∀ v, Future (g x) (τ x) v → v ≠ 0 → fderiv ℝ rad x v < 0) :
    (ST.coord (tube 1) g τ).Base {x | rad x = 1} := by
  refine ⟨fun _ (hx : _ = _) => hx.le, ?_, fun x hx hn =>
    (interior_spacetime g).mpr (lt_of_le_of_ne hx hn)⟩
  intro x hx
  change rad x = 1 at hx
  refine ST.baseAt_coord (f := fun y => 1 - rad y) h hx.le hx ?_ ?_
    (Eventually.of_forall fun y => (show rad y ≤ 1 ↔ _ from sub_nonneg.symm))
    (Eventually.of_forall fun _ => (sub_eq_zero.trans eq_comm).symm)
  · exact contDiffAt_const.sub (rad_cAt (by rw [hx]; norm_num))
  · rw [fderiv_const_sub]
    exact fun v hv hn => neg_pos.mpr (inward x hx v hv hn)

-- end internal

lemma GoodSide.base_inner (h : GoodSide k .inner g) (hk : 1 ≤ k) :
    (spacetime g).rev.Base {x | rad x = 1} := /-impl-/ by
  refine radial_base (h.regular.of_le hk).rev fun x hx v hv hn => ?_
  have vf : (spacetime g).Future x (-v) := ST.future_rev.mp hv
  simpa [Side.sign] using rim_lt h hx vf (neg_ne_zero.mpr hn)

lemma GoodSide.base_outer (h : GoodSide k .outer g) (hk : 1 ≤ k) :
    (spacetime g).Base {x | rad x = 1} := /-impl-/
  radial_base (h.regular.of_le hk) fun _ hx _ hv hn => by
    simpa [Side.sign] using rim_lt h hx hv hn

lemma GoodSide.gated (h : GoodSide k s g) (hk : 1 ≤ k) : (spacetime g).Gated := /-impl-/ by
  have reg := h.regular.of_le hk
  cases s with
  | inner => simpa only [ST.rev_rev] using ((h.base_inner hk).gated reg.rev).rev
  | outer => exact (h.base_outer hk).gated reg

lemma Ch.trans_le (hxy : Ch g x y) (h : GoodSide k s g) (hk : 1 ≤ k)
    (hyz : (spacetime g).Le y z) :
    Ch g x z := /-impl-/ by
  have r := h.regular.of_le hk
  exact (ch_iff r).mpr (ST.Lt.trans_le ((ch_iff r).mp hxy) r (h.gated hk) hyz)

lemma le_trans_ch (h : GoodSide k s g) (hk : 1 ≤ k)
    (hxy : (spacetime g).Le x y) (hyz : Ch g y z) :
    Ch g x z := /-impl-/ by
  have r := h.regular.of_le hk
  exact (ch_iff r).mpr (ST.Le.trans_lt hxy r (h.gated hk) ((ch_iff r).mp hyz))

/-! ## Causality of null bicharacteristics -/

open Ray -- internal

lemma causal_segment (h : (spacetime g).Regular 1) {a b : ℝ} {z : Ray.Phase 3}
    (hz : Ray.Segment g a b z (tube 1)) :
    (spacetime g).Causal (fun t => Ray.event t (Ray.flow g 0 a t z)) (uIcc a b) := /-impl-/ by
  refine ST.causal_coord (v := fun t => event 1 (rhs g 0 t (flow g 0 a t z))) h
    ordConnected_uIcc (fun _ ht => (hz.mono ht).mem) ?_
    (fun _ ht => (hz.mono ht).flows.good.future_base (le_refl (0 : ℝ)))
  intro t ht
  have der := (hasDerivAt_id' t).prodMk (hz.mono ht).flows.hasDerivAt.fst
  exact ((X.consEquiv 3).hasFDerivAt.comp_hasDerivAt t der).hasDerivWithinAt

lemma le_segment (h : (spacetime g).Regular 1) {a b : ℝ} (hab : a ≤ b) {z : Ray.Phase 3}
    (hz : Ray.Segment g a b z (tube 1)) :
    (spacetime g).Le (Ray.event a z) (Ray.event b (Ray.flow g 0 a b z)) := /-impl-/ by
  simpa only [flow_self] using (causal_segment h hz).le hab
    (by rw [uIcc_of_le hab])

lemma le_segment_of_ge (h : (spacetime g).Regular 1) {a b : ℝ} (hab : b ≤ a) {z : Ray.Phase 3}
    (hz : Ray.Segment g a b z (tube 1)) :
    (spacetime g).Le (Ray.event b (Ray.flow g 0 a b z)) (Ray.event a z) := /-impl-/ by
  simpa only [flow_self] using (causal_segment h hz).le hab
    (by rw [uIcc_of_ge hab])

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl
