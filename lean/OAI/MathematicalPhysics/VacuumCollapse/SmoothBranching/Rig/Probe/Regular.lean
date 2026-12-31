module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Rank surgery (Ma3): regular perturbations

We need rank at a successful design selected only by topology. The readings whose
differential ought to be surjective need not define success; they may be defined
only locally and depend on auxiliary mark parameters available only continuously
(or even compactly).

Here is a variant of Ma3.2. Consider **regular designs** (a filter on design
parameter and input). These can be achieved simultaneously throughout the compact
design box by a small perturbation of a continuous input family. We needn't show
the whole regular set is open in the product! We do require a dense open condition
on shifts of any one sufficiently tame input family at a time, instead of a measure
argument for a fixed finite-dimensional family of perturbations. To check it, we
may therefore use *one probe at a time* instead of combining probe families.

`Regular.avoidZero` is the local transversality fact: a map to a normed space with
high-rank vertical differential at a point stays nonzero for regular designs near
it. Apply this to the differential of a scalar reading with high-rank Hessian.
`Regular.compact` handles auxiliary parameters (e.g., the vector of coefficients
of a combination of readings). `Regular.perturb` gives the perturbed family; then
one can use topological arguments for existence of a successful design.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe

set_option autoImplicit false

public section
noncomputable section

open Filter Set Metric
open scoped Topology NNReal FastInstances FastInstances.Normed

/-- Filter of regular designs. -/
def Regular (X E : Type*) [MetricSpace X] [NormedAddCommGroup E] : Filter (X × E) where
  sets := {s | ∀ k : Set X, IsCompact k → ∀ b : X → E, (∃ C, LipschitzOnWith C b k) →
    Dense (interior {q | ∀ x ∈ k, (x, b x + q) ∈ s})}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst k hk b hb
    apply Dense.mono _ (hs k hk b hb)
    exact interior_mono fun _ h x hx => hst (h x hx)
  inter_sets := by
    intro s t hs ht k hk b hb
    refine ((hs k hk b hb).inter_of_isOpen_left (ht k hk b hb) isOpen_interior).mono ?_
    rw [← interior_inter]
    exact interior_mono fun _ h x hx => ⟨h.1 x hx, h.2 x hx⟩

variable {X E Y : Type*}

namespace Regular

section Compact
variable [MetricSpace X] [NormedAddCommGroup E] [MetricSpace Y]

private theorem project {P : X → Y → E → Prop}
    (h : ∀ᶠ z in Regular (X × Y) E, P z.1.1 z.1.2 z.2)
    {k : Set Y} (hk : IsCompact k) :
    ∀ᶠ z in Regular X E, ∀ y ∈ k, P z.1 y z.2 := by
  intro s hs b hb
  obtain ⟨C, hb⟩ := hb
  have hb' : LipschitzOnWith C (fun p => b p.1) (s ×ˢ k) := by
    intro x hx y hy
    refine (hb hx.1 hy.1).trans ?_
    rw [Prod.edist_eq]
    gcongr
    exact le_max_left _ _
  apply Dense.mono _ (h _ (hs.prod hk) _ ⟨_, hb'⟩)
  exact interior_mono fun _ hq x hx y hy => hq (x, y) ⟨hx, hy⟩

variable [WeaklyLocallyCompactSpace Y]

private theorem at_aux {x : X} {e : E} {y : Y} :
    Tendsto (fun p : (X × E) × Y => ((p.1.1, p.2), p.1.2))
      ((Regular X E ⊓ 𝓝 (x, e)) ×ˢ 𝓝 y)
      (Regular (X × Y) E ⊓ 𝓝 ((x, y), e)) := by
  rw [tendsto_inf]
  constructor
  · obtain ⟨k, hk, hky⟩ := exists_compact_mem_nhds y
    intro s hs
    have hp := project (P := fun x y e => ((x, y), e) ∈ s) hs hk
    refine mem_prod_iff.mpr ⟨_, hp.filter_mono inf_le_left, _, hky, ?_⟩
    exact fun _ h => h.1 _ h.2
  · have h : Continuous (fun p : (X × E) × Y => ((p.1.1, p.2), p.1.2)) := by fun_prop
    apply (h.tendsto ((x, e), y)).mono_left
    simp only [nhds_prod_eq]
    exact Filter.prod_mono inf_le_right le_rfl

/-- A regular condition locally at every point of compact auxiliary parameter
space holds for regular designs on a uniform neighbourhood of that space. -/
theorem compact {x : X} {e : E} {k : Set Y} {P : X → Y → E → Prop} (hk : IsCompact k)
    (h : ∀ y ∈ k, ∀ᶠ z in Regular (X × Y) E ⊓ 𝓝 ((x, y), e), P z.1.1 z.1.2 z.2) :
    ∃ s ∈ 𝓝ˢ k, ∀ᶠ z in Regular X E ⊓ 𝓝 (x, e), ∀ y ∈ s, P z.1 y z.2 := by
  have hp : ∀ᶠ p in ((Regular X E ⊓ 𝓝 (x, e)) ×ˢ 𝓝ˢ k), P p.1.1 p.2 p.1.2 :=
    hk.mem_prod_nhdsSet_of_forall fun y hy => at_aux.eventually (h y hy)
  obtain ⟨t, ht, s, hs, hst⟩ := mem_prod_iff.mp hp
  exact ⟨s, hs, mem_of_superset ht fun z hz y hy => @hst (z, y) ⟨hz, hy⟩⟩

end Compact

section Avoid
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Module in
private theorem probe (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {L : E →ₗ[ℝ] Y} (h : ¬ FiniteDimensional ℝ L.range) :
    ∃ v : P →L[ℝ] E, Function.Injective (fun p => L (v p)) := by
  obtain ⟨u, hu⟩ := Free.exists_linearMap_injective_of_lift_rank_lt
      (R := ℝ) (M := P) (N' := L.range) (by
    apply lt_of_lt_of_le (b := Cardinal.aleph0)
    · exact Cardinal.lift_lt_aleph0.mpr (rank_lt_aleph0_iff.mpr inferInstance)
    · exact le_of_not_gt fun h' => h (rank_lt_aleph0_iff.mp (Cardinal.lift_lt_aleph0.mp h')))
  obtain ⟨w, hw⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  refine ⟨(w.comp u).toContinuousLinearMap, fun x y hxy => hu ?_⟩
  change LinearMap.id (R := ℝ) (u x) = LinearMap.id (R := ℝ) (u y)
  rw [← hw]
  exact Subtype.ext hxy

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

private theorem transverse {f : E → Y} {L : E →L[ℝ] Y} {x : E}
    (hf : HasStrictFDerivAt f L x)
    {v : P →L[ℝ] E} (hv : Function.Injective (L ∘ v)) :
    ∃ s ∈ 𝓝 x, ∃ C : ℝ≥0, ∀ a ∈ s, ∀ b ∈ s, f a = f b →
      ∀ p, ‖p‖ ≤ C * ‖a - b - v p‖ := by
  obtain ⟨K, hK, hanti⟩ := (L.comp v).toLinearMap.injective_iff_antilipschitz.mp hv
  have : 0 < (K : ℝ) := hK
  let c : ℝ := (K : ℝ)⁻¹
  have hc : 0 < c := by positivity
  let ε := c / 2 / (‖v‖ + 1)
  have hε : 0 < ε := by positivity
  have hvε : ε * ‖v‖ ≤ c / 2 :=
    calc ε * ‖v‖
      _ ≤ ε * (‖v‖ + 1) := by gcongr; simp
      _ = c / 2 := div_mul_cancel₀ _ (by positivity)
  have h := hf.isLittleO.bound hε
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp h
  refine ⟨s ∩ t, inter_mem hs ht, ⟨(ε + ‖L‖) / (c / 2), by positivity⟩, ?_⟩
  intro a ha b hb hab p
  have hL : ‖L (a - b)‖ ≤ ε * ‖a - b‖ := by
    have h' := @h (a, b) ⟨ha.1, hb.2⟩
    change ‖f a - f b - L (a - b)‖ ≤ _ at h'
    rwa [hab, sub_self, zero_sub, norm_neg] at h'
  have hm : c * ‖p‖ ≤ ε * (‖a - b - v p‖ + ‖v‖ * ‖p‖) + ‖L‖ * ‖a - b - v p‖ :=
    calc c * ‖p‖
      _ ≤ ‖L (v p)‖ := by
        apply (inv_mul_le_iff₀ this).mpr
        simpa only [map_zero, dist_zero_right] using! hanti.le_mul_dist p 0
      _ ≤ ‖L (a - b)‖ + ‖L (a - b - v p)‖ := by
        rw [map_sub L (a - b)]
        simpa using norm_sub_le (L (a - b)) (L (a - b) - L (v p))
      _ ≤ _ := by
        refine add_le_add (hL.trans ?_) (L.le_opNorm _)
        gcongr
        refine le_trans ?_ (add_le_add le_rfl (v.le_opNorm p))
        simpa using norm_add_le (a - b - v p) (v p)
  change _ ≤ (ε + ‖L‖) / (c / 2) * _
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [hm, mul_le_mul_of_nonneg_right hvε (norm_nonneg p)]

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

open Module

omit [FiniteDimensional ℝ P] in
private theorem graphDense (hd : finrank ℝ X < finrank ℝ P)
    {s : Set P} {g : s → X} {C : ℝ≥0} (hg : AntilipschitzWith C g) : Dense sᶜ := by
  apply dense_compl_of_dimH_lt_finrank
  calc
    dimH s ≤ dimH (univ : Set s) := by
      have h : Isometry (Subtype.val (p := (· ∈ s))) := fun _ _ => rfl
      simpa using h.lipschitzWith.dimH_range_le
    _ ≤ dimH (univ : Set X) := (hg.le_dimH_image _).trans (dimH_mono (subset_univ _))
    _ < _ := by rw [Real.dimH_univ_eq_finrank]; exact_mod_cast hd

omit [NormedSpace ℝ E] in
private theorem shiftBack {X : Type*} [MetricSpace X] {k : Set X} (hk : IsCompact k) {b : X → E}
    (hb : ContinuousOn b k) {s : Set (X × E)} {q : E}
    (h : ∀ x ∈ k, (x, b x + q) ∈ interior s) :
    q ∈ interior {y | ∀ x ∈ k, (x, b x + y) ∈ s} := by
  have hg := hk.image_of_continuousOn (continuousOn_id.prodMk hb)
  have h' : ∀ᶠ y in 𝓝 q, ∀ p ∈ (fun x => (x, b x)) '' k, (p.1, p.2 + y) ∈ s := by
    apply hg.eventually_forall_of_forall_eventually
    rintro _ ⟨x, hx, rfl⟩
    have hc : Continuous (fun z : E × (X × E) => (z.2.1, z.2.2 + z.1)) := by fun_prop
    exact hc.continuousAt (mem_interior_iff_mem_nhds.mp (h x hx))
  exact mem_interior_iff_mem_nhds.mpr <| h'.mono fun y hy x hx => hy _ ⟨x, hx, rfl⟩

omit [FiniteDimensional ℝ P] in
private theorem regular_of_thin (hd : finrank ℝ X < finrank ℝ P)
    {s : Set (X × E)} (hs : IsClosed s) {v : P →L[ℝ] E} {C : ℝ≥0}
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ p, ‖p‖ ≤ C * ‖a - b - (0, v p)‖) :
    sᶜ ∈ Regular X E := by
  intro k hk b hb q
  obtain ⟨B, hB⟩ := hb
  let S := {p | ∃ x ∈ k, (x, b x + (q + v p)) ∈ s}
  have hbad (p : S) : ∃ x ∈ k, (x, b x + (q + v p)) ∈ s := p.property
  choose x hx hxs using hbad
  have hanti : AntilipschitzWith (C * max 1 B) x := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro p r
    have hi := h _ (hxs p) _ (hxs r) ((p : P) - r)
    have heq : (x p, b (x p) + (q + v p)) - (x r, b (x r) + (q + v r)) - (0, v ((p : P) - r))
        = (x p, b (x p)) - (x r, b (x r)) := by
      ext
      · simp
      · simp only [Prod.snd_sub, map_sub]
        abel
    rw [heq, ← dist_eq_norm, ← dist_eq_norm] at hi
    rw [NNReal.coe_mul, mul_assoc]
    have hid : LipschitzOnWith 1 id k := fun _ _ _ _ => by simp
    exact hi.trans (mul_le_mul_of_nonneg_left ((hid.prodMk hB).dist_le_mul _ (hx p) _ (hx r))
      C.coe_nonneg)
  rw [mem_closure_iff_nhds]
  intro t ht
  have ht' : {p | q + v p ∈ t} ∈ 𝓝 (0 : P) :=
    (continuous_const.add v.continuous).continuousAt (by simpa)
  obtain ⟨p, hp₁, hp₂⟩ := mem_closure_iff_nhds.mp ((graphDense hd hanti) 0) _ ht'
  refine ⟨q + v p, hp₁, shiftBack hk hB.continuousOn fun y hy => ?_⟩
  rw [hs.isOpen_compl.interior_eq]
  exact fun hn => hp₂ ⟨y, hy, hn⟩

/-- Local rank avoidance, using a probe with injective vertical differential. -/
theorem avoidZero_of_probe {f : X × E → Y} {z : X × E} {L : (X × E) →L[ℝ] Y}
    (hf : HasStrictFDerivAt f L z)
    (hr : f z = 0 →
      ∃ v : (X × ℝ) →L[ℝ] E, Function.Injective (fun p => L (0, v p))) :
    ∀ᶠ w in Regular X E ⊓ 𝓝 z, f w ≠ 0 := by
  by_cases hz : f z = 0
  swap
  · exact (hf.continuousAt.eventually_ne hz).filter_mono inf_le_right
  obtain ⟨v, hv⟩ := hr hz
  let V := (ContinuousLinearMap.inr ℝ X E).comp v
  obtain ⟨s, hs, C, hC⟩ := transverse hf (v := V) hv
  obtain ⟨_, t, ht, hft⟩ := hf.exists_lipschitzOnWith
  obtain ⟨r, hr, hr', hrst⟩ := exists_mem_nhds_isClosed_subset (inter_mem hs ht)
  have hfr := hft.continuousOn.mono (hrst.trans inter_subset_right)
  have hclosed := hfr.preimage_isClosed_of_isClosed hr' (isClosed_singleton (x := 0))
  have hd : finrank ℝ X < finrank ℝ (X × ℝ) := by simp
  have hr₀ : (r ∩ f ⁻¹' {0})ᶜ ∈ Regular X E :=
    regular_of_thin hd hclosed (v := v) (fun a ha b hb =>
      hC a (hrst ha.1).1 b (hrst hb.1).1 ((mem_singleton_iff.mp ha.2).trans hb.2.symm))
  exact mem_of_superset (inter_mem_inf hr₀ hr) fun _ h h0 => h.1 ⟨h.2, h0⟩

/-- Local rank avoidance. Infinite-rank vertical differential implies regular
designs nearby miss zero. -/
theorem avoidZero {f : X × E → Y} {z : X × E} {L : (X × E) →L[ℝ] Y}
    (hf : HasStrictFDerivAt f L z)
    (hr : f z = 0 →
      ¬ FiniteDimensional ℝ (L.comp (ContinuousLinearMap.inr ℝ X E)).range) :
    ∀ᶠ w in Regular X E ⊓ 𝓝 z, f w ≠ 0 :=
  avoidZero_of_probe hf (fun hz => probe (X × ℝ) (hr hz))

end Avoid

section Perturb
variable [MetricSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Elementary convex selection lemma. -/
private theorem select {k : Set X} (hk : IsCompact k) {S : X → Set Y}
    (hc : ∀ x ∈ k, Convex ℝ (S x))
    (hl : ∀ x ∈ k, ∃ v, ∀ᶠ y in 𝓝[k] x, v ∈ S y) :
    ∃ f : X → Y, LocallyLipschitz f ∧ ∀ x ∈ k, f x ∈ S x := by
  -- Cover with finitely many patches on each of which we can improve
  -- a candidate solution without disturbing membership already achieved.
  suffices ∀ f : X → Y, LocallyLipschitz f → ∃ g : X → Y,
      LocallyLipschitz g ∧ ∀ y ∈ k, y ∈ k ∨ f y ∈ S y → g y ∈ S y by
    obtain ⟨g, hg, h⟩ := this _ (.const 0)
    exact ⟨g, hg, fun x hx => h x hx (.inl hx)⟩
  refine hk.induction_on (p := fun t => ∀ f : X → Y, LocallyLipschitz f → ∃ g : X → Y,
      LocallyLipschitz g ∧ ∀ y ∈ k, y ∈ t ∨ f y ∈ S y → g y ∈ S y) ?_ ?_ ?_ ?_
  · exact fun f hf => ⟨f, hf, by simp⟩
  · intro t t' htt' h f hf
    obtain ⟨g, hg, h⟩ := h f hf
    exact ⟨g, hg, fun y hy h' => h y hy (h'.imp_left fun h => htt' h)⟩
  · intro t t' h h' f hf
    obtain ⟨g, hg, h⟩ := h f hf
    obtain ⟨j, hj, h'⟩ := h' g hg
    refine ⟨j, hj, fun y hy h'' => h' y hy ?_⟩
    by_cases hyt : y ∈ t'
    · exact .inl hyt
    · exact .inr (h y hy (h''.imp_left fun a => a.resolve_right hyt))
  · intro x hx
    obtain ⟨v, hv⟩ := hl x hx
    obtain ⟨r, hr, hrv⟩ := Metric.mem_nhdsWithin_iff.mp hv
    refine ⟨ball x (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)), ?_⟩
    intro f hf
    let u y := max 0 (min 1 (2 * (dist y x / r) - 1))
    have hu : LocallyLipschitz u := by
      have h : ContDiff ℝ 1 (fun t : ℝ => 2 * (t / r) - 1) := by fun_prop
      exact (LocallyLipschitz.const _).max ((LocallyLipschitz.const _).min
        (h.locallyLipschitz.comp (LipschitzWith.dist_left x).locallyLipschitz))
    let F (p : ℝ × Y) := p.1 • p.2 + (1 - p.1) • v
    have hF : ContDiff ℝ 1 F := by unfold F; fun_prop
    refine ⟨_, hF.locallyLipschitz.comp (hu.prodMk hf), ?_⟩
    intro y hy h
    change u y • f y + (1 - u y) • v ∈ S y
    rcases h with h | h
    · have hlt : dist y x / r ≤ 1 / 2 :=
        (div_le_iff₀ hr).mpr (by linarith only [mem_ball.mp h])
      have hz : u y = 0 := max_eq_left (min_le_of_right_le (by linarith only [hlt]))
      simpa only [hz, zero_smul, sub_zero, one_smul, zero_add] using
        (show v ∈ S y from hrv ⟨ball_subset_ball (half_le_self hr.le) h, hy⟩)
    by_cases hyB : y ∈ ball x r
    · exact hc y hy h (hrv ⟨hyB, hy⟩) (le_max_left _ _)
        (sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _))) (add_sub_cancel ..)
    · have hge := (one_le_div hr).mpr (le_of_not_gt (mt mem_ball.mpr hyB))
      have hz : u y = 1 := by
        dsimp [u]
        rw [min_eq_left (by linarith only [hge]), max_eq_right zero_le_one]
      simpa [hz]

/-- Perturb the continuous input family on a compact design parameter space.
Inputs lie in `E`; `j` allows lifting to higher regularity at the same time.
Any regular condition holding locally along the graph (may include a closeness
condition when the design parameter lies in `k`) can be achieved uniformly.
The new parameter dependence need only be continuous here: the surgery argument
gives rank with the design parameter frozen. -/
theorem perturb {k : Set X} (hk : IsCompact k) {b : X → E}
    (hb : ContinuousOn b k) {j : Y →L[ℝ] E} (hj : DenseRange j)
    {P : X → E → Prop}
    (h : ∀ x ∈ k, ∀ᶠ z in Regular X E ⊓ 𝓝 (x, b x), P z.1 z.2) :
    ∃ f : X → Y, Continuous f ∧ ∀ x ∈ k, P x (j (f x)) := by
  have hg := hk.image_of_continuousOn (continuousOn_id.prodMk hb)
  have hp : {z | P z.1 z.2} ∈ Regular X E ⊓ 𝓝ˢ ((fun x => (x, b x)) '' k) :=
    hg.mem_inf_nhdsSet_of_forall (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
  obtain ⟨s, hs, t, ht, hst⟩ := mem_inf_iff_superset.mp hp
  have h0 : (0 : E) ∈ interior {q | ∀ x ∈ k, (x, b x + q) ∈ t} := by
    apply shiftBack hk hb
    intro x hx
    rw [add_zero, mem_interior_iff_mem_nhds]
    exact mem_nhdsSet_iff_forall.mp ht _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hh := half_pos hr
  have hc x : Convex ℝ (j ⁻¹' ball (b x) (r / 2)) :=
    (convex_ball _ _).linear_preimage j.toLinearMap
  have hl x (hx : x ∈ k) : ∃ v, ∀ᶠ y in 𝓝[k] x, j v ∈ ball (b y) (r / 2) := by
    obtain ⟨v, hv⟩ := hj.exists_dist_lt (b x) hh
    have : ∀ᶠ y in 𝓝[k] x, b y ∈ ball (j v) (r / 2) := hb x hx (isOpen_ball.mem_nhds hv)
    exact ⟨v, this.mono fun _ h => by rwa [mem_ball, dist_comm]⟩
  obtain ⟨g, hg, hgg⟩ := select hk (fun x _ => hc x) hl
  have hd := hs k hk (j ∘ g)
    (LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
      (j.lipschitzWith.locallyLipschitz.comp hg).locallyLipschitzOn)
  have hboth := hd.inter_of_isOpen_left hj isOpen_interior
  obtain ⟨_, ⟨hgood, v, rfl⟩, hv⟩ := hboth.inter_nhds_nonempty (ball_mem_nhds (0 : E) hh)
  refine ⟨fun x => g x + v, hg.continuous.add continuous_const, fun x hx => ?_⟩
  rw [map_add]
  refine hst ⟨interior_subset hgood x hx, ?_⟩
  let q := j (g x) - b x + j v
  have hq : q ∈ ball (0 : E) r := by
    rw [mem_ball, dist_zero_right]
    apply (norm_add_le _ _).trans_lt
    rw [← dist_eq_norm]
    rw [mem_ball, dist_zero_right] at hv
    exact (add_lt_add (show dist _ _ < _ from hgg x hx) hv).trans_eq (add_halves _)
  rw [Function.comp_apply, show j (g x) + j v = b x + q by dsimp [q]; abel]
  exact hr' hq x hx

end Perturb

section Hessian
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem onto_of_row {f : E → Y} {e : E}
    (hf : DifferentiableAt ℝ f e)
    (h : ∀ r : Y →L[ℝ] ℝ, r ∈ sphere 0 1 → fderiv ℝ (fun y => r (f y)) e ≠ 0) :
    Function.Surjective (fderiv ℝ f e) := by
  change Function.Surjective (fderiv ℝ f e).toLinearMap
  rw [← LinearMap.range_eq_top, ← Submodule.dualAnnihilator_eq_bot_iff]
  by_contra hn
  obtain ⟨r, hr, hne⟩ := (Submodule.ne_bot_iff _).mp hn
  let u := r.toContinuousLinearMap
  have hu : u ≠ 0 := mt LinearMap.toContinuousLinearMap.map_eq_zero_iff.mp hne
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right]
    simp [v, norm_smul, norm_ne_zero_iff.mpr hu]
  apply h v hv
  rw [show (fun y => v (f y)) = v ∘ f from rfl, (v.hasFDerivAt.comp e hf.hasFDerivAt).fderiv]
  ext x
  change ‖u‖⁻¹ • r _ = 0
  rw [(Submodule.mem_dualAnnihilator _).mp hr _ ⟨x, rfl⟩, smul_zero]

/-- At any successful design with full rank, one can parameterize a
disk using only dense, higher-regularity inputs. -/
theorem disk {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E → Y} {e : E} (hf : DifferentiableAt ℝ f e)
    (hr : Function.Surjective (fderiv ℝ f e))
    {j : E' →L[ℝ] E} (hj : DenseRange j) :
    ∃ v : Y →L[ℝ] E', HasFDerivAt (fun y => f (e + j (v y))) (.id ℝ Y) 0 := by
  let L := fderiv ℝ f e
  let M := (L.comp j).toLinearMap
  have hm : M.range = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := hr y
    exact hj.induction_on x (M.range.closed_of_finiteDimensional.preimage L.continuous)
      (fun p => ⟨p, rfl⟩)
  obtain ⟨w, hw⟩ := M.exists_rightInverse_of_surjective hm
  let v := w.toContinuousLinearMap
  refine ⟨v, ?_⟩
  have h0 : e + (j.comp v) 0 = e := by simp
  have hh : HasFDerivAt f L (e + (j.comp v) 0) := h0.symm ▸ hf.hasFDerivAt
  have hL : L.comp (j.comp v) = .id ℝ Y :=
    ContinuousLinearMap.ext fun y => LinearMap.congr_fun hw y
  rw [← hL]
  exact hh.comp 0 ((j.comp v).hasFDerivAt.const_add e)

theorem disk_exact {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {f : E → Y} {e : E} (hf : ContDiffAt ℝ 1 f e)
    (hr : Function.Surjective (fderiv ℝ f e))
    {j : E' →L[ℝ] E} (hj : DenseRange j) :
    ∃ v : Y → E', v 0 = 0 ∧ ContDiffAt ℝ 1 v 0 ∧
      ∀ᶠ y in 𝓝 0, f (e + j (v y)) = f e + y := by
  obtain ⟨w, hw⟩ := disk (hf.differentiableAt one_ne_zero) hr hj
  let G : Y → Y := fun y => f (e + j (w y)) - f e
  have h0 : G 0 = 0 := by simp [G]
  have hc : ContDiffAt ℝ 1 G 0 :=
    (ContDiffAt.comp (f := fun y => e + j (w y)) 0 (by simpa) (by fun_prop)).sub contDiffAt_const
  have hd : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ Y : Y →L[ℝ] Y) 0 :=
    hw.sub_const (f e)
  let i := hc.localInverse hd one_ne_zero
  have hi : i 0 = 0 := by simpa only [h0] using hc.localInverse_apply_image hd one_ne_zero
  refine ⟨w ∘ i, by simp [hi], w.contDiff.contDiffAt.comp 0 ?_, ?_⟩
  · simpa only [h0] using hc.to_localInverse hd one_ne_zero
  · have hh : ∀ᶠ y in 𝓝 (G 0), G (i y) = y :=
      (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_right_inverse
    rw [h0] at hh
    exact hh.mono fun y hy => sub_eq_iff_eq_add'.mp hy

variable {U A : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

omit [FiniteDimensional ℝ Y] in
private theorem dense_pull {j : E →L[ℝ] U} (hj : DenseRange j)
    {L : U →L[ℝ] Y} (h : FiniteDimensional ℝ (L.comp j).range) :
    FiniteDimensional ℝ L.range := by
  apply Submodule.finiteDimensional_of_le (S₂ := (L.comp j).range)
  rintro _ ⟨u, rfl⟩
  exact hj.induction_on u
    ((L.comp j).range.closed_of_finiteDimensional.preimage L.continuous) (fun e => ⟨e, rfl⟩)

omit [FiniteDimensional ℝ Y] in
private theorem avoidDense {j : E →L[ℝ] U} (hj : DenseRange j)
    {f : X × U → Y} {x : X} {e : E}
    (hf : ContDiffAt ℝ 1 f (x, j e))
    (hr : f (x, j e) = 0 →
      ¬FiniteDimensional ℝ (fderiv ℝ (fun u => f (x, u)) (j e)).range) :
    ∀ᶠ z in Regular X E ⊓ 𝓝 (x, e), f (z.1, j z.2) ≠ 0 := by
  let J := (ContinuousLinearMap.id ℝ X).prodMap j
  have hs := hf.hasStrictFDerivAt one_ne_zero
  have hs' := hs.comp (f := J) (x, e) J.hasStrictFDerivAt
  refine avoidZero hs' (fun h hfin => hr h (dense_pull hj ?_))
  have hd : HasFDerivAt (fun u => (x, u)) (ContinuousLinearMap.inr ℝ X U) (j e) :=
    (hasFDerivAt_const x _).prodMk (hasFDerivAt_id _)
  have hi : fderiv ℝ (fun u => f (x, u)) (j e) = _ :=
    (hs.hasFDerivAt.comp (j e) hd).fderiv
  rw [hi]
  exact hfin

private theorem partial_zero {f : U × A → ℝ} {u : U} {a : A}
    (hf : DifferentiableAt ℝ f (u, a)) (hz : fderiv ℝ f (u, a) = 0) :
    fderiv ℝ (fun b => f (b, a)) u = 0 ∧ fderiv ℝ (fun b => f (u, b)) a = 0 := by
  have hd : HasFDerivAt f (0 : U × A →L[ℝ] ℝ) (u, a) := hz ▸ hf.hasFDerivAt
  have h1 := (hd.comp (f := fun b => (b, a)) u
    ((hasFDerivAt_id u).prodMk (hasFDerivAt_const a _))).fderiv
  have h2 := (hd.comp (f := fun b => (u, b)) a
    ((hasFDerivAt_const u _).prodMk (hasFDerivAt_id a))).fderiv
  exact ⟨h1, h2⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem eventually_cd {j : E →L[ℝ] U} {c : X → A} (hc : ContDiff ℝ 2 c)
    {f : X → U × A → Y} {x : X} {e : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, j e, c x)) :
    ∀ᶠ z in 𝓝 (x, e), ContDiffAt ℝ 2 (f z.1) (j z.2, c z.1) := by
  have h : Continuous (fun z : X × E => (z.1, j z.2, c z.1)) := by fun_prop
  exact ((h.tendsto (x, e)).eventually (hf.eventually (by decide))).mono fun z hz =>
    hz.comp (f := fun b => (z.1, b)) _ (by fun_prop)

private theorem avoidCritical {j : E →L[ℝ] U} (hj : DenseRange j)
    {c : X → A} (hc : ContDiff ℝ 2 c)
    {f : X → U × A → ℝ} {x : X} {e : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, j e, c x))
    (hr : let g := fun u => f x (u, c x)
          fderiv ℝ (fun a => f x (j e, a)) (c x) = 0 →
          fderiv ℝ g (j e) = 0 →
          ¬FiniteDimensional ℝ (fderiv ℝ (fderiv ℝ g) (j e)).range) :
    ∀ᶠ z in Regular X E ⊓ 𝓝 (x, e), fderiv ℝ (f z.1) (j z.2, c z.1) ≠ 0 := by
  by_cases hz : fderiv ℝ (f x) (j e, c x) = 0
  swap
  · have h : ContDiffAt ℝ 1 (fun z => fderiv ℝ (f z.1) (j z.2, c z.1)) (x, e) :=
      ContDiffAt.fderiv (n := 2)
        (hf.comp (f := fun z : (X × E) × U × A => (z.1.1, z.2))
          ((x, e), j e, c x) (by fun_prop))
        (by have := hc.of_le (show 1 ≤ 2 by decide); fun_prop) le_rfl
    exact (h.continuousAt.eventually_ne hz).filter_mono inf_le_right
  have hd := (eventually_cd hc hf).self_of_nhds.differentiableAt (by decide)
  have hp := partial_zero hd hz
  let row := fun z : X × U => fderiv ℝ (fun u => f z.1 (u, c z.1)) z.2
  have h : ContDiffAt ℝ 1 row (x, j e) :=
    ContDiffAt.fderiv (n := 2)
      (hf.comp (f := fun z : (X × U) × U => (z.1.1, z.2, c z.1.1))
        ((x, j e), j e) (by fun_prop))
      contDiffAt_snd le_rfl
  have ha := avoidDense hj h (fun _ => hr hp.2 hp.1)
  filter_upwards [ha, (eventually_cd hc hf).filter_mono inf_le_right] with z hz hz'
  exact fun h => hz (partial_zero (hz'.differentiableAt (by decide)) h).1

/-- Joint rank for finite readings, for regular designs locally, from
an infinite-rank Hessian test at a single point. Vertical inputs include the
space `U` of perturbations and the space `A` of controls. Regular designs only
perturb `U` (via the high-regularity space `E`). Controls can move via
parameters (the `c` projection); the Hessian rank need only be tested in `U`,
and only in case of stationarity in *all* vertical inputs. -/
theorem rank {j : E →L[ℝ] U} (hj : DenseRange j)
    {c : X → A} (hc : ContDiff ℝ 2 c)
    {f : X → U × A → Y} {x : X} {e : E}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, j e, c x))
    (hr : ∀ r : Y →L[ℝ] ℝ,
      let g := fun u => r (f x (u, c x))
      fderiv ℝ (fun a => r (f x (j e, a))) (c x) = 0 →
      (fderiv ℝ g (j e) = 0 ∧ FiniteDimensional ℝ (fderiv ℝ (fderiv ℝ g) (j e)).range) →
      r = 0) :
    ∀ᶠ z in Regular X E ⊓ 𝓝 (x, e), ContDiffAt ℝ 2 (f z.1) (j z.2, c z.1) ∧
      Function.Surjective (fderiv ℝ (f z.1) (j z.2, c z.1)) := by
  let k : Set (Y →L[ℝ] ℝ) := sphere 0 1
  let P x (r : Y →L[ℝ] ℝ) e := fderiv ℝ (fun v => r (f x v)) (j e, c x) ≠ 0
  have h (r) (h : r ∈ k) :
      ∀ᶠ z in Regular (X × (Y →L[ℝ] ℝ)) E ⊓ 𝓝 ((x, r), e), P z.1.1 z.1.2 z.2 := by
    refine avoidCritical (x := (x, r)) (e := e)
      (f := fun (p : X × (Y →L[ℝ] ℝ)) v => p.2 (f p.1 v))
      hj (hc.comp contDiff_fst) ?_ ?_
    · apply ContDiffAt.clm_apply (by fun_prop)
      exact ContDiffAt.comp (f := fun z => (z.1.1, z.2))
        ((x, r), j e, c x) hf (by fun_prop)
    · intro _ hc hd hfin
      have := hr r hc ⟨hd, hfin⟩
      simp [this, k] at h
  obtain ⟨s, hs, hp⟩ := compact (P := P) (isCompact_sphere _ _) h
  filter_upwards [hp, (eventually_cd hc hf).filter_mono inf_le_right] with z h hd
  exact ⟨hd, onto_of_row (hd.differentiableAt (by decide))
    fun r hr => h r (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hs r hr))⟩

end Hessian
end Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Probe
