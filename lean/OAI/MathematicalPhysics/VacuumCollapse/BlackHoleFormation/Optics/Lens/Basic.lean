module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens.Lens
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Basic lens results

We analyze Single, Clear and Gap states and how they behave under convergence
of sound lenses. We also prove a countability criterion: if every winning
fiber is countable then we have the dichotomy Single vs Gap.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Set Topology Function
open scoped ContDiff

open SmoothBranching

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

section

/-!
## A Borsuk-Ulam argument to prove surjectivity on S²

If a continuous injection S² → S² omits a point, projecting from
that point would give a continuous injection S² → ℂ. But then the
odd difference (map minus map-at-antipode) would be nowhere zero.
Take a logarithm on a chart containing the equator. Its imaginary
part must be equal at two antipodal points of the equator, violating
oddness of the difference.
-/

private def antipode {n : ℕ} (x : sph n) : sph n :=
  ⟨-x.1, by simpa using x.2⟩

private lemma ivt (f : sph 1 → ℝ) (hc : Continuous f) :
    ∃ x, f x = f (antipode x) := by
  have inv (x : sph 1) : antipode (antipode x) = x := Subtype.ext (neg_neg _)
  obtain ⟨a, ha⟩ : ∃ a, f a ≤ f (antipode a) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (sph 1))
    rcases le_total (f x) (f (antipode x)) with h | h
    · exact ⟨_, h⟩
    · exact ⟨antipode x, by rwa [inv]⟩
  have ha' : f (antipode (antipode a)) ≤ f (antipode a) := (inv a).symm ▸ ha
  have hg : Continuous (fun x => f (antipode x)) :=
    hc.comp ((continuous_subtype_val.neg).subtype_mk _)
  obtain ⟨x, -, hx⟩ := isPreconnected_univ.intermediate_value₂
    (mem_univ a) (mem_univ (antipode a)) hc.continuousOn hg.continuousOn ha ha'
  exact ⟨x, hx⟩

private lemma equator (x : sph 1) :
    (sph.stereo true).symm (-x.1) = antipode ((sph.stereo true).symm x.1) := by
  have h (y : V 2) (hy : y ⬝ᵥ y = 1) : sph.factor y = 1 := by norm_num [sph.factor, hy]
  apply Subtype.ext
  simp only [antipode, sph.val_stereo_symm, sph.param, h _ x.2, h (-x.1) (antipode x).2]
  funext i
  refine Fin.lastCases ?_ (fun _ => ?_) i
  · rw [Pi.neg_apply, Fin.snoc_last, Fin.snoc_last]; simp
  · simp

private lemma not_injective {f : sph 2 → ℂ} (hc : Continuous f) (hi : Injective f) :
    False := by
  let g (x : sph 2) := f x - f (antipode x)
  have hg (x) : g x ≠ 0 := by
    refine sub_ne_zero.mpr fun h => ?_
    have e : x.val = 0 := neg_eq_self.mp (congrArg Subtype.val (hi h).symm)
    have := x.2
    rw [e, zero_dotProduct] at this
    exact zero_ne_one this
  let n (x : V 2) := (sph.stereo true).symm x
  have ca : Continuous (antipode (n := 2)) := continuous_subtype_val.neg.subtype_mk _
  have cg : Continuous (g ∘ n) := (hc.sub (hc.comp ca)).comp (sph.continuous_stereo_symm _)
  have sc : IsSimplyConnected (univ : Set (V 2)) := by
    have := (convex_univ (𝕜 := ℝ)).contractibleSpace
      (univ_nonempty (α := V 2))
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨L, cL, hL⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_univ cg.continuousOn
    (by rintro ⟨x, -, he⟩; exact hg _ he)
  obtain ⟨x, hx⟩ := ivt _ (Complex.continuous_im.comp
    ((continuousOn_univ.mp cL).comp continuous_subtype_val))
  have eg : g (n (-x.1)) = -g (n x.1) := by
    have inv (y : sph 2) : antipode (antipode y) = y := Subtype.ext (neg_neg _)
    unfold g n
    rw [equator, inv, neg_sub]
  let z := L (-x.val) - L x.val
  have zi : z.im = 0 := sub_eq_zero.mpr hx.symm
  have zp : 0 < (Complex.exp z).re := by simpa [Complex.exp_re, zi] using Real.exp_pos z.re
  have expL (y) : Complex.exp (L y) = g (n y) := hL (mem_univ y)
  have zn : Complex.exp z = -1 := by
    rw [Complex.exp_sub, expL, expL, eg, neg_div, div_self (hg _)]
  norm_num [zn] at zp

private lemma surjective_of_injective {f : sph 2 → sph 2}
    (hc : Continuous f) (hi : Injective f) : Surjective f := by
  intro y
  by_contra! hm
  let i (x : sph 2) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 x.1, by
      simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs,
        sq_abs]
      simp only [sq]
      change √(x.val ⬝ᵥ x.val) = 1
      rw [x.2, Real.sqrt_one]⟩
  have ci : Continuous i := ((PiLp.continuous_toLp ..).comp continuous_subtype_val).subtype_mk _
  have ii : Injective i := fun _ _ h =>
    Subtype.ext (congrArg WithLp.ofLp (congrArg Subtype.val h))
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let s := stereographic' 2 (i y)
  have hs (x) : i (f x) ∈ s.source := by
    unfold s; rw [stereographic'_source]
    exact fun e => hm x (ii e)
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine not_injective (e.continuous.comp (s.continuousOn.comp_continuous (ci.comp hc) hs)) ?_
  intro a b h
  exact hi (ii (s.injOn (hs a) (hs b) (e.injective h)))

end

section

/-!
## Compactness of winners; Single and Clear lenses
-/

abbrev Sky := (sph 2).carrier
abbrev Plane := V 2
abbrev chart (b : Bool) : OpenPartialHomeomorph Sky Plane := sph.stereo b

lemma choose_chart (z : Sky) : ∃ s, z ∈ (chart s).source := ⟨_, (sph 2).mem z⟩

variable {ι : Type*} {l : Filter ι} {u : Ultrafilter ι} {F : ι → Lens} {L : Lens}
variable {s t : Bool} {x : Plane} {y z : Sky} {Y Z : ι → Sky}

lemma chart_mem (s x) : (chart s).symm x ∈ (chart s).source := (chart s).map_target (mem_univ _)
lemma chart_right (s x) : chart s ((chart s).symm x) = x := (chart s).right_inv (mem_univ _)

lemma sphere_limit (u : Ultrafilter ι) (Z : ι → Sky) :
    ∃ z, Tendsto Z u (𝓝 z) := by
  obtain ⟨z, -, h⟩ := compact_lim (u := u) (x := Z) isCompact_univ (by simp)
  exact ⟨_, h⟩

lemma Near.limit [l.NeBot] (h : Near l F L) (hy : Tendsto Y l (𝓝 y)) (hz : Tendsto Z l (𝓝 z))
    (hw : ∀ᶠ i in l, (F i).wins (Y i) (Z i)) : L.wins y z := by
  by_contra hn
  obtain ⟨i, hi, hni⟩ := (hw.and ((tendsto_id.prodMk (hy.prodMk_nhds hz)).eventually
    (h.closed _ _ hn))).exists
  exact hni hi

lemma Near.mono {k : Filter ι} (h : Near l F L) (hk : k ≤ l) : Near k F L :=
  h.reindex (tendsto_id.mono_left hk)

lemma Sound.constant (h : L.Sound) (l : Filter ι) : Near l (fun _ => L) L :=
  h.near.reindex tendsto_const_pure

lemma Single.eq (hs : L.Single) {z' : Sky} (h : L.wins y z) (h' : L.wins y z') :
    z = z' := hs y h h'

lemma Near.tendsto_winner (h : Near l F L) (hs : L.Single) (w : L.wins y z)
    (hy : Tendsto Y l (𝓝 y)) (hw : ∀ᶠ i in l, (F i).wins (Y i) (Z i)) :
    Tendsto Z l (𝓝 z) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨z', hz'⟩ := sphere_limit u Z
  rwa [hs.eq w ((h.mono hu).limit (hy.mono_left hu) hz' (hw.filter_mono hu))]

/-- For Single, compactness of the graph gives a continuous winner
selection. Since hit is a left inverse, selection is an injection
between spheres, thus onto. Every source wins at its hit. -/
lemma Sound.all_winners (h : L.Sound) (hs : L.Single) (z : Sky) :
    L.wins (L.hit z) z := by
  choose f hf using h.exists_win
  have inv : LeftInverse L.hit f := fun y => h.hit _ _ (hf y)
  have c : Continuous f := continuous_iff_continuousAt.mpr fun y =>
    (h.constant (𝓝 y)).tendsto_winner hs (hf y) tendsto_id (Eventually.of_forall hf)
  obtain ⟨y, rfl⟩ := surjective_of_injective c inv.injective z
  rw [inv y]
  exact hf y

lemma Sound.hit_injective (h : L.Sound) (hs : L.Single) : Injective L.hit := by
  intro z z' e
  exact hs.eq (h.all_winners hs z) (e.symm ▸ h.all_winners hs z')

/-- A source is a regular sole winner for its hit. -/
structure Sole (L : Lens) (z : Sky) : Prop where
  unique : ∀ z', L.wins (L.hit z) z' → z = z'
  regular : L.Regular (L.hit z) z

lemma Sole.win (h : L.Sole z) (s : L.Sound) : L.wins (L.hit z) z := by
  obtain ⟨z', hz'⟩ := s.exists_win (L.hit z)
  rwa [← h.unique z' hz'] at hz'

lemma Sound.clear (s : L.Sound) (h : ∀ z, L.Sole z) : L.Clear := by
  constructor
  · intro y z w z' w'
    exact (h z).unique z' (by rw [s.hit y z w]; exact w')
  · intro y z w
    rw [← s.hit y z w]
    exact (h z).regular

lemma winner_chart (ws : L.wins y z) (hz : z ∈ (chart s).source) (hy : y ∈ (chart t).source) :
    L.Winner s t (chart s z) := by
  refine ⟨y, hy, ?_⟩
  change L.wins y ((chart s).symm (chart s z))
  rwa [(chart s).left_inv hz]

lemma X_chart (L : Lens) (hz : z ∈ (chart s).source) (t) :
    L.X s t (chart s z) = chart t (L.hit z) :=
  congrArg (fun v => chart t (L.hit v)) ((chart s).left_inv hz)

/-- Joint-neighborhood conditions ensuring regular sole winners near z for a net. -/
def Clean (l : Filter ι) (F : ι → Lens) (L : Lens) (z : Sky) : Prop :=
  ∃ s t, z ∈ (chart s).source ∧ L.hit z ∈ (chart t).source ∧
    let x := chart s z
    (∀ᶠ p in l ×ˢ 𝓝 x, Injective (fderiv ℝ ((F p.1).X s t) p.2)) ∧
    (∀ᶠ p in l ×ˢ 𝓝 (x, x), (F p.1).X s t p.2.1 = (F p.1).X s t p.2.2 → p.2.1 = p.2.2)

/-- Near Single, sources have to win if X is injective nearby:
look at winners for their hit, which have to be nearby. This will
apply in particular near sources that are also regular in the limit. -/
lemma Clean.sole (h : Clean l F L z)
    (n : Near l F L) (f : ∀ᶠ i in l, (F i).Sound) (d : L.Sound) (s : L.Single) :
    ∀ᶠ v in l ×ˢ 𝓝 z, (F v.1).Sole v.2 := by
  obtain ⟨a, b, ha, hb, hr, hi⟩ := h
  have win := d.all_winners s z
  refine ev_ultra fun u hu => ?_
  have tf := tendsto_fst.mono_left hu
  have tz := tendsto_snd.mono_left hu
  have ez := tz.eventually ((chart a).open_source.eventually_mem ha)
  have tx := ((chart a).continuousAt ha).tendsto.comp tz
  have ty := (n.hit _ _ win).mono_left hu
  have ey := ty.eventually ((chart b).open_source.eventually_mem hb)
  have unique : ∀ᶠ v in u.toFilter, ∀ w, (F v.1).wins ((F v.1).hit v.2) w → v.2 = w := by
    refine ev_all fun W => Ultrafilter.eventually_imp.mpr fun hw => ?_
    have tw := (n.reindex tf).tendsto_winner s win ty hw
    have ew := tw.eventually ((chart a).open_source.eventually_mem ha)
    have tx' := ((chart a).continuousAt ha).tendsto.comp tw
    have inj := (tf.prodMk (tx.prodMk_nhds tx')).eventually hi
    filter_upwards [ez, ew, tf.eventually f, inj, hw] with v zv wv fv iv hv
    apply (chart a).injOn zv wv
    apply iv
    change (F v.1).X a b (chart a v.2) = (F v.1).X a b (chart a (W v))
    rw [X_chart _ zv, X_chart _ wv, fv.hit _ _ hv]
  filter_upwards [unique, ez, ey, (tf.prodMk tx).eventually hr] with v uv zv yv rv
  exact ⟨uv, a, b, zv, yv, rv⟩

section invertibility

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] {D : A →L[ℝ] B}

lemma inv_of_inj (h : Injective D) (hd : Module.finrank ℝ A = Module.finrank ℝ B := by rfl) :
    D.IsInvertible := by
  have h' : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hd).mp h
  exact ⟨ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr h)
    (LinearMap.range_eq_top.mpr h'), rfl⟩

lemma inv_of_surj (h : Surjective D) (hd : Module.finrank ℝ A = Module.finrank ℝ B := by rfl) :
    D.IsInvertible :=
  inv_of_inj ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hd).mpr h) hd

end invertibility

lemma Near.clean (n : Near l F L) (win : L.wins (L.hit z) z)
    (reg : L.Regular (L.hit z) z) : Clean l F L z := by
  obtain ⟨s, t, hs, ht, h⟩ := reg
  have inv := inv_of_inj h
  have a := n.X _ _ _ (winner_chart win hs ht)
  have le : (1 : ℕ∞ω) ≤ 3 := by decide
  refine ⟨s, t, hs, ht, (a.eventually_invertible le inv).mono (fun _ hj => hj.injective), ?_⟩
  obtain ⟨U, hU, hj⟩ := a.eventually_injOn le inv
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hj (prod_mem_prod hU hU)] with p hp
  exact hp.1 hp.2.1 hp.2.2

lemma Near.clear_of_clean (n : Near l F L)
    (f : ∀ᶠ i in l, (F i).Sound) (d : L.Sound) (s : L.Single)
    (h : ∀ z, Clean l F L z) : ∀ᶠ i in l, (F i).Clear := by
  have : ∀ᶠ i in l, ∀ z, (F i).Sole z := by
    refine ev_all_ultra fun u hu Z => ?_
    obtain ⟨z, hz⟩ := sphere_limit u Z
    exact ((tendsto_id.mono_left hu).prodMk hz).eventually ((h z).sole n f d s)
  exact (f.and this).mono fun _ hi => hi.1.clear hi.2

lemma Near.clear (n : Near l F L) (f : ∀ᶠ i in l, (F i).Sound)
    (d : L.Sound) (h : L.Clear) : ∀ᶠ i in l, (F i).Clear := by
  refine n.clear_of_clean f d h.1 fun z => ?_
  have w := d.all_winners h.1 z
  exact n.clean w (h.2 _ _ w)

lemma Near.regular (n : Near l F L) (f : ∀ᶠ i in l, (F i).Sound)
    (d : L.Sound) (s : L.Single) (z : Sky) (reg : L.Regular (L.hit z) z) :
    ∀ᶠ w in l ×ˢ 𝓝 z,
      let K := F w.1
      let v := w.2
      K.wins (K.hit v) v ∧ K.Regular (K.hit v) v := by
  filter_upwards [tendsto_fst.eventually f,
    (n.clean (d.all_winners s z) reg).sole n f d s] with w hf hw
  exact ⟨hw.win hf, hw.regular⟩

lemma Near.singular (n : Near l F L) (f : ∀ᶠ i in l, (F i).Sound)
    (d : L.Sound) (s : L.Single) (z : Sky) (reg : ∀ v, v ≠ z → L.Regular (L.hit v) v)
    (Z : ι → Sky) (hz : ∀ᶠ i in l, ¬ (F i).Regular ((F i).hit (Z i)) (Z i)) :
    Tendsto Z l (𝓝 z) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨v, hv⟩ := sphere_limit u Z
  by_cases e : v = z
  · rwa [← e]
  obtain ⟨i, hi, hni⟩ := (((tendsto_id.mono_left hu).prodMk hv).eventually
    (n.regular f d s v (reg v e)) |>.and (hz.filter_mono hu)).exists
  exact False.elim (hni hi.2)

end

/-!
## Openness of a strict gap

Look at the compact cloud of projected slopes at each target in a chart.
If there's a gap, moving slightly along the projection direction and its
negative, we get clouds on opposite sides; the gap reappears for nearby lenses,
possibly at a moving target, by connectedness.
-/

variable {ι : Type*} {l : Filter ι} {F : ι → Lens} {L : Lens}
variable {t : Bool} {x v : Plane}

lemma Gap.not_single (h : L.Gap) (s : L.Single) : False := by
  obtain ⟨_, _, _, _, _, _, lt, ⟨_, w, h₁⟩, ⟨_, w', h₂⟩, _⟩ := h
  rw [s.eq w w'] at h₁
  exact lt.not_ge (h₂.trans h₁)

def cloud (L : Lens) (t : Bool) (v x : Plane) : Set ℝ :=
  (fun z => L.slope t z ⬝ᵥ v) '' Set.ofPred (L.wins ((chart t).symm x))

lemma Sound.nonempty_cloud (d : L.Sound) (t v x) : (L.cloud t v x).Nonempty :=
  (show (Set.ofPred _).Nonempty from d.exists_win _).image _

lemma Near.cloud_subset (n : Near l F L) {X : ι → Plane} (hx : Tendsto X l (𝓝 x))
    {U : Set ℝ} (hU : IsOpen U) (h : L.cloud t v x ⊆ U) :
    ∀ᶠ i in l, (F i).cloud t v (X i) ⊆ U := by
  simp only [cloud, image_subset_iff]
  refine ev_all_ultra fun u hu Z => Ultrafilter.eventually_imp.mpr fun hw => ?_
  obtain ⟨z, hz⟩ := sphere_limit u Z
  have hy := ((sph.continuous_stereo_symm t).tendsto x).comp (hx.mono_left hu)
  have w := (n.mono hu).limit hy hz hw
  have ts := (n.slope _ _ _ (chart_mem t x) w).comp ((tendsto_id.mono_left hu).prodMk hz)
  have c : Continuous (fun p => p ⬝ᵥ v) := continuous_id.dotProduct continuous_const
  exact ((c.tendsto _).comp ts).eventually (hU.eventually_mem (h ⟨z, w, rfl⟩))

lemma Sound.closed_cloud (d : L.Sound) (t v x) : IsClosed (L.cloud t v x) := by
  let y := (chart t).symm x
  have hc : IsClosed (Set.ofPred (L.wins y)) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    have n := (d.constant (𝓝 z)).closed y z hz
    exact (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually n
  have c : Continuous (fun p => p ⬝ᵥ v) := continuous_id.dotProduct continuous_const
  refine (hc.isCompact.image_of_continuousOn ?_).isClosed
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have n := (d.constant (𝓝 z)).slope _ _ _ (chart_mem t x) hz
  exact (c.tendsto _).comp (n.comp (tendsto_id.prodMk tendsto_id))

lemma Sound.gap (d : L.Sound) {a b c : ℝ}
    (ha : a ∈ L.cloud t v x) (hb : b ∈ L.cloud t v x)
    (hc : c ∉ L.cloud t v x) (hac : a < c) (hcb : c < b) : L.Gap := by
  obtain ⟨l, r, hc', hn⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((d.closed_cloud t v x).isOpen_compl.mem_nhds hc)
  have hal : a ≤ l := le_of_not_gt fun e => hn ⟨e, hac.trans hc'.2⟩ ha
  have hrb : r ≤ b := le_of_not_gt fun e => hn ⟨hc'.1.trans hcb, e⟩ hb
  obtain ⟨za, wa, rfl⟩ := ha
  obtain ⟨zb, wb, rfl⟩ := hb
  exact ⟨t, _, chart_mem t x, v, l, r, hc'.1.trans hc'.2,
    ⟨za, wa, hal⟩, ⟨zb, wb, hrb⟩, fun z w e => hn e ⟨z, w, rfl⟩⟩

lemma Sound.single_or_gap (d : L.Sound) (ct : ∀ y, (Set.ofPred (L.wins y)).Countable) :
    L.Single ∨ L.Gap := by
  refine or_iff_not_imp_right.mpr fun ng y => ?_
  obtain ⟨t, hy⟩ := choose_chart y
  intro z wz z' wz'
  apply d.distinct t y hy wz wz'
  funext i
  let x := chart t y
  let v : Plane := Pi.single i 1
  have cc : (L.cloud t v x).Countable := (ct _).image _
  have ge {a b} (ha : a ∈ L.cloud t v x) (hb : b ∈ L.cloud t v x) : a ≤ b := by
    by_contra! e
    obtain ⟨c, hc, out⟩ := (cc.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr e)
    exact ng (d.gap hb ha out hc.1 hc.2)
  have mem {z} (w : L.wins y z) : L.slope t z i ∈ L.cloud t v x :=
    ⟨z, by change L.wins _ _; rwa [(chart t).left_inv hy],
      (dotProduct_single ..).trans (mul_one _)⟩
  exact le_antisymm (ge (mem wz) (mem wz')) (ge (mem wz') (mem wz))

lemma Sound.slope_bound (d : L.Sound) (t : Bool) (x : Plane) :
    ∃ C : ℝ, ∀ᶠ ab in 𝓝 (x, x), ∀ z z',
      L.wins ((chart t).symm ab.1) z → L.wins ((chart t).symm ab.2) z' →
      (L.slope t z' - L.slope t z) ⬝ᵥ (ab.2 - ab.1) ≤ C * ‖ab.2 - ab.1‖ ^ 2 := by
  obtain ⟨C, hC⟩ := d.support t x
  refine ⟨C + C, ?_⟩
  filter_upwards [hC, (continuous_swap.tendsto (x, x)).eventually hC] with ⟨a, b⟩ h h'
  intro z z' w w'
  specialize h z z' w w'
  specialize h' z' z w' w
  dsimp only [Prod.fst_swap, Prod.snd_swap] at *
  rw [← neg_sub b a, dotProduct_neg, norm_neg] at h'
  rw [add_mul, sub_dotProduct]
  linarith only [h, h']

lemma shift_right (x v : Plane) :
    Tendsto (fun h : ℝ => x + h • v) (𝓝[>] 0) (𝓝 x) := by
  have c : Continuous (fun h : ℝ => x + h • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))

lemma Sound.forward (d : L.Sound) (t) (x v : Plane) (z : Sky) (r : ℝ)
    (w : L.wins ((chart t).symm x) z) (hz : L.slope t z ⬝ᵥ v < r) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ z', L.wins ((chart t).symm (x + h • v)) z' →
      L.slope t z' ⬝ᵥ v < r := by
  obtain ⟨C, hC⟩ := d.slope_bound t x
  have c : Continuous (fun h => C * h * ‖v‖ ^ 2) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hb : ∀ᶠ h : ℝ in 𝓝[>] 0, C * h * ‖v‖ ^ 2 < r - L.slope t z ⬝ᵥ v :=
    ((c.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using hz))
  filter_upwards [hb, (tendsto_const_nhds.prodMk_nhds (shift_right x v)).eventually hC,
    self_mem_nhdsWithin] with h hh hC (hp : 0 < h)
  intro z' w'
  specialize hC z z' w w'
  rw [add_sub_cancel_left, dotProduct_smul, smul_eq_mul, sub_dotProduct,
    norm_smul, Real.norm_of_nonneg hp.le] at hC
  refine (sub_lt_sub_iff_right _).mp (lt_of_le_of_lt ((mul_le_mul_iff_right₀ hp).mp ?_) hh)
  exact hC.trans_eq (by ring)

lemma between_open {A : Type*} [TopologicalSpace A] {S : Set A} (hs : IsPreconnected S)
    (P Q : A → Prop)
    (pd : ∀ x ∈ S, P x → ∀ᶠ y in 𝓝[S] x, P y)
    (qd : ∀ x ∈ S, Q x → ∀ᶠ y in 𝓝[S] x, Q y)
    (hp : ∃ x ∈ S, P x) (hq : ∃ x ∈ S, Q x)
    (disj : ∀ x ∈ S, P x → Q x → False) :
    ∃ x ∈ S, ¬ P x ∧ ¬ Q x := by
  let U (P : A → Prop) := {x | ∀ᶠ y in 𝓝[S] x, P y}
  have op (P) : IsOpen (U P) := isOpen_iff_mem_nhds.mpr fun _ h =>
    (eventually_nhdsWithin_iff.mp h).eventually_nhds.mono fun _ e =>
      eventually_nhdsWithin_iff.mpr e
  obtain ⟨p, ps, hp⟩ := hp
  obtain ⟨q, qs, hq⟩ := hq
  by_contra! n
  have cov : S ⊆ U P ∪ U Q := by
    intro x hx
    by_cases e : P x
    · exact .inl (pd x hx e)
    · exact .inr (qd x hx (n x hx e))
  obtain ⟨x, hx, a, b⟩ := hs _ _ (op P) (op Q) cov ⟨p, ps, pd p ps hp⟩ ⟨q, qs, qd q qs hq⟩
  exact disj x hx ((eventually_nhdsWithin_iff.mp a).self_of_nhds hx)
    ((eventually_nhdsWithin_iff.mp b).self_of_nhds hx)

lemma Sound.gap_between (d : L.Sound) {S : Set Plane} (hs : IsPreconnected S)
    {c : ℝ} (sep : ∀ x ∈ S, c ∉ L.cloud t v x)
    (lo : ∃ x ∈ S, L.cloud t v x ⊆ Iio c) (hi : ∃ x ∈ S, L.cloud t v x ⊆ Ioi c) :
    L.Gap := by
  let P (U) x := L.cloud t v x ⊆ U
  have op {U} (hU : IsOpen U) : ∀ x ∈ S, P U x → ∀ᶠ y in 𝓝[S] x, P U y :=
    fun _ _ h => (d.constant _).cloud_subset (tendsto_id.mono_left nhdsWithin_le_nhds) hU h
  have disj : ∀ x ∈ S, P (Iio c) x → P (Ioi c) x → False := by
    intro x _ l r
    obtain ⟨a, ha⟩ := d.nonempty_cloud t v x
    exact lt_asymm (show a < c from l ha) (r ha)
  obtain ⟨x, hx, h₁, h₂⟩ := between_open hs _ _ (op isOpen_Iio) (op isOpen_Ioi) lo hi disj
  obtain ⟨a, ha, na⟩ := not_subset.mp h₂
  obtain ⟨b, hb, nb⟩ := not_subset.mp h₁
  exact d.gap ha hb (sep x hx)
    ((le_of_not_gt na).lt_of_ne (ne_of_mem_of_not_mem ha (sep x hx)))
    ((le_of_not_gt nb).lt_of_ne (ne_of_mem_of_not_mem hb (sep x hx)).symm)

lemma Near.gap (n : Near l F L) (f : ∀ᶠ i in l, (F i).Sound) (d : L.Sound) (h : L.Gap) :
    ∀ᶠ i in l, (F i).Gap := by
  obtain ⟨t, y, hy, v, a, b, lt, ⟨z, wz, hz⟩, ⟨r, wr, hr⟩, hw⟩ := h
  obtain ⟨c, hac, hcb⟩ := exists_between lt
  let x := chart t y
  have ey : (chart t).symm x = y := (chart t).left_inv hy
  rw [← ey] at wz wr hw
  have sep : L.cloud t v x ⊆ {c}ᶜ := by
    rintro _ ⟨u, wu, rfl⟩ (e : _ = c)
    change L.slope t u ⬝ᵥ v = c at e
    exact hw u wu (e.symm ▸ show c ∈ Ioo a b from ⟨hac, hcb⟩)
  obtain ⟨A, hA, B, hB, avoid⟩ := mem_prod_iff.mp
    ((n.reindex tendsto_fst).cloud_subset tendsto_snd isClosed_singleton.isOpen_compl sep)
  obtain ⟨ε, pos, sub⟩ := Metric.mem_nhds_iff.mp hB
  have nh := Metric.ball_mem_nhds x pos
  obtain ⟨j, jm, hj⟩ := (((shift_right x v).eventually nh).and
    (d.forward t x v _ c wz (hz.trans_lt hac))).exists
  obtain ⟨k, km, hk⟩ := (((shift_right x (-v)).eventually nh).and
    (d.forward t x (-v) _ (-c) wr
      (by rw [dotProduct_neg]; exact neg_lt_neg (hcb.trans_le hr)))).exists
  simp only [dotProduct_neg, neg_lt_neg_iff] at hk
  have lo : L.cloud t v (x + j • v) ⊆ Iio c := image_subset_iff.mpr fun u hu => hj u hu
  have hi : L.cloud t v (x + k • -v) ⊆ Ioi c := image_subset_iff.mpr fun u hu => hk u hu
  filter_upwards [f, hA, n.cloud_subset tendsto_const_nhds isOpen_Iio lo,
    n.cloud_subset tendsto_const_nhds isOpen_Ioi hi] with i fi ia li ui
  refine fi.gap_between (convex_ball x ε).isPreconnected ?_ ⟨_, jm, li⟩ ⟨_, km, ui⟩
  intro q hq e
  exact @avoid (i, q) ⟨ia, sub hq⟩ _ e rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Optics.Lens
