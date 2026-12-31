module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineContrast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallSweepGlossPane
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WallBoundaryInitial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Camera.HeadlineFlash

/-!
# Changing the grade

By a small tilt of the slice (time shear proportional to the defining function),
we can increase `IData.grade`. Exact solution deformation, no change to charges.
See `Headline.Contrast`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tilt

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

variable {a : Rep}

/-! ## Grade, and avoiding a given level

Calculate the grade via a supremum of scores in the compactified gauge;
the supremum is a maximum. Avoiding a specified grade is open. -/

@[expose] public section

abbrev Z := sph 2 × sph 2
def x (z : Z) := z.1.1
def v (z : Z) := z.2.1

def den (g : Mat 4 4) (z : Z) := bil g (tx 0 (v z)) (tx 0 (v z))

def ratio (g : Mat 4 4) (z : Z) := (x z ⬝ᵥ v z)^2 / den g z

def point (z : Z) := tx 0 (x z)

def score (a : Rep) (z : Z) := ratio (a (point z)) z

lemma xd (z : Z) : x z ∈ disk := le_of_eq z.1.property

lemma ps (z : Z) : point z ∈ sheet := mem_image_of_mem _ (xd z)

lemma positive (ha : a.Germ) (z : Z) : 0 < den (a (point z)) z := by
  have h := ha.spacelike _ (xd z)
  rw [first_tx] at h
  rw [den, ← bil_sliceMetric]
  apply h.bil_pos
  exact rad_pos_iff.mp (by rw [rad, show v z ⬝ᵥ v z = 1 from z.2.property]; simp)

lemma cd (ha : a.Germ) {p} (hp : p ∈ sheet) : ContDiffAt ℝ ∞ a p := by
  obtain ⟨_, hs, h⟩ := ha.solution
  obtain ⟨_, ht, g⟩ := h.regularNear
  exact g.contDiffOn.contDiffAt (g.isOpen.mem_nhds (ht (hs hp)))

lemma grade (ha : a.Germ) : a.data.grade = ⨆ z, score a z := by
  unfold IData.grade score ratio
  refine iSup_congr fun z => congrArg ((x z ⬝ᵥ v z)^2 / ·) ?_
  have : (𝓝[interior disk] z.1.1).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_interior_disk]; exact xd z)
  refine Tendsto.limUnder_eq ?_
  have hc : ContinuousAt (fun y => den (a (tx 0 y)) z) (x z) :=
    ((cd ha (ps z)).continuousAt.comp (f := tx 0)
      (continuous_const.tx continuous_id').continuousAt).bil continuousAt_const continuousAt_const
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hz := defZ_pos.mpr (show sp (tx 0 y) ∈ interior disk by rwa [sp_tx])
  simp only [Rep.data, Wall.data, indicator_of_mem hy, first_tx, bil_sliceMetric,
    Lor.mat, Wall.g, Cone.scale_g]
  rw [ite_eq_left (show 0 < a.wall.Ω _ from hz), smul_bil]
  exact (mul_inv_cancel_left₀ (pow_ne_zero _ hz.ne') _).symm

lemma uniform {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {K : Set B} (hk : IsCompact K) {x : A} {P : A → B → Prop}
    (h : ∀ z ∈ K, ∀ᶠ p in 𝓝 (x, z), P p.1 p.2) : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, P y z := by
  have sub : {x} ×ˢ K ⊆ interior {p | P p.1 p.2} := by
    rintro ⟨_, z⟩ ⟨(rfl : _ = x), hz⟩
    exact mem_interior_iff_mem_nhds.mpr (h z hz)
  obtain ⟨_, _, ho, _, hx, hb, hs⟩ :=
    generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [ho.mem_nhds (hx rfl)] with y hy z hz
  exact hs.trans interior_subset (show (y, z) ∈ _ from ⟨hy, hb hz⟩)

lemma continuous_ratio {A : Type} [TopologicalSpace A] {p : A} {f : A → Z} {g : A → Mat 4 4}
    (hf : ContinuousAt f p) (hg : ContinuousAt g p) (h : 0 < den (g p) (f p)) :
    ContinuousAt (fun q => ratio (g q) (f q)) p := by
  have hx := continuous_subtype_val.continuousAt.comp hf.fst
  have hv := continuous_subtype_val.continuousAt.comp hf.snd
  have ht := (continuousAt_const (y := (0 : ℝ))).tx hv
  exact ((hx.dotProduct hv).pow _).div (hg.bil ht ht) h.ne'

lemma ca (ha : a.Germ) (z : Z) : ContinuousAt (a ∘ point) z :=
  (cd ha (ps z)).continuousAt.comp (continuous_const.tx continuous_fst.subtype_val).continuousAt

lemma cs (ha : a.Germ) : Continuous (score a) :=
  continuous_iff_continuousAt.mpr fun z =>
    continuous_ratio continuousAt_id (ca ha z) (positive ha z)

lemma lower (ha : a.Germ) (z) : score a z ≤ a.data.grade := by
  rw [grade ha]
  exact le_ciSup (isCompact_range (cs ha)).bddAbove z

lemma best (ha : a.Germ) : ∃ z, score a z = a.data.grade := by
  obtain ⟨z, _, h⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (cs ha).continuousOn
  exact ⟨z, (lower ha z).antisymm (by rw [grade ha]; exact ciSup_le (fun _ => h trivial))⟩

lemma positive_grade (ha : a.Germ) : 0 < a.data.grade := by
  let x : sph 2 := Classical.ofNonempty
  refine lt_of_lt_of_le (div_pos ?_ (positive ha (x, x))) (lower ha (x, x))
  change 0 < (x.1 ⬝ᵥ x.1) ^ 2
  rw [x.property]; simp

end

lemma bound (ha : a.Germ) {b : Rep} (hb : b.Germ) (j : ℕ) {p} (hp : p ∈ sheet) :
    ‖b p - a p‖ ≤ Rep.size (b - a) j := by
  have c : ContinuousOn (jnorm j (b - a)) sheet := fun _ h =>
    (((cd hb h).sub (cd ha h)).of_le
      (WithTop.coe_le_coe.mpr le_top)).continuousAt_jnorm.continuousWithinAt
  refine (norm_le_jnorm j (b - a) p).trans
    (le_ciSup₂ (f := fun p (_ : p ∈ sheet) => jnorm j (b - a) p) ?_ p hp)
  refine (isCompact_sheet.bddAbove_image c).mono (iUnion_subset fun x => ?_)
  rintro _ ⟨h, rfl⟩
  exact mem_image_of_mem _ h

lemma avoid {U} (h : IData.Open U) (c : ℝ) : IData.Open {d ∈ U | d.grade ≠ c} := by
  refine ⟨fun _ hd => h.admissible _ hd.1, ?_⟩
  rintro a ha ⟨hU, hne⟩
  obtain ⟨j, ε, he, hm⟩ := h.jet _ ha hU
  let r := |a.data.grade - c|
  have close : ∀ᶠ g in 𝓝 (0 : Mat 4 4), ∀ z ∈ univ,
      |ratio (g + a (point z)) z - score a z| < r := by
    apply uniform isCompact_univ
    intro z _
    have cr : ContinuousAt (fun p : Mat 4 4 × Z => ratio (p.1 + a (point p.2)) p.2) (0, z) := by
      refine continuous_ratio continuousAt_snd (continuousAt_fst.add ?_) ?_
      · exact (ca ha z).comp (f := Prod.snd) (g := a ∘ point) (x := ((0 : Mat 4 4), z))
          continuousAt_snd
      · simpa using positive ha z
    refine (cr.sub ((cs ha).comp continuous_snd).continuousAt).abs.eventually_lt
      continuousAt_const ?_
    change |ratio (0 + _) z - score a z| < r
    rw [zero_add, ← score, sub_self, abs_zero]
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hd, hc⟩ := Metric.eventually_nhds_iff.mp close
  refine ⟨j, min ε δ, lt_min he hd, fun b hb hn => ⟨hm _ hb (lt_min_iff.mp hn).1, fun e => ?_⟩⟩
  have hit (z) : |score b z - score a z| < r := by
    have t := hc (y := b (point z) - a (point z)) (by
      rw [dist_zero_right]; exact (bound ha hb j (ps z)).trans_lt (lt_min_iff.mp hn).2) z trivial
    rwa [sub_add_cancel] at t
  have : |a.data.grade - b.data.grade| < r := by
    obtain ⟨z, hz⟩ := best ha
    obtain ⟨w, hw⟩ := best hb
    rw [abs_sub_comm, abs_lt]
    exact ⟨(abs_lt.mp (hit z)).1.trans_le (sub_le_sub (lower hb z) hz.ge),
      (sub_le_sub hw.ge (lower ha w)).trans_lt (abs_lt.mp (hit w)).2⟩
  rw [e] at this
  exact lt_irrefl r this

/-! ## The shear -/

def up : V 4 := tx 1 0
def f (t : ℝ) (p : V 4) := p + defZ p • (t • up)
def b (a : Rep) (t : ℝ) : Rep := Coord.pullback (f t) a

lemma origin : f 0 = id := funext fun _ => by simp [f]

lemma rest : b a 0 = a := by rw [b, origin, Coord.pullback_id]

lemma spf (t p) : sp (f t p) = sp p := by
  simp [f, sp_add, sp_smul, up, sp_tx]

lemma inj (t) : Function.Injective (f t) := by
  intro p q e
  have h : defZ p = defZ q := by
    unfold defZ
    rw [← spf t p, ← spf t q, e]
  rw [f, f, h] at e
  exact add_right_cancel e

lemma cz : ContDiff ℝ ∞ defZ :=
  (cd_iff_contDiff (flat 4) line).mp (cd_defZ _)

lemma fc : ContDiff ℝ ∞ (fun p : ℝ × V 4 => f p.1 p.2) :=
  contDiff_snd.add ((cz.comp contDiff_snd).smul (contDiff_fst.smul contDiff_const))

lemma jacf (t p w) : jacmat (f t) p *ᵥ w =
    w + (fderiv ℝ defZ p w * t) • up := by
  have h := (hasFDerivAt_id p).add
    (((cz.differentiable (by decide)) p).hasFDerivAt.smul_const (t • up))
  rw [jacmat_mulVec, mul_smul]
  exact congrArg (fun m : V 4 →L[ℝ] V 4 => m w) h.fderiv

lemma dcz (p w) :
    fderiv ℝ defZ p w = -(sph.factor (sp p)^2 * sp p ⬝ᵥ sp w) := by
  have h := jac_defZ p w
  rw [jac_mulVec] at h
  exact h

lemma jc : ContDiff ℝ ∞ (fun p : ℝ × V 4 => jacmat (f p.1) p.2) := by
  have cz' : ContDiff ℝ ∞ (fderiv ℝ defZ) := cz.fderiv_right (by simp)
  have h (w : V 4) : ContDiff ℝ ∞ (fun p : ℝ × V 4 => jacmat (f p.1) p.2 *ᵥ w) := by
    simp only [jacf]
    exact contDiff_const.add ((((cz'.comp contDiff_snd).clm_apply contDiff_const).mul
      contDiff_fst).smul contDiff_const)
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  have g := contDiff_pi.mp (h (Pi.single j 1)) i
  simp only [Matrix.mulVec_single_one] at g
  exact g

lemma bc (ha : a.Germ) {p} (hp : p ∈ sheet) :
    ContDiffAt ℝ ∞ (Function.uncurry (b a)) (0, p) := by
  have hg : ContDiffAt ℝ ∞ (fun q : ℝ × V 4 => a (f q.1 q.2)) (0, p) := by
    refine ContDiffAt.comp _ ?_ fc.contDiffAt
    simpa only [origin, id_eq] using cd ha hp
  exact (jc.contDiffAt.matrix_transpose.matrix_mul hg).matrix_mul jc.contDiffAt

lemma continuity {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {z : ℝ × V 4} {g : ℝ → V 4 → F}
    (h : ContDiffAt ℝ ∞ (Function.uncurry g) z) (j : ℕ) :
    ContinuousAt (fun q => jnorm j (g q.1) q.2) z := by
  induction j generalizing F with
  | zero =>
    simp only [jnorm_zero]
    exact h.continuousAt.norm
  | succ j ih =>
    simp only [jnorm_succ']
    refine h.continuousAt.norm.max (ih (g := fun t => fderiv ℝ (g t)) ?_)
    refine ContDiffAt.fderiv (𝕜 := ℝ) (x₀ := z) (n := ∞) (m := ∞) (f := fun q => g q.1)
      ?_ contDiffAt_snd (by simp)
    exact h.comp (z, z.2) (f := fun p : (ℝ × V 4) × V 4 => (p.1.1, p.2))
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)

lemma near (ha : a.Germ) (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Rep.size (b a t - a) j < ε := by
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ sheet, jnorm j (b a t - a) p < ε / 2 := by
    apply uniform isCompact_sheet
    intro p hp
    have hc : ContDiffAt ℝ ∞ (Function.uncurry fun t => b a t - a) (0, p) :=
      (bc ha hp).sub ((cd ha hp).comp (0, p) contDiffAt_snd)
    refine (continuity hc j).eventually_lt continuousAt_const ?_
    change jnorm j (b a 0 - a) p < _
    rw [rest, sub_self, jnorm_zero_fun]
    exact half_pos he
  filter_upwards [e] with t ht
  exact lt_of_le_of_lt (ciSup_le fun p => Real.iSup_le (fun hp => (ht p hp).le) (half_pos he).le)
    (half_lt_self he)

/-! ## Effect of the shear

At an old maximizer, average the new denominator for shears of both signs.
It strictly goes down; this will do if small shears are again genuine. -/

lemma sum (z : Z) (t : ℝ) :
    den (b a t (point z)) z + den (b a (-t) (point z)) z =
    2 * (den (a (point z)) z + (x z ⬝ᵥ v z)^2 * t^2 * bil (a (point z)) up up) := by
  have h0 : defZ (point z) = 0 := defZ_cylMap (0, z.1)
  have he (t) : f t (point z) = point z := by simp [f, h0]
  unfold den b Coord.pullback
  simp only [he, bil_pull, jacf, dcz, sub_eq_zero.mp h0]
  simp only [show sp (point z) = _ from sp_tx ..,
    sp_tx, bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  ring

lemma gain (ha : a.Germ) {t : ℝ} (ht : t ≠ 0)
    (hp : (b a t).Germ) (hm : (b a (-t)).Germ) :
    a.data.grade < (b a t).data.grade ∨ a.data.grade < (b a (-t)).data.grade := by
  obtain ⟨z, hz⟩ := best ha
  rw [← hz]
  have hnum : 0 < (x z ⬝ᵥ v z)^2 := by
    rw [← zero_mul (den (a (point z)) z), ← lt_div_iff₀ (positive ha z)]
    exact (positive_grade ha).trans_eq hz.symm
  have hu : bil (a (point z)) up up < 0 := by
    obtain ⟨_, hs, h⟩ := ha.solution
    exact (h.good (hs (ps z))).neg (ha.time _ (ps z))
  have decrease : den (b a t (point z)) z < den (a (point z)) z ∨
      den (b a (-t) (point z)) z < den (a (point z)) z := by
    by_contra! h
    refine not_lt_of_ge (add_le_add h.1 h.2) ?_
    rw [sum, ← two_mul]
    exact mul_lt_mul_of_pos_left (add_lt_of_neg_right _
      (mul_neg_of_pos_of_neg (mul_pos hnum (sq_pos_of_ne_zero ht)) hu)) two_pos
  exact decrease.imp
    (fun h => (div_lt_div_of_pos_left hnum (positive hp z) h).trans_le (lower hp z))
    (fun h => (div_lt_div_of_pos_left hnum (positive hm z) h).trans_le (lower hm z))

/-! ## Putting the gauge back -/

lemma fixup (t p) : jacmat (f t) p *ᵥ up = up := by
  simp [jacf, dcz, up, sp_tx]

variable [Sweep.PaneAPI] {D : Set (V 4)}

lemma stable (h : a.wall.Pane ∞ D) (hs : sheet ⊆ D) (p) (hp : p ∈ sheet) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, p), q.2 ∈ tube →
      f q.1 q.2 ∈ D ∧ Sliced (b a q.1 q.2) ∧ (Cone.ofSlice (b a q.1 q.2)).time up := by
  let l := 𝓝 ((0 : ℝ), p)
  have tb : Tendsto (Function.uncurry (b a)) l (𝓝 (a p)) := by
    simpa only [Function.uncurry, rest] using! (bc (h.germ hs) hp).continuousAt.tendsto
  have tp : Tendsto (Function.uncurry f) l (𝓝 p) := by
    simpa only [origin, id_eq] using! fc.continuous.tendsto (0, p)
  obtain ⟨_, hg, hv⟩ := h.regularNear
  have sym : ∀ᶠ q in l, (b a q.1 q.2).IsSymm := by
    filter_upwards [tp.eventually (hv.isOpen.eventually_mem (hg (hs hp)))] with q hq
    exact (hv.good _ hq).isSymm.pull _
  obtain ⟨O, ho, he⟩ := h.tube.exists_open
  filter_upwards [tp.eventually (ho.eventually_mem (show p ∈ O from
    (show p ∈ tube ∩ O from he ▸ hs hp).2)),
    tb.eventually_sliced (h.sliced (hs hp)) sym] with q hq hb ht
  have hm : f q.1 q.2 ∈ D := by
    rw [he]
    exact ⟨show sp _ ∈ disk by rwa [spf], hq⟩
  refine ⟨hm, hb, (Cone.ofSlice_time ..).mpr ⟨?_, by simp [up]⟩⟩
  rw [b, Coord.pullback, bil_pull, fixup]
  exact (h.good hm).neg (h.time _ hm)

omit [Sweep.PaneAPI] in
lemma connect {P : ℝ → V 4 → Prop}
    (h : ∀ p ∈ sheet, ∀ᶠ q : ℝ × V 4 in 𝓝 (0, p), q.2 ∈ tube → P q.1 q.2) :
    ∀ᶠ t in 𝓝 0, ∃ U, RelOpen U tube ∧ sheet ⊆ U ∧ IsPreconnected U ∧ ∀ p ∈ U, P t p := by
  have sub : {0} ×ˢ sheet ⊆ interior {q | q.2 ∈ tube → P q.1 q.2} := by
    rintro ⟨_, p⟩ ⟨(rfl : _ = 0), hp⟩
    exact mem_interior_iff_mem_nhds.mpr (h p hp)
  obtain ⟨_, _, ho, hv, hz, hs, h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_sheet isOpen_interior sub
  obtain ⟨δ, hd, ht⟩ := isCompact_sheet.exists_thickening_subset_open hv hs
  have ct : Convex ℝ tube := convex_disk.linear_preimage (spCLM 3).toLinearMap
  have cs : Convex ℝ sheet :=
    convex_disk.linear_image ((txCLE 3).toLinearMap.comp (LinearMap.inr ℝ ℝ _))
  filter_upwards [ho.mem_nhds (hz rfl)] with t he
  exact ⟨tube ∩ Metric.thickening δ sheet, (RelOpen.refl _).inter_open Metric.isOpen_thickening,
    subset_inter sheet_subset_tube (Metric.self_subset_thickening hd _),
    (ct.inter (cs.thickening δ)).isPreconnected, fun p hp =>
      (h.trans interior_subset) (a := (t, p)) ⟨he, ht hp.2⟩ hp.1⟩

variable [CurvatureAPI] [SurfaceAPI] [InitialAPI]

lemma genuine (ha : a.Germ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (b a t).Germ ∧ (b a t).data.charges = a.data.charges := by
  obtain ⟨D, hs, h⟩ := ha.pane
  filter_upwards [connect (P := fun t p => f t p ∈ D ∧ Camera.Threaded (b a t p))
      (stable h hs)] with t ht
  obtain ⟨U, ho, hu, hc, he⟩ := ht
  have m : Camera.Mounted a.wall D U (f t) := {
    wall := h.toLocal
    Ω := rfl
    relOpen := ho
    conn := hc
    sheet_sub := hu
    maps := fun _ hp => (he _ hp).1
    nice := fun _ _ => .of_forall fun _ =>
      ⟨(fc.comp (contDiff_const.prodMk contDiff_id)).contDiffAt, congrArg rad (spf ..)⟩
    inj := (inj t).injOn
    mark := fun q _ => by rw [f, defZ_cylMap, zero_smul, add_zero, Rep.mark_cylMap]
    future := by
      have hz : (0 : V 4) ∈ sheet :=
        ⟨0, interior_subset zero_mem_interior_disk, tx_zero_zero⟩
      rw [show tx 1 (0 : V 3) = up from rfl, fixup]
      exact h.time _ (he 0 (hu hz)).1 }
  obtain ⟨hp, sl, eq⟩ := Camera.Mounted_attach m (fun p hp => (he p hp).2)
  refine ⟨hp.germ hu, ?_⟩
  change _ = (b a t).data at eq
  rw [← eq]
  exact (sl.charges h.toGood).trans (ha.slice hs |>.charges h.toGood).symm

lemma choose {U} (h : IData.Open U) (ha : a.Germ) (hu : a.data ∈ U) (c : ℝ) :
    ∃ d ∈ U, d.grade ≠ c ∧ d.charges = a.data.charges := by
  by_cases hc : a.data.grade = c
  · subst c
    obtain ⟨j, ε, hε, test⟩ := h.jet _ ha hu
    have hood := (genuine ha).and (near ha j ε hε)
    have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : ℝ)
    obtain ⟨δ, hd, tall⟩ := Metric.eventually_nhds_iff.mp (hood.and (neg.eventually hood))
    obtain ⟨t, ht, ht'⟩ := exists_between hd
    obtain ⟨hp, hm⟩ := tall (show dist t 0 < δ by rwa [Real.dist_0_eq_abs, abs_of_pos ht])
    rcases gain ha ht.ne' hp.1.1 hm.1.1 with lt | lt
    · exact ⟨_, test _ hp.1.1 hp.2, lt.ne', hp.1.2⟩
    · exact ⟨_, test _ hm.1.1 hm.2, lt.ne', hm.1.2⟩
  exact ⟨_, hu, hc, rfl⟩

public theorem contrast [Sweep.CompatibleAPI] : Contrast where
  other h d hd c := by
    obtain ⟨a, ha, rfl⟩ := (h.admissible d hd).exists_germ
    obtain ⟨d, hu, hn, he⟩ := choose h ha hd c
    exact ⟨_, fun _ hx => hx.1, avoid h c, ⟨_, ⟨hu, hn⟩, he⟩, fun _ hx => hx.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Tilt.contrast

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tilt
