module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalClassical
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RUAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NewsGlobalBarrier
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News.MainNewsUnique
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.Edge.Internal.Interior
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Retarded uniqueness and recovery cap: global geometry

Principal lemmas here (in `News`):

* `Retarded.universal`
* `Collar.Cap.dev`, `Collar.Cap.retarded`

## Strategy

CLK §NU3. For two retarded solutions, identify sufficiently thin collars
of scri. Construct a common Cauchy set using an arbitrarily steep barrier
(`IsBarrier`). If the target is a maximal development, CBG transfer extends
this identification to embed the whole competitor.

Global part of CLK NF5 (`prop:news-recovery`). From a regular conformal
cap with spacelike slice:

* Every causal line has a past endpoint on the cone, and meets the slice.
* Embedding in a maximal development covers the whole past of the slice.
* The maximal development is retarded.

For coverage we follow NF5's geodesic completeness argument. We write
it as an energy estimate in *physical affine parameter*, and prove
completeness even for causal geodesics, not just null ones.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

section
namespace News

open NP _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
sb_fix_matrix

variable {X Y : Collar} {f : News} {L : V 4 → ℝ} {x : V 4}
  {N : Mfd 4} {g : Lor N} {M : Set N} {e : V 4 → N}

/-! ## Physical metric in the collar -/

namespace Collar.Valid

public lemma open_body (h : X.Valid f) : IsOpen X.body :=
  h.isOpen.inter ((isOpen_lt (continuous_rad.comp continuous_sp) (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 0) continuous_const))

private lemma pos (h : X.Valid f) (hx : x ∈ X.body) :
    0 < ((X.Ω x)⁻¹ ^ 2) :=
  pow_pos (inv_pos.mpr (h.positive _ hx)) _

public lemma cone_eq (h : X.Valid f) (hx : x ∈ X.body) :
    X.lor.cone x = (Cone.ofSlice (X.g x)).scale ((X.Ω x)⁻¹ ^ 2) :=
  Cone.ofSlice_smul (h.pos hx) _

public lemma causal_iff (h : X.Valid f) (hx : x ∈ X.body) (v : V 4) :
    X.lor.causal x v ↔ (Cone.ofSlice (X.g x)).causal v := by
  rw [Lor.causal, h.cone_eq hx, Cone.scale_causal _ (h.pos hx)]

public lemma sliced_physical (h : X.Valid f) (x : V 4) (hx : x ∈ X.body) :
    Sliced (X.physical x) :=
  (h.sliced x hx.1).smul (h.pos hx)

public lemma regular_lor (h : X.Valid f) : X.lor.Regular ∞ X.body := by
  refine Lor.regular_ofSlice h.sliced_physical h.open_body ?_
  exact (((h.cdΩ.mono inter_subset_left).inv (fun _ hx => (h.positive _ hx).ne')).pow 2).smul
    (h.cdG.mono inter_subset_left)

public lemma ricciFlat_lor (h : X.Valid f) : X.lor.RicciFlat ∞ X.body :=
  Lor.ricciFlat_flat.mpr ⟨h.regular_lor, h.vacuum⟩

public lemma temporal_time (h : X.Valid f) :
    X.lor.TemporalOn (fun z : V 4 => z 0) X.body :=
  Lor.temporalOn_ofSlice h.sliced_physical

public lemma temporalAt (h : X.Valid f) (hx : x ∈ X.body)
    (cd : ContDiffAt ℝ 1 L x)
    (d : ∀ v, (Cone.ofSlice (X.g x)).causal v → v ≠ 0 → 0 < fderiv ℝ L x v) :
    X.lor.TemporalAt L x := by
  refine ⟨(cdAt_iff_contDiffAt (SmoothBranching.flat 4) line).mpr cd, fun v hv hne => ?_⟩
  rw [jac_mulVec]
  exact d v ((h.causal_iff hx _).mp hv) hne

end Collar.Valid

/-! ## Common Cauchy set

Consider a collar `collar L` embedded as an open set in spacetime. Suppose
that every causal line starts there from scri, and the embedding is
separated (its graph cannot accumulate between scri and spacetime).
We get a Cauchy set in spacetime defined solely in terms of `L`.
-/

@[expose] public def sectionSet (L : V 4 → ℝ) : Set (V 4) :=
  {x ∈ collar L | L x + x 0 = topTime}

public structure Thin (g : Lor N) (M : Set N) (X : Collar) (L : V 4 → ℝ) (e : V 4 → N) (f : News) :
    Prop where
  valid : X.Valid f
  barrier : IsBarrier X.g X.U L
  iso : X.lor.IsoEmb g ∞ (collar L) M e
  sep : ∀ x ∈ scri, ∀ y ∈ M,
    (x, y) ∉ closure ((fun z => (z, e z)) '' collar L)
  past : ∀ p, g.Line M p → ∃ x ∈ scri, ∃ z : ℝ → V 4,
    Tendsto z atBot (𝓝 x) ∧ (∀ᶠ t in atBot, z t ∈ collar L ∧ e (z t) = p t)

lemma subset_body (b : IsBarrier X.g X.U L) : collar L ⊆ X.body :=
  fun _ hx => ⟨b.collar_subset hx, hx.1⟩

namespace Thin

variable (h : Thin g M X L e f)
include h

lemma temporalL : X.lor.TemporalOn L (collar L) := fun _ hx =>
  h.valid.temporalAt (subset_body h.barrier hx)
    ((h.barrier.cd _ hx.1.2).of_le (by simp))
    (h.barrier.time _ hx.1 (hx.2.le.trans (by norm_num)))

lemma temporalT : X.lor.TemporalOn (fun z : V 4 => z 0) (collar L) :=
  h.valid.temporal_time.mono (subset_body h.barrier)

lemma good : X.lor.GoodOn (collar L) :=
  h.valid.regular_lor.toGoodOn.mono (subset_body h.barrier)

/-- No point outside the embedded collar can be approached with t and L
bounded away from their upper caps. -/
lemma trap {b t : ℝ} (hb : b < 1) (ht : t < topTime) :
    closure (e '' {x ∈ collar L | x 0 ≤ t ∧ L x ≤ b}) ∩ M ⊆ e '' collar L := by
  rintro y ⟨hy, hm⟩
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff_seq_limit.mp hy
  choose u hu he using hv
  obtain ⟨x, hx, φ, hφ, hxt⟩ := (h.barrier.compact ht b).tendsto_subseq (x := u)
    (fun n => ⟨⟨(hu n).1.1.1.le, (hu n).2.1⟩, (hu n).2.2⟩)
  have ht' := hx.1.2.trans_lt ht
  have hyt : Tendsto (e ∘ u ∘ φ) atTop (𝓝 y) :=
    (hv'.comp hφ.tendsto_atTop).congr (fun n => (he _).symm)
  rcases lt_or_eq_of_le (show rad (sp x) ≤ x 0 from hx.1.1) with hr | hr
  · have hc : x ∈ collar L := ⟨⟨hr, ht'⟩, hx.2.trans_lt hb⟩
    exact ⟨x, hc, tendsto_nhds_unique ((h.iso.continuousAt hc).tendsto.comp hxt) hyt⟩
  · exact (h.sep x ⟨hr, ht'⟩ y hm (mem_closure_iff_seq_limit.mpr
      ⟨_, fun n => ⟨_, (hu _).1, rfl⟩, hxt.prodMk_nhds hyt⟩)).elim

variable [Lor.PathTheory]

lemma pull {y : V 4} (hx : x ∈ collar L) (hy : y ∈ collar L)
    (c : g.Causal (e '' collar L) (e x) (e y)) :
    X.lor.Causal (collar L) x y := by
  have h' := h.iso.invFunOn.map_causal c
  have i := h.iso.injOn.leftInvOn_invFunOn
  rwa [i hx, i hy] at h'

/-- The embedded collar traps past curves. Work with the sets truncated
jointly by t and L: relative closedness and past trapping for these
reduce, by `trap`, to the same questions inside the collar.
There we can just use monotonicity. -/
lemma pastSet : g.PastSet M (e '' collar L) := by
  rintro p _ c ⟨x, hx, rfl⟩
  let D := e '' {y ∈ collar L | y 0 ≤ x 0 ∧ L y ≤ L x}
  suffices p ∈ D by exact image_mono (fun _ h => h.1) this
  refine c.of_local (fun a b => b ∈ D → a ∈ D) (fun h k m => h (k m)) ?_
    ⟨x, ⟨hx, le_rfl, le_rfl⟩, rfl⟩
  intro q hq
  by_cases hD : q ∈ closure D
  · refine ⟨_, h.iso.isOpen_image.mem_nhds (h.trap hx.2 hx.1.2 ⟨hD, hq⟩), ?_⟩
    rintro a _ c' ⟨v, ⟨hv, ht, hL⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := c'.left_mem.2
    have huv := h.pull hu hv (c'.mono inter_subset_right)
    exact ⟨u, ⟨hu, (huv.temporal_le h.temporalT).trans ht,
      (huv.temporal_le h.temporalL).trans hL⟩, rfl⟩
  · exact ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hD,
      fun _ _ c' hm => (c'.right_mem.2 (subset_closure hm)).elim⟩

lemma acausal : g.Acausal M (e '' sectionSet L) := by
  rintro _ ⟨x, ⟨hx, tx⟩, rfl⟩ _ ⟨z, ⟨hz, tz⟩, rfl⟩ p c d
  have d' := h.pastSet.causal d (mem_image_of_mem e hz)
  obtain ⟨y, hy, rfl⟩ := d'.left_mem
  have c' := h.pastSet.causal c d'.left_mem
  have c'' := h.pull hx hy c'
  have d'' := h.pull hy hz d'
  apply congrArg
  by_contra hne
  have ta : x 0 < z 0 := (c''.temporal_lt h.good h.temporalT hne).trans_le
    (d''.temporal_le h.temporalT)
  have tb := (c''.trans d'').temporal_le h.temporalL
  linarith only [tx, tz, ta, tb]

end Thin

/-- A line in the open image of an embedding lifts to a line in the source. -/
lemma lift_line [Lor.PathTheory] {N' : Mfd 4} {g' : Lor N'} {M' : Set N'}
    {F : N → N'} {p : ℝ → N'} {k : ℕ∞ω}
    (h : g.IsoEmb g' k M M' F) (hp : g'.Line (F '' M) p) :
    ∃ q, g.Line M q ∧ F ∘ q = p := by
  choose q hq he using hp.mem
  refine ⟨q, ⟨?_, hq, ?_, ?_⟩, funext he⟩
  · have : Nonempty N.carrier := ⟨q 0⟩
    have eq : Function.invFunOn F M ∘ p = q := funext fun t => by
      rw [Function.comp_apply, ← he t, h.injOn.leftInvOn_invFunOn (hq t)]
    rw [← eq]
    exact h.invFunOn.map_causalOn (fun t _ => hp.mem t) hp.causalOn
  · exact fun x hx hlim => hp.future _ (mem_image_of_mem F hx)
      (((h.continuousAt hx).tendsto.comp hlim).congr he)
  · exact fun x hx hlim => hp.past _ (mem_image_of_mem F hx)
      (((h.continuousAt hx).tendsto.comp hlim).congr he)

namespace Thin

variable (h : Thin g M X L e f) [Lor.LimitAPI]
include h

/-- In the collar a line starting below the section must hit the section:
use escape from a compact truncated cone region. -/
lemma meets_from {q : ℝ → V 4} (hq : X.lor.Line (collar L) q)
    (hstart : L (q 0) + q 0 0 ≤ topTime) :
    ∃ s, q s ∈ sectionSet L := by
  let d := L (q 0)
  have hd := h.barrier.pos _ (hq.mem 0).1
  have ht : topTime - d < topTime := sub_lt_self _ hd
  let D := {x | (x ∈ cone ∧ x 0 ≤ topTime - d) ∧ L x ≤ topTime}
  let K := D ∩ L ⁻¹' Ici d
  have hc (x : V 4) (hx : x 0 < topTime) : ContinuousAt L x :=
    (h.barrier.cd _ hx).continuousAt
  have comp : IsCompact K := by
    have hD : IsCompact D := h.barrier.compact ht topTime
    have hL : ContinuousOn L D := fun _ hx =>
      (hc _ (hx.1.2.trans_lt ht)).continuousWithinAt
    exact hD.of_isClosed_subset (hL.preimage_isClosed_of_isClosed hD.isClosed isClosed_Ici)
      inter_subset_left
  have sub : K ⊆ collar L := by
    rintro x ⟨⟨⟨hr, hx⟩, hx'⟩, hx''⟩
    have lt := hx.trans_lt ht
    refine ⟨⟨lt_of_le_of_ne hr ?_, lt⟩, hx'.trans_lt (by norm_num [topTime])⟩
    exact fun he => (lt_of_lt_of_le hd hx'').ne' (h.barrier.zero x ⟨he, lt⟩)
  obtain ⟨t, hnot, ht0⟩ := ((hq.ray.escapes (h.temporalT.stronglyCausal h.good) comp sub).and
    (eventually_ge_atTop 0)).exists
  have habove : topTime ≤ L (q t) + q t 0 := by
    have hd' : d ≤ L (q t) := (hq.causal ht0).temporal_le h.temporalL
    have hm := (hq.mem t).1.1.le
    have hpos := (rad_nonneg _).trans hm
    by_contra! hlt
    exact hnot ⟨⟨⟨hm, by linarith only [hd', hlt]⟩, by linarith only [hpos, hlt]⟩, hd'⟩
  have cq : Continuous q := hq.continuous
  have c : Continuous (fun t => L (q t) + q t 0) :=
    (continuous_iff_continuousAt.mpr fun t =>
      (hc _ (hq.mem t).1.2).comp cq.continuousAt).add ((continuous_apply 0).comp cq)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht0 c.continuousOn ⟨hstart, habove⟩
  exact ⟨s, hq.mem s, hs⟩

public lemma cauchy [Lor.PathTheory] : g.Cauchy M (e '' sectionSet L) := by
  refine ⟨(image_mono (fun _ hx => hx.1)).trans h.iso.mapsTo.image_subset,
    h.acausal, fun p hp => ?_⟩
  obtain ⟨x, hx, z, hz, he⟩ := h.past p hp
  have evt : ∀ᶠ t in atBot, L (z t) + z t 0 < topTime := by
    have hlt : L x + x 0 < topTime := by
      rw [h.barrier.zero x hx, zero_add]
      exact hx.2
    exact (((h.barrier.cd x hx.2).continuousAt.tendsto.comp hz).add
      ((continuous_apply 0).continuousAt.tendsto.comp hz)).eventually
        (gt_mem_nhds hlt)
  obtain ⟨t, ⟨hzt, hez⟩, ht⟩ := (he.and evt).exists
  obtain ⟨a, ha, ha0, -⟩ := hp.restrict_line h.iso.mapsTo.image_subset
    (fun _ hy => mem_nhdsWithin_of_mem_nhds (h.iso.isOpen_image.mem_nhds hy))
    (show p t ∈ _ from ⟨z t, hzt, hez⟩)
  obtain ⟨q, hq, heq⟩ := lift_line h.iso ha
  have eq s : e (q s) = p (a s) := congrFun heq s
  have hstart : q 0 = z t :=
    h.iso.injOn (hq.mem 0) hzt (by rw [eq 0, ha0, hez])
  obtain ⟨s, hs⟩ := h.meets_from hq (hstart.symm ▸ ht.le)
  exact ⟨a s, q s, hs, eq s⟩

end Thin

/-! ## Physical isometry from an identification -/

lemma zero_scri : (0 : V 4) ∈ scri :=
  ⟨rad_zero, show 0 < topTime by norm_num [topTime]⟩

private def axis (t : ℝ) : V 4 := tx t 0

private lemma axis_deriv (t : ℝ) : HasDerivAt axis (Pi.single 0 1) t :=
  hasDerivAt_tx_left' t 0

private lemma axis_limit : Tendsto axis (𝓝[>] 0) (𝓝 0) := by
  have e : axis 0 = 0 := tx_zero_zero
  exact e ▸ (axis_deriv 0).continuousAt.continuousWithinAt

private lemma axis_inside : ∀ᶠ t in 𝓝[>] 0, axis t ∈ inside := by
  filter_upwards [Ioo_mem_nhdsGT zero_scri.2] with t ht
  rwa [axis, inside, mem_ofPred, tx_zero, sp_tx, rad_zero]

private lemma axis_collar (b : IsBarrier X.g X.U L) :
    ∀ᶠ t in 𝓝[>] 0, axis t ∈ collar L := by
  filter_upwards [axis_limit.eventually (b.eventually_collar zero_scri), axis_inside]
    with t ht using ht

private lemma axis_body (hx : X.Valid f) :
    ∀ᶠ t in 𝓝[>] 0, axis t ∈ X.body := by
  filter_upwards [axis_limit (hx.isOpen.mem_nhds (hx.sub zero_scri)), axis_inside]
    with t hm hi using ⟨hm, hi⟩

variable {U : Set (V 4)} {φ : V 4 → V 4} {a : V 4 → ℝ}

namespace Collar.Identifies
open Cone.Extensions

lemma physical_eq (h : X.Identifies Y U φ a) (hx : x ∈ U ∩ X.body) :
    pull (Y.physical (φ x)) (jacmat φ x) = X.physical x := by
  have hx' : x ∈ U ∩ (scri ∪ X.body) := ⟨hx.1, .inr hx.2⟩
  have hp : pull (Y.g (φ x)) (jacmat φ x) = _ := h.conformal x hx'
  rw [physical, physical, smul_pull, hp, h.scale x hx', mul_inv_rev, mul_pow, smul_smul,
    mul_assoc, inv_pow, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ (h.positive x hx.1).ne'),
    mul_one]

/-- On the physical inside, the identification preserves time orientation:
if not, consider the image of the time axis near the vertex. -/
lemma localIso [Lor.PathTheory] (h : X.Identifies Y U φ a)
    (hx : X.Valid f) (hy : Y.Valid f) (b : IsBarrier X.g X.U L) (sub : collar L ⊆ U) :
    X.lor.LocalIso Y.lor ∞ (collar L) Y.body φ := by
  have subX := subset_body b
  have sub' := subset_inter sub subX
  rcases Lor.localIso_or_reverse (k := ∞)
    (hx.regular_lor.toGoodOn.mono subX) hy.regular_lor.toGoodOn b.collar_open b.collar_preconnected
    (h.inside.mono_left sub') (cdOn_flat_iff.mpr (h.cd.mono sub))
    (fun _ hz => h.physical_eq (sub' hz)) with good | rev
  · exact good
  have lim : Tendsto (fun t => φ (axis t) 0) (𝓝[>] 0) (𝓝 0) := by
    have cz := h.cd.continuousOn.continuousAt (h.isOpen.mem_nhds (h.sub zero_scri))
    have l := cz.tendsto.comp axis_limit
    rw [h.tip] at l
    exact ((continuous_apply 0).continuousAt.tendsto.comp l)
  have coneLim := ((hx.cdG.continuousOn.cone_ofSlice hx.sliced).continuousAt
    (hx.isOpen.mem_nhds (hx.sub zero_scri))).tendsto.comp axis_limit
  rw [hx.flat] at coneLim
  obtain ⟨s, hs, hs'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((axis_collar b).and (coneLim.eventually_time tendsto_const_nhds
      (Cone.good_minkowski _) (Cone.minkowski_time_single_zero 4)))
  have him := rev.mapsTo (hs' ⟨hs, le_rfl⟩).1
  apply ((rad_nonneg _).trans_lt him.2.1).not_ge _ |>.elim
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT hs] with t ht
  have c : X.lor.Causal (collar L) (axis t) (axis s) := by
    have incl : Icc t s ⊆ Ioc 0 s := fun _ hu => ⟨ht.1.trans_le hu.1, hu.2⟩
    refine .of_deriv ht.2 (fun u _ => (axis_deriv u).differentiableAt)
      (fun _ hu => (hs' (incl hu)).1) ?_
    intro u hu
    have m := subX (hs' (incl hu)).1
    rw [hx.causal_iff m, (axis_deriv u).deriv]
    exact (hx.sliced _ m.1).good.causal_of_time (hs' (incl hu)).2
  exact (rev.map_causal c).of_reverse.temporal_le hy.temporal_time

end Collar.Identifies

variable {N' : Mfd 4} {g' : Lor N'} {M' : Set N'} {e' : V 4 → N'}

/-- Rigidity from agreement on an open neighborhood of the vertex
(on the physical side), in any spacetime where the neighborhood embeds. -/
lemma eqOn_of_near_axis [Lor.GeoAPI] {F G : N → N'}
    (hF : g.LocalIso g' ∞ M M' F) (hG : g.LocalIso g' ∞ M M' G)
    (hg : g.Regular ∞ M) (hg' : g'.Regular ∞ M') (hc : IsPreconnected M)
    (he : X.lor.LocalIso g ∞ U M e)
    (ha : ∀ᶠ t in 𝓝[>] 0, axis t ∈ U)
    (h : ∀ᶠ x in 𝓝[U] (0 : V 4), F (e x) = G (e x)) :
    EqOn F G M := by
  obtain ⟨t, ht, ht'⟩ := (ha.and
    (axis_limit.eventually (eventually_nhdsWithin_iff.mp h).eventually_nhds)).exists
  have eq : F =ᶠ[𝓝 (e (axis t))] G := by
    rw [← he.map_nhds ht, EventuallyEq, eventually_map]
    filter_upwards [he.isOpen.mem_nhds ht, ht'] with x hx hxe using hxe hx
  intro y hy
  exact ((hF.of_le (by simp)).rigid (hG.of_le (by simp)) hg.two hg'.two
    subset_rfl hc (he.mapsTo ht) eq.eq_of_nhds (jac_congr eq) hy).eq_of_nhds

public lemma Thin.transfer [Lor.PathTheory] [Lor.LimitAPI] [CurvatureAPI] [Cau.CBG40]
    {σ : V 3 → N'} (h : Thin g M X L e f)
    (iso' : X.lor.IsoEmb g' ∞ (collar L) M' e')
    (hc : g'.Cauchy M' (e' '' sectionSet L))
    (hg : g.Vacuum ∞ M) (hg' : g'.MG M' σ) :
    ∃ F, g.IsoEmb g' ∞ M M' F ∧ ∀ x ∈ collar L, F (e x) = e' x := by
  have iso := iso'.comp h.iso.invFunOn
  let j := e' ∘ Function.invFunOn e (collar L)
  have hj {x} (hx : x ∈ collar L) : j (e x) = e' x :=
    congrArg e' (h.iso.injOn.leftInvOn_invFunOn hx)
  have hc' : g'.Cauchy M' (j '' (e '' sectionSet L)) := by
    rw [← image_comp, EqOn.image_eq (show EqOn (j ∘ e) e' (sectionSet L)
      from fun _ hx => hj hx.1)]
    exact hc
  obtain ⟨F, hF, he⟩ := hg'.mg40.transfer (hg.of_le (by decide)) h.cauchy
    (image_mono (fun _ hx => hx.1)) h.iso.mapsTo.image_subset
    (h.barrier.collar_preconnected.image _ h.iso.continuousOn) (iso.of_le (by simp)) hc'
  exact ⟨F, (hF.of_le (by norm_num)).upgrade (by decide) hg.toRegular hg'.toRegular,
    fun x hx => (he (mem_image_of_mem e hx)).trans (hj hx)⟩

public lemma Retarded.thin (h : Retarded g M X e f) (b : IsBarrier X.g X.U L) :
    Thin g M X L e f := by
  refine ⟨h.collar, b, h.iso.mono b.collar_open (subset_body b)
      (h.iso.mapsTo.mono_left (subset_body b)), ?_, ?_⟩
  · exact fun x hx y hy hm => h.separated x hx y hy
      (closure_mono (image_mono (subset_body b)) hm)
  · intro p hp
    obtain ⟨x, hx, z, hz, he⟩ := h.past p hp
    refine ⟨x, hx, z, hz, ?_⟩
    filter_upwards [he, hz.eventually (b.eventually_collar hx)]
      with t ht hc using ⟨hc ht.1.2, ht.2⟩

public lemma Collar.Identifies.restrict_to_barrier (h : X.Identifies Y U φ a)
    (b : IsBarrier X.g X.U L) :
    ∃ S, X.Identifies Y S φ a ∧ S ∩ X.body ⊆ collar L := by
  let S := U ∩ interior (L ⁻¹' Iio 1)
  refine ⟨S, ?_, fun x hx => ⟨hx.2.2, show x ∈ L ⁻¹' Iio 1 from interior_subset hx.1.2⟩⟩
  have sub : S ⊆ U := inter_subset_left
  refine
    { isOpen := h.isOpen.inter isOpen_interior
      sub := ?_
      cd := h.cd.mono sub
      cdA := h.cdA.mono sub
      positive := fun x hx => h.positive _ (sub hx)
      tip := h.tip
      mark := h.mark
      inside := h.inside.mono_left (inter_subset_inter_left _ sub)
      conformal := fun x hx => h.conformal _ ⟨sub hx.1, hx.2⟩
      scale := fun x hx => h.scale _ ⟨sub hx.1, hx.2⟩ }
  intro x hx
  have hlt : L x < 1 := (b.zero x hx).trans_lt one_pos
  exact ⟨h.sub hx, mem_interior_iff_mem_nhds.mpr
    ((b.cd x hx.2).continuousAt (gt_mem_nhds hlt))⟩

/-! ## Marked embedding -/

public theorem MarkedEmbedding.unique [Lor.GeoAPI] [UAPI] {F G : N → N'}
    (hF : MarkedEmbedding g M X e g' M' Y e' F)
    (hG : MarkedEmbedding g M X e g' M' Y e' G)
    (hx : Retarded g M X e f) (hy : Retarded g' M' Y e' f) :
    EqOn F G M := by
  obtain ⟨hF, U, φ, _, hφ, heF⟩ := hF
  obtain ⟨hG, U', ψ, _, hψ, heG⟩ := hG
  refine eqOn_of_near_axis hF.toLocalIso hG.toLocalIso hx.vacuum.toRegular
    hy.vacuum.toRegular hx.vacuum.connected.isPreconnected hx.iso.toLocalIso
    (axis_body hx.collar) ?_
  have hu := hφ.isOpen.mem_nhds (hφ.sub zero_scri)
  have hu' := hψ.isOpen.mem_nhds (hψ.sub zero_scri)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hu,
    mem_nhdsWithin_of_mem_nhds hu', UAPI.unique hx.collar hy.collar hφ hψ] with x hx hu hu' he
  rw [heF x ⟨hu, hx⟩, heG x ⟨hu', hx⟩, he]

variable {W : Set (V 4)} {ψ : V 4 → V 4} {a' : V 4 → ℝ}
variable [Lor.GeoAPI] [Lor.PathTheory] [UAPI]

/-- To get actual inverse maps, use tip uniqueness and rigidity
on a connected collar. -/
lemma Collar.Identifies.left_inv (hφ : X.Identifies Y U φ a)
    (hψ : Y.Identifies X W ψ a') (hx : X.Valid f) (hy : Y.Valid f) :
    ∃ L, IsBarrier X.g X.U L ∧ collar L ⊆ U ∧ LeftInvOn ψ φ (collar L) := by
  have c := hψ.comp hφ hx hy
  obtain ⟨L, b⟩ := (hx.barrier_geometry (c.isOpen.inter hx.isOpen)
    (subset_inter c.sub hx.sub) inter_subset_right).exists_barrier
  have b' : IsBarrier X.g X.U L :=
    { b with mem := fun z hz hle => (b.mem z hz hle).2 }
  have h₁ := c.localIso hx hx b' (b.collar_subset.trans inter_subset_left)
  have h₂ := (refl X).localIso hx hx b' (subset_univ _)
  have hr := hx.regular_lor
  have hr' := hr.mono b.collar_open (subset_body b')
  refine ⟨L, b', fun _ hx => (b.collar_subset hx).1.1,
    eqOn_of_near_axis h₁ h₂ hr' hr b.collar_preconnected
      hr'.isoEmb_id.toLocalIso (axis_collar b') ?_⟩
  exact (UAPI.unique hx hx c (refl X)).filter_mono (nhdsWithin_mono _ (subset_body b'))

/-- A sufficiently thin collar in X embeds also in the target
via the identification with Y. It still catches every line. -/
public lemma Collar.Identifies.thin (hφ : X.Identifies Y U φ a)
    (hx : X.Valid f) (h : Retarded g M Y e f) :
    ∃ L, Thin g M X L (e ∘ φ) f := by
  have hy := h.collar
  obtain ⟨W, ψ, _, hψ⟩ := UAPI.identifies hy hx
  obtain ⟨L, b, hu, hleft⟩ := hφ.left_inv hψ hx hy
  obtain ⟨L', b', hw, hright⟩ := hψ.left_inv hφ hy hx
  have hi : X.lor.IsoEmb Y.lor ∞ (collar L) Y.body φ :=
    ⟨hφ.localIso hx hy b hu, hleft.injOn⟩
  refine ⟨L, hx, b, h.iso.comp hi, ?_, ?_⟩
  · intro x hx₀ y hy₀ hm
    have hc : ContinuousAt (fun z : V 4 × N => (φ z.1, z.2)) (x, y) :=
      ((hφ.cd.continuousOn.continuousAt (hφ.isOpen.mem_nhds (hφ.sub hx₀))).comp
        continuousAt_fst).prodMk_nhds continuousAt_snd
    have him := mem_closure_image hc hm
    refine h.separated _ (hφ.maps_boundary hx hy hx₀) _ hy₀
      (closure_mono ?_ him)
    rw [← image_comp]
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hi.mapsTo hz, rfl⟩
  · intro p hp
    obtain ⟨y, hy₀, z, hz, he⟩ := (h.thin b').past p hp
    have hx₀ := hψ.maps_boundary hy hx hy₀
    have ht := (hψ.cd.continuousOn.continuousAt
      (hψ.isOpen.mem_nhds (hψ.sub hy₀))).tendsto.comp hz
    refine ⟨_, hx₀, ψ ∘ z, ht, ?_⟩
    filter_upwards [he, ht.eventually (b.eventually_collar hx₀)] with t he hb
    exact ⟨hb (hψ.inside ⟨hw he.1, subset_body b' he.1⟩).2,
      (congrArg e (hright he.1)).trans he.2⟩

/-- A retarded MG development can accommodate any retarded competitor,
uniquely. -/
public theorem Retarded.universal [Lor.LimitAPI] [CurvatureAPI] [Cau.CBG40]
    {σ : V 3 → N} (h : Retarded g M Y e f) (hg : g.MG M σ) :
    Universal g M Y e f := by
  refine ⟨h, ?_⟩
  intro N' g' M' X e' hx
  obtain ⟨U, φ, a, hφ⟩ := UAPI.identifies hx.collar h.collar
  obtain ⟨L, ht⟩ := hφ.thin hx.collar h
  obtain ⟨F, hF, hFe⟩ := (hx.thin ht.barrier).transfer ht.iso ht.cauchy hx.vacuum hg
  obtain ⟨S, hφ', hs⟩ := hφ.restrict_to_barrier ht.barrier
  have hm : MarkedEmbedding g' M' X e' g M Y e F :=
    ⟨hF, S, φ, a, hφ', fun x hx => hFe _ (hs hx)⟩
  exact ⟨F, hm, fun _ h' => h'.unique hm hx h⟩

end News
end

section
namespace Lor

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff
sb_fix_matrix

/-! ## Past completeness

Suppose the physical causal geodesic z has past endpoint at Ω=0 with
regular unphysical metric g. Near such an endpoint, energy

  E = −G(e,v),   v = z',  G physical metric

for constant timelike e controls Ω⁻² times velocity. We bound E and 1/Ω
together, assuming the physical affine parameter is bounded below,
contradicting 1/Ω blowing up at the endpoint.

Indeed, with τ the temporal coordinate, we have

    E' = −(∂ₑG)(v,v)/2 = −(∂ₑg)(v,v)/(2Ω²) + m (∂ₑΩ)/Ω
    ‖v‖ ≲ τ',   ‖v‖ ≲ Ω² E,   m = G(v,v) constant,

so E' ≥ −C (τ' E + Ω⁻¹), (Ω⁻¹)' ≥ −C E.
Use an integrating factor.
-/

open Cau.Edge.Internal

variable {G g : V 4 → Mat 4 4} {Ω : V 4 → ℝ}

lemma conformal_deform {x : V 4} (hG : Coord.IsMetricAt 1 G x)
    (hg : DifferentiableAt ℝ g x) (hΩ : DifferentiableAt ℝ Ω x) (hne : Ω x ≠ 0)
    (he : ∀ᶠ y in 𝓝 x, ∀ u v, bil (g y) u v = (Ω y) ^ 2 * bil (G y) u v) (e v : V 4) :
    -deform G (fun _ => e) x v / 2 =
      -(bil (fderiv ℝ g x e) v v / 2) / (Ω x) ^ 2 +
        (fderiv ℝ Ω x e * bil (G x) v v) / Ω x := by
  have h := deriv_line x e
  have h0 : x + (0 : ℝ) • e = x := by simp
  have d := (deriv_const_bil (deriv_comp hg h h0) v v).unique
    (((deriv_comp hΩ h h0).pow 2 |>.mul
      (deriv_const_bil (deriv_comp (hG.contDiffAt.differentiableAt one_ne_zero) h h0) v v))
      |>.congr_of_eventuallyEq (by
        rw [← h0] at he
        exact (h.continuousAt.eventually he).mono fun s hs => hs v v))
  simp at d
  rw [d]
  simp [deform, bil_zero_left]
  field_simp
  ring

-- Arithmetic form of H' ≥ −(a τ' + b) H, H = E + Ω⁻¹.

lemma energy_bound {C K r E τ : ℝ} {v : V 4}
    {dr : V 4 →L[ℝ] ℝ} {dg : Mat 4 4} {m' : ℝ}
    (hK : 0 < K) (hr : 0 < r)
    (hs : ‖v‖ ≤ K * τ) (he : ‖v‖ ≤ K * (r ^ 2 * E))
    (hr' : ‖dr‖ ≤ C) (hm' : -m' ≤ C) (hg' : 8 * ‖dg‖ ≤ C) :
    0 ≤ E ∧ 0 ≤ (C * K ^ 2 * τ + (C + C * K)) * (E + r⁻¹) +
      ((-(bil dg v v / 2) / r ^ 2 + m' / r) + -dr v / r ^ 2) := by
  have hC := (norm_nonneg _).trans hr'
  have hτ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hs) hK
  have hE := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    ((norm_nonneg _).trans he) hK) (sq_pos_of_pos hr)
  refine ⟨hE, ?_⟩
  have h₁ : bil dg v v / 2 / r ^ 2 ≤ C * K ^ 2 * τ * (E + r⁻¹) := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    calc
      _ ≤ 8 * ‖dg‖ * ‖v‖ * ‖v‖ := by
        have h := (le_abs_self _).trans (abs_bil_le dg v v)
        norm_num at h
        linear_combination h / 2
      _ ≤ C * (K * τ) * (K * (r ^ 2 * E)) := by gcongr
      _ = C * K ^ 2 * τ * E * r ^ 2 := by ring
      _ ≤ _ := by gcongr; simp [hr.le]
  have h₂ : -m' / r ≤ C * (E + r⁻¹) := by
    rw [div_eq_mul_inv]
    gcongr
    simp [hE]
  have h₃ : dr v / r ^ 2 ≤ C * K * (E + r⁻¹) := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    calc
      _ ≤ ‖dr‖ * ‖v‖ := le_trans (le_abs_self _) (dr.le_opNorm v)
      _ ≤ C * (K * (r ^ 2 * E)) := by gcongr
      _ = C * K * E * r ^ 2 := by ring
      _ ≤ _ := by gcongr; simp [hr.le]
  linear_combination h₁ + h₂ + h₃

lemma gronwall_past {I : Set ℝ} (hI : I.OrdConnected) (hn : I.Nonempty)
    {τ r : ℝ → ℝ} {a b x : ℝ} (H : ℝ → ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : Tendsto τ (lowerEnd I) (𝓝 x)) (hr : Tendsto r (lowerEnd I) (𝓝[>] 0))
    (h : ∀ᶠ s in lowerEnd I, (r s)⁻¹ ≤ H s ∧
      ∃ t d : ℝ, HasDerivAt τ t s ∧ HasDerivAt H d s ∧ 0 ≤ (a * t + b) * H s + d) :
    ¬ BddBelow I := by
  rintro ⟨c, hc⟩
  let F (s : ℝ) := Real.exp (a * τ s + b * s) * H s
  have hlim : Tendsto F (lowerEnd I) atTop := by
    obtain ⟨y, hy⟩ := exists_lt x
    refine tendsto_atTop_mono' _ ?_
      (hr.inv_tendsto_nhdsGT_zero.const_mul_atTop (Real.exp_pos (a * y + b * c)))
    filter_upwards [lowerEnd_mem I, ht.eventually (le_mem_nhds hy),
      hr.eventually self_mem_nhdsWithin, h] with s hs ht hr h
    have hr' := inv_pos.mpr (show 0 < r s from hr)
    change _ * (r s)⁻¹ ≤ Real.exp _ * _
    have := hc hs
    have := h.1
    gcongr
  have hd : ∀ᶠ s in lowerEnd I, DifferentiableAt ℝ F s ∧ 0 ≤ deriv F s := by
    filter_upwards [h] with s hs
    obtain ⟨t, d, ht, hd, hge⟩ := hs.2
    have hf := (((ht.const_mul a).add ((hasDerivAt_id' s).const_mul b)).exp.mul hd)
    refine ⟨hf.differentiableAt, ?_⟩
    change HasDerivAt F _ s at hf
    rw [hf.deriv]
    rwa [mul_assoc, ← mul_add, mul_one, mul_nonneg_iff_of_pos_left (Real.exp_pos _)]
  obtain ⟨s, hs, hd⟩ := (eventually_lowerEnd hn).mp hd
  have := lowerEnd_neBot hn
  obtain ⟨t, ht, hts, hlt⟩ := ((lowerEnd_mem I).and
    ((lowerEnd_ge hs).and (hlim.eventually (eventually_gt_atTop (F s))))).exists
  have hm : MonotoneOn F (I ∩ Iic s) := by
    refine monotoneOn_of_deriv_nonneg (hI.convex.inter (convex_Iic _))
      (fun z hz => (hd z hz.1 hz.2).1.continuousAt.continuousWithinAt) ?_ ?_
    · intro z hz
      exact (hd z (interior_subset hz).1 (interior_subset hz).2).1.differentiableWithinAt
    · exact fun z hz => (hd z (interior_subset hz).1 (interior_subset hz).2).2
  exact (hm ⟨ht, hts⟩ ⟨hs, mem_Iic.mpr le_rfl⟩ hts).not_gt hlt

lemma speed_bounds {x : V 4} (hg : ContinuousAt g x) (hs : ∀ᶠ y in 𝓝 x, Sliced (g y)) :
    ∃ (e : V 4) (K : ℝ), 0 < K ∧ ∀ᶠ y in 𝓝 x, ∀ v, (Cone.ofSlice (g y)).causal v →
      ‖v‖ ≤ K * v 0 ∧ ‖v‖ ≤ K * (- bil (g y) e v) := by
  have hx := hs.self_of_nhds
  obtain ⟨K, hK, hb⟩ := hx.temporal.eventually_speed
  have hc := hg.tendsto.cone_ofSlice hx (hs.mono fun _ h => h.isSymm)
  let t : V 4 := Pi.single 0 1
  let e := (g x)⁻¹ *ᵥ (-t)
  have he : Tendsto (fun y => -((g y)ᵀ *ᵥ e)) (𝓝 x) (𝓝 t) := by
    have ht : -((g x)ᵀ *ᵥ e) = t := by
      rw [hx.isSymm.eq, mulVec_inv_mulVec₀ hx.det_ne, neg_neg]
    rw [← ht]
    exact (hg.tendsto.matrix_transpose.matrix_mulVec tendsto_const_nhds).neg
  refine ⟨e, K, hK, ?_⟩
  filter_upwards [(hc.prodMk_nhds tendsto_const_nhds).eventually hb,
    (hc.prodMk_nhds he).eventually hb] with y ht he v hv
  constructor
  · simpa using ht v hv
  · simpa only [Matrix.mulVec_transpose, neg_dotProduct, ← Matrix.dotProduct_mulVec, bil]
      using he v hv

lemma derivative_bounds {x : V 4} (hg : ContDiffAt ℝ 1 g x)
    (hΩ : ContDiffAt ℝ 1 Ω x) (e : V 4) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, ‖fderiv ℝ Ω y‖ ≤ C ∧
      -(fderiv ℝ Ω y e * m) ≤ C ∧ 8 * ‖fderiv ℝ g y e‖ ≤ C := by
  let c y := max ‖fderiv ℝ Ω y‖ (max (-(fderiv ℝ Ω y e * m)) (8 * ‖fderiv ℝ g y e‖))
  obtain ⟨C, hC⟩ := exists_gt (c x)
  have hc : ContinuousAt c x := by
    have hr := hΩ.continuousAt_fderiv one_ne_zero
    exact hr.norm.max (((hr.clm_apply continuousAt_const).mul continuousAt_const).neg.max
      (continuousAt_const.mul ((hg.continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const).norm))
  refine ⟨C, le_trans (le_max_of_le_left (norm_nonneg _)) hC.le,
    (hc.eventually (ge_mem_nhds hC)).mono fun y hy => ?_⟩
  simpa only [c, max_le_iff] using (show c y ≤ C from hy)

lemma pastComplete_conformal [CurvatureAPI] [PathTheory] [LimitAPI] [GeoAPI]
    {k : Lor (flat 4)} {U : Set (V 4)} (hk : k.Regular 2 U)
    (hpos : ∀ y ∈ U, 0 < Ω y)
    (hconf : ∀ y ∈ U, ∀ u v, bil (g y) u v = (Ω y) ^ 2 * bil (k.mat y) u v)
    (hcausal : ∀ y ∈ U, ∀ v, k.causal y v → (Cone.ofSlice (g y)).causal v)
    (hend : ∀ p, k.Line U p → ∃ x : V 4, Tendsto p atBot (𝓝 x) ∧ Ω x = 0 ∧
      ContDiffAt ℝ 1 Ω x ∧ ContDiffAt ℝ 1 g x ∧ ∀ᶠ y in 𝓝 x, Sliced (g y)) :
    k.PastComplete U := by
  intro p hp hc
  by_cases hv : p.vec = 0
  · cases p with | mk x v =>
    change v = 0 at hv
    subst v
    exact fun t _ => k.lives_zero_vec hp t
  obtain ⟨f, hf, _, hrng, _, hm⟩ := hk.line_pos hp hc hv
  obtain ⟨x, hx, hx0, hΩ, hg, hs⟩ := hend _ hf
  let z : ℝ → V 4 := k.pos U p
  let v s := (k.flow U p s).vec
  let I := k.life U p
  have hz : Tendsto z (lowerEnd I) (𝓝 x) := by
    unfold I
    rw [← hrng, ← image_univ, lowerEnd_image (hm.monotone.monotoneOn _),
      lowerEnd_univ, tendsto_map'_iff]
    exact hx
  have hr : Tendsto (Ω ∘ z) (lowerEnd I) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, (lowerEnd_mem I).mono fun _ h =>
      hpos _ (Lives.pos_mem h)⟩
    rw [← hx0]
    exact hΩ.continuousAt.tendsto.comp hz
  have h0 : (0 : ℝ) ∈ I := hk.lives_zero hp
  have hI : I.OrdConnected := k.life_ordConnected _ _
  suffices hu : ¬ BddBelow I by
    intro t ht
    obtain ⟨s, hs, hst⟩ := not_bddBelow_iff.mp hu t
    exact hI.out hs h0 ⟨hst.le, ht⟩

  obtain ⟨e, K, hK, hs⟩ := speed_bounds hg.continuousAt hs
  obtain ⟨C, hC, hd⟩ := derivative_bounds hg hΩ e (k.normSq p)
  let E s := - bil (k.mat (z s)) e (v s)
  refine gronwall_past (a := C * K ^ 2) (b := C + C * K) hI ⟨_, h0⟩
    (fun s => E s + (Ω (z s))⁻¹) (by positivity) (by positivity)
    (tendsto_pi_nhds.mp hz 0) hr ?_
  filter_upwards [lowerEnd_mem I, hz.eventually hs, hz.eventually hd,
    hz.eventually (hg.eventually (by decide)), hz.eventually (hΩ.eventually (by decide))]
      with s hs hb hd hg hΩ
  change k.Lives U p s at hs
  have hu : z s ∈ U := hs.pos_mem
  have hpos := hpos _ hu
  obtain ⟨hs₁, hs₂⟩ := hb _ (hcausal _ hu (v s) (hs.isCausal hk hc))
  rw [hconf _ hu, ← mul_neg] at hs₂
  obtain ⟨hE, hine⟩ := energy_bound hK hpos hs₁ hs₂ hd.1 hd.2.1 hd.2.2

  obtain ⟨hz', hv'⟩ := (k.geoOn_flat_iff.mp (hk.geoOn_flow p)) s hs
  have hz' : HasDerivAt z (v s) s := hz'.hasDerivAt (hs.eventually_time hk)
  have hG := (hk.of_le (show 1 ≤ _ by decide)).isMetricAt_flat hu
  have he' := deriv_energy hG (differentiableAt_const e) hz'
    (hv'.hasDerivAt (hs.eventually_time hk))
  have dr := hΩ.differentiableAt one_ne_zero
  rw [conformal_deform hG (hg.differentiableAt one_ne_zero) dr hpos.ne'
    ((hk.isOpen.eventually_mem hu).mono hconf),
    show bil (k.mat (z s)) (v s) (v s) = k.normSq p from hs.normSq_flow hk] at he'
  exact ⟨le_add_of_nonneg_left hE, _, _, hasDerivAt_pi.mp hz' 0,
    he'.add ((deriv_comp dr hz' rfl).inv hpos.ne'), hine⟩

/-- If a Cauchy set in the target is hit, so is its whole past,
given past completeness in the source. -/
lemma LocalIso.covers_past [GeoAPI] [PathTheory] [LimitAPI]
    {M N : Mfd 4} {g : Lor M} {h : Lor N} {U : Set M} {W S : Set N} {f : M → N}
    (hf : g.LocalIso h 1 U W f) (hg : g.Regular 2 U) (hh : h.Regular 2 W)
    (hpc : g.PastComplete U) (hs : h.Cauchy W S) (hsu : S ⊆ f '' U) :
    h.past W S ⊆ f '' U := by
  intro y hy
  have hy' := hh.good _ (past_subset hy)
  obtain ⟨v, hv⟩ := hy'.exists_time
  let p : Tangent N := ⟨y, v⟩
  have hc : h.IsCausal p := hy'.causal_of_time hv
  obtain ⟨t, ht, hl, hm⟩ := hs.exists_pos_mem_of_past hh hy hc (hy'.ne_zero hv)
  obtain ⟨x, hx, he⟩ := hsu hm
  let q : Tangent M := ⟨x, (jac M N f x)⁻¹ *ᵥ (h.flow W p t).vec⟩
  have he' : tangentMap M N f q = h.flow W p t :=
    Tangent.ext he (mulVec_inv_mulVec₀ (hf.det x hx) _)
  have hc' : h.IsCausal (tangentMap M N f q) := he' ▸ hl.isCausal hh hc
  have hl' : g.Lives U q (-t) :=
    hpc q hx ((hf.causal_iff hx).mp hc') (neg_nonpos.mpr ht)
  refine ⟨_, hl'.pos_mem, ?_⟩
  rw [hf.map_pos hg hh hl', he', pos, hl.flow_back hh]

end Lor
end

namespace News.Collar

open NP _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt
sb_fix_matrix

/-! ## Cap

The physical region `X.body` runs from the past boundary scri to the
future wall F = −w. Adding those two gives the cap K. Its slice is F=0.
-/

public structure Cap (X : Collar) (f : News) (K : Set (V 4)) (F : V 4 → ℝ)
    (σ : V 3 → V 4) (w : ℝ) : Prop extends X.Valid f where
  lower : scri ⊆ K
  body_sub : X.body ⊆ K
  compact : ∀ b : ℝ, b < topTime → IsCompact (K ∩ {z | z 0 ≤ b})
  cont : ContinuousOn X.g K
  sliced_cap : ∀ x ∈ K, Sliced (X.g x)

  wall : 0 < w
  cdF : ∀ x ∈ K, ContDiffAt ℝ 1 F x
  before : ∀ x ∈ X.body, -w < F x
  F_pos : ∀ x ∈ scri, 0 < F x
  boundary : ∀ x ∈ K, -w < F x → x ∈ scri ∨ x ∈ X.body
  temporal : ∀ x ∈ K, F x ≤ 0 → ∀ v,
    (Cone.ofSlice (X.g x)).causal v → v ≠ 0 → fderiv ℝ F x v < 0

  end_barrier : ∃ (B : V 4 → ℝ) (u : ℝ), u < topTime ∧
    (∀ x ∈ X.body, u < x 0 → 0 < B x ∧ X.lor.TemporalAt B x) ∧
    (∀ ε > 0, ∃ v : ℝ, v < topTime ∧ ∀ x ∈ X.body, v < x 0 → B x < ε)

  surface : range σ = K ∩ {x | F x = 0}
  cd : ContDiff ℝ ∞ σ
  embedding : Topology.IsEmbedding σ
  rank : ∀ x, Function.Injective (fderiv ℝ σ x)

namespace Cap

def unphysical (X : Collar) := Lor.ofSlice X.g

variable {X : Collar} {f : News} {K : Set (V 4)} {F : V 4 → ℝ} {σ : V 3 → V 4} {w : ℝ}
  (h : X.Cap f K F σ w) {x y : V 4} {p : ℝ → V 4}

include h

lemma good : (unphysical X).GoodOn K :=
  Lor.goodOn_ofSlice h.sliced_cap h.cont

lemma causalOn {I : Set ℝ} (hp : X.lor.CausalOn p I) (m : MapsTo p I X.body) :
    (unphysical X).CausalOn p I :=
  hp.change fun _ ht _ => (h.causal_iff (m ht) _).mp

lemma causal (hc : X.lor.Causal X.body x y) :
    (unphysical X).Causal K x y := by
  obtain ⟨q, hq, m, rfl, rfl⟩ := hc
  exact ⟨q, h.causalOn hq m, m.mono_right h.body_sub, rfl, rfl⟩

variable [Lor.PathTheory]

lemma crosses (hc : (unphysical X).Causal K x y) :
    F x ≤ 0 → x = y ∨ F y < F x := by
  refine hc.of_local (fun x y => F x ≤ 0 → x = y ∨ F y < F x) ?_ ?_
  · intro a b c h₁ h₂ ha
    rcases h₁ ha with rfl | hl
    · exact h₂ ha
    rcases h₂ (hl.le.trans ha) with rfl | h'
    · exact .inr hl
    exact .inr (h'.trans hl)
  · intro z hz
    have cd := h.cdF _ hz
    rcases lt_or_ge 0 (F z) with hl | hl
    · exact ⟨_, cd.continuousAt (lt_mem_nhds hl),
        fun _ _ c ha => (ha.not_gt c.left_mem.2).elim⟩
    have ht : (unphysical X).TemporalAt (-F) z := by
      refine ⟨(cdAt_iff_contDiffAt (SmoothBranching.flat 4) line).mpr cd.neg, fun v hv hn => ?_⟩
      rw [jac_mulVec]
      change 0 < fderiv ℝ (-F) z v
      rw [fderiv_neg, neg_apply, neg_pos]
      exact h.temporal _ hz hl v hv hn
    obtain ⟨W, hw, hW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (ht.eventually h.good hz)
    refine ⟨_, hw, fun a b c _ => or_iff_not_imp_left.mpr fun hne => neg_lt_neg_iff.mp
      (c.temporal_lt (h.good.mono inter_subset_left)
        (show (unphysical X).TemporalOn (-F) _ from fun _ h => hW ⟨h.2, h.1⟩) hne)⟩

omit [Lor.PathTheory] in
lemma strong [Lor.LimitAPI] : (unphysical X).StronglyCausal K :=
  (Lor.temporalOn_ofSlice h.sliced_cap).stronglyCausal h.good

variable [Lor.LimitAPI]

/-- A causal past ray in the body with no allowed endpoint must
converge to scri: it has an endpoint in the cap by temporal compactness,
and this cannot be at the future wall. -/
lemma past_endpoint {a : ℝ} (hp : X.lor.CausalOn p (Iic a))
    (m : MapsTo p (Iic a) X.body)
    (hn : ∀ x ∈ X.body, ¬ Tendsto p atBot (𝓝 x)) :
    ∃ x ∈ scri, Tendsto p atBot (𝓝 x) := by
  have ma := m self_mem_Iic
  have mk := m.mono_right h.body_sub
  have hk := h.causalOn hp m
  have hlim := h.strong.tendsto_lower hk ordConnected_Iic mk
    (h.compact _ ma.2.2) inter_subset_left
  have ha : ∀ᶠ t in lowerEnd (Iic a), p t ∈ K ∩ {z | z 0 ≤ p a 0} := by
    filter_upwards [lowerEnd_mem _] with t ht
    exact ⟨mk ht, (hp.causal_of_le m ht Icc_subset_Iic_self).temporal_le h.temporal_time⟩
  have := lowerEnd_neBot (show (Iic a).Nonempty from nonempty_Iic)
  obtain ⟨x, hx, ht⟩ := hlim ha.frequently
  have hc := hk.causal_lower ordConnected_Iic mk self_mem_Iic ht hx.1
  rw [lowerEnd_Iic] at ht
  refine ⟨x, (h.boundary _ hx.1 ?_).resolve_right (fun hx => hn _ hx ht), ht⟩
  by_contra! hle
  have hl := hle.trans_lt (h.before _ ma)
  rcases h.crosses hc (hle.trans (neg_nonpos.mpr h.wall.le)) with rfl | h'
  · exact lt_irrefl _ hl
  · exact hl.not_ge h'.le

lemma past_line (hp : X.lor.Line X.body p) :
    ∃ x ∈ scri, Tendsto p atBot (𝓝 x) :=
  h.past_endpoint (a := 0) (hp.causalOn.mono (subset_univ _))
    (fun _ _ => hp.mem _) hp.past

omit h [Lor.PathTheory] [Lor.LimitAPI] in
lemma positive_temporal (hp : X.lor.Line X.body p) {L : V 4 → ℝ}
    (hL : ∀ᶠ t in atTop, 0 < L (p t) ∧ X.lor.TemporalAt L (p t)) :
    ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ L (p t) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 hL
  refine ⟨_, (ha a le_rfl).1, ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  have hc := hp.causalOn.mono (subset_univ (Ici a))
  have m : MapsTo p (Ici a) {x | X.lor.TemporalAt L x} := fun _ hu => (ha _ hu).2
  exact (hc.causal_of_le m ht Icc_subset_Ici_self).temporal_le (fun _ hx => hx)

omit [Lor.PathTheory] [Lor.LimitAPI] in
lemma bounded_future (hp : X.lor.Line X.body p) :
    ∃ b < topTime, ∃ᶠ t in atTop, p t 0 ≤ b := by
  obtain ⟨B, u, hu, hb, hb'⟩ := h.end_barrier
  by_contra! he
  have hl : ∀ b < topTime, ∀ᶠ t in atTop, b < p t 0 := fun b h => by
    simpa using he b h
  obtain ⟨ε, hε, hlow⟩ := positive_temporal hp
    ((hl u hu).mono fun t ht => hb _ (hp.mem t) ht)
  obtain ⟨v, hv, hv'⟩ := hb' ε hε
  obtain ⟨t, ht, ht'⟩ := (hlow.and (hl v hv)).exists
  exact ht.not_gt (hv' _ (hp.mem t) ht')

omit [Lor.PathTheory] [Lor.LimitAPI] in
lemma not_future_scri (hp : X.lor.Line X.body p) (hx : x ∈ scri)
    (ht : Tendsto p atTop (𝓝 x)) : False := by
  obtain ⟨L, hb⟩ := (h.barrier_geometry h.isOpen h.sub (Subset.refl _)).exists_barrier
  have h0 : Tendsto (fun t => L (p t)) atTop (𝓝 0) := by
    rw [← hb.zero _ hx]
    exact (hb.cd _ hx.2).continuousAt.tendsto.comp ht
  obtain ⟨ε, hε, hl⟩ := positive_temporal hp
    ((h0.eventually (ge_mem_nhds (show (0:ℝ) < 2 by norm_num))).mono fun t ht =>
      ⟨hb.pos _ (hp.mem t).2, h.temporalAt (hp.mem t)
        ((hb.cd _ (hp.mem t).2.2).of_le (by simp)) (hb.time _ (hp.mem t).2 ht)⟩)
  exact hε.not_ge (ge_of_tendsto h0 hl)

omit [Lor.PathTheory] in
lemma future_line (hp : X.lor.Line X.body p) :
    ∃ x ∈ K, Tendsto p atTop (𝓝 x) ∧ F x < 0 := by
  obtain ⟨b, hb, hf⟩ := h.bounded_future hp
  have m : MapsTo p univ X.body := fun _ _ => hp.mem _
  have hlim := h.strong.tendsto_upper (h.causalOn hp.causalOn m)
    ordConnected_univ (m.mono_right h.body_sub) (h.compact b hb) inter_subset_left
  rw [upperEnd_univ] at hlim
  obtain ⟨x, hx, ht⟩ := hlim (hf.mono fun _ he => ⟨h.body_sub (hp.mem _), he⟩)
  refine ⟨x, hx.1, ht, ?_⟩
  by_contra! he
  rcases h.boundary _ hx.1 ((neg_neg_of_pos h.wall).trans_le he) with hx | hx
  · exact h.not_future_scri hp hx ht
  · exact hp.future _ hx ht

lemma cauchy : X.lor.Cauchy X.body (range σ) := by
  rw [h.surface]
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, he⟩
    change F x = 0 at he
    exact (h.boundary _ hx (he.symm ▸ neg_neg_of_pos h.wall)).resolve_left
      fun h' => (h.F_pos _ h').ne' he
  · rintro a ⟨-, ha⟩ b ⟨-, hb⟩ x h₁ h₂
    change F a = 0 at ha
    change F b = 0 at hb
    rcases h.crosses (h.causal h₁) ha.le with h | hl
    · exact h
    rw [ha] at hl
    rcases h.crosses (h.causal h₂) hl.le with rfl | hl'
    · exact (hl.ne hb).elim
    exact ((hl'.trans hl).ne hb).elim
  · intro p hp
    obtain ⟨x, hx, ht⟩ := h.past_line hp
    obtain ⟨y, hy, ht', hl⟩ := h.future_line hp
    obtain ⟨a, ha⟩ := (ht.eventually ((h.cdF _ (h.lower hx)).continuousAt.eventually
      (le_mem_nhds (h.F_pos _ hx)))).exists
    obtain ⟨b, hb⟩ := (ht'.eventually ((h.cdF _ hy).continuousAt.eventually
      (ge_mem_nhds hl))).exists
    have hc : Continuous (F ∘ p) := continuous_iff_continuousAt.mpr fun t =>
      (h.cdF _ (h.body_sub (hp.mem t))).continuousAt.comp hp.continuous.continuousAt
    obtain ⟨t, _, he⟩ := isPreconnected_univ.intermediate_value (mem_univ b) (mem_univ a)
      hc.continuousOn (a := b) (show 0 ∈ _ from ⟨hb, ha⟩)
    exact ⟨t, h.body_sub (hp.mem t), he⟩

omit h [Lor.PathTheory] [Lor.LimitAPI] in
public lemma spacelike_level {g : Lor (SmoothBranching.flat 4)} (z : V 3)
    (hg : (g.cone (σ z)).Good)
    (cd : DifferentiableAt ℝ σ z) (rank : Function.Injective (fderiv ℝ σ z))
    (cdF : DifferentiableAt ℝ F (σ z)) (he : ∀ᶠ y in 𝓝 z, F (σ y) = 0)
    (ht : ∀ v, g.causal (σ z) v → v ≠ 0 → fderiv ℝ F (σ z) v ≠ 0) :
    ((g.data σ).h z).PosDef := by
  change (pull (g.cone (σ z)).g (jac (SmoothBranching.flat 3) (SmoothBranching.flat 4) σ z)).PosDef
  refine posDef_iff_bil.mpr ⟨hg.isSymm.pull _, fun v hv => ?_⟩
  rw [bil_pull, jac_mulVec]
  let u := fderiv ℝ σ z v
  change 0 < bil _ u u
  have hu : u ≠ 0 := (map_ne_zero_iff _ rank).mpr hv
  have hz : fderiv ℝ F (σ z) u = 0 := by
    have he : F ∘ σ =ᶠ[𝓝 z] fun _ => 0 := he
    have hd := he.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ cdF cd, fderiv_fun_const] at hd
    exact DFunLike.congr_fun hd v
  by_contra! hn
  rcases hg.causal_or_neg hn with hc | hc
  · exact ht _ hc hu hz
  · exact ht _ hc (neg_ne_zero.mpr hu) (by rw [map_neg, hz, neg_zero])

public lemma dev : X.lor.Dev X.body σ where
  toRicciFlat := h.ricciFlat_lor
  connected := h.cauchy.isConnected h.regular_lor.toGoodOn h.open_body
    (isConnected_range h.cd.continuous)
  cd := (cdOn_iff_contDiffOn (SmoothBranching.flat 3) (SmoothBranching.flat 4)).mpr h.cd.contDiffOn
  embedding := h.embedding
  cauchy := h.cauchy
  spacelike z := by
    have hm := h.cauchy.subset (mem_range_self z)
    have hk := h.body_sub hm
    have he (y) : F (σ y) = 0 :=
      (show σ y ∈ K ∩ _ from h.surface ▸ mem_range_self y).2
    exact spacelike_level z (h.regular_lor.good _ hm)
      ((h.cd.differentiable (by simp)) z) (h.rank z)
      ((h.cdF _ hk).differentiableAt one_ne_zero) (Eventually.of_forall he)
      fun v hv hn => (h.temporal _ hk (he z).le v ((h.causal_iff hm _).mp hv) hn).ne

lemma near_past (hx : x ∈ scri) :
    ∀ᶠ z in 𝓝 x, z ∈ X.body → z ∈ X.lor.past X.body (range σ) := by
  filter_upwards [((h.cdF _ (h.lower hx)).continuousAt).eventually
    (lt_mem_nhds (h.F_pos _ hx))] with z hz hm
  rcases h.cauchy.past_or_future h.dev.toGoodOn h.open_body hm with hp | ⟨y, hy, hc⟩
  · exact hp
  · rw [h.surface] at hy
    have h0 : F y = 0 := hy.2
    rcases h.crosses (h.causal hc) h0.le with rfl | hl
    · exact False.elim ((show 0 < F y from hz).ne' h0)
    · exact False.elim ((hl.trans_le h0.le).not_gt hz)

variable [Lor.GeoAPI] [CurvatureAPI]

lemma complete : X.lor.PastComplete X.body := by
  refine Lor.pastComplete_conformal (g := X.g) h.regular_lor.two h.positive ?_
    (fun _ hx v => (h.causal_iff hx v).mp) ?_
  · intro z hz u v
    change _ = _ * bil ((_ : ℝ) • X.g z) u v
    rw [smul_bil]
    field_simp [(h.positive _ hz).ne']
  · intro p hp
    obtain ⟨x, hx, ht⟩ := h.past_line hp
    have hu := h.isOpen.mem_nhds (h.sub hx)
    exact ⟨x, ht, h.zero _ hx, (h.cdΩ.contDiffAt hu).of_le (by simp),
      (h.cdG.contDiffAt hu).of_le (by simp), eventually_of_mem hu h.sliced⟩

lemma retarded_mg {N : Mfd 4} {g : Lor N} {M : Set N} {σ' : V 3 → N}
    (hg : g.MG M σ') (hd : g.data σ' = X.lor.data σ) :
    ∃ e, Retarded g M X e f := by
  obtain ⟨e, he, rfl⟩ := hg.terminal40 (h.dev.of_le (by decide)) hd.symm
  have he₁ := he.of_le (show 1 ≤ _ by decide)
  have cov := he₁.covers_past h.regular_lor.two hg.toRegular.two h.complete hg.cauchy
    (range_comp e σ ▸ image_mono h.cauchy.subset)

  have : Nonempty (SmoothBranching.flat 4).carrier := ⟨(0 : V 4)⟩
  let j := Function.invFunOn e X.body
  refine ⟨e, hg.toVacuum, h.toValid, he₁.upgrade (by decide)
    h.regular_lor hg.toRegular, ?_, ?_⟩
  · -- Separation: a putative limit is itself in the covered past.
    intro x hx y hy hcl
    obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hcl
    choose z hz eq using hp
    rw [← funext eq] at ht
    have hx' : Tendsto z atTop (𝓝 x) := ht.fst_nhds
    have hy' : Tendsto (e ∘ z) atTop (𝓝 y) := ht.snd_nhds
    have hp' : y ∈ g.past M (range (e ∘ σ)) := by
      have eq := hg.cauchy.past_eq_diff hg.toGoodOn hg.isOpen
      rw [eq]
      refine ⟨hy, (hg.isOpen_chronFuture hg.isOpen).isClosed_compl.mem_of_tendsto hy' ?_⟩
      filter_upwards [hx'.eventually (h.near_past hx)] with n hn
      obtain ⟨_, ⟨a, rfl⟩, hc⟩ := hn (hz n)
      exact (eq ▸ (show e (z n) ∈ g.past M (range (e ∘ σ)) from
        ⟨_, mem_range_self a, he.map_causal hc⟩)).2
    have hjy : Tendsto z atTop (𝓝 (j y)) :=
      ((he.invFunOn.continuousAt (cov hp')).tendsto.comp hy').congr
        (fun n => he.injOn.leftInvOn_invFunOn (hz n))
    have hx'' : x ∈ X.body := (tendsto_nhds_unique hjy hx') ▸ he.invFunOn.mapsTo (cov hp')
    exact hx''.2.1.ne hx.1
  · -- Past tail lifts by coverage.
    intro p hp
    obtain ⟨a, ha⟩ := hg.cauchy.meets hp
    have m : MapsTo p (Iic a) (e '' X.body) :=
      fun _ ht => cov ⟨_, ha, hp.causal ht⟩
    let z : ℝ → V 4 := j ∘ p
    have hz : ∀ᶠ t in atBot, z t ∈ X.body ∧ e (z t) = p t :=
      (eventually_le_atBot a).mono fun t ht => Function.invFunOn_pos (m ht)
    have hn : ∀ x ∈ X.body, ¬ Tendsto z atBot (𝓝 x) := fun x hx ht =>
      hp.past _ (he.mapsTo hx)
        (((he.continuousAt hx).tendsto.comp ht).congr' (hz.mono fun _ h => h.2))
    obtain ⟨x, hx, ht⟩ := h.past_endpoint
      (he.invFunOn.map_causalOn m (hp.causalOn.mono (subset_univ _)))
      (he.invFunOn.mapsTo.comp m) hn
    exact ⟨x, hx, z, ht, hz⟩

/-- The maximal development of the slice data is a universal retarded solution. -/
public theorem retarded [UAPI] [Cau.CBG40]
    {N : Mfd 4} {g : Lor N} {M : Set N} {σ' : V 3 → N}
    (hg : g.MG M σ') (hd : g.data σ' = X.lor.data σ) :
    g.Retarded M f := by
  obtain ⟨e, he⟩ := h.retarded_mg hg hd
  exact ⟨X, e, he.universal hg, UAPI.early h.toValid⟩

end Cap
end News.Collar

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
