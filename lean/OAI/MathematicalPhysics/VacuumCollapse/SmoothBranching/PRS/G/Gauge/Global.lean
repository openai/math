module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Step
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Through
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Tools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManGlueGerms
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology

/-!
# From local to global coordinates

We prove `GlobalAPI`, part of returning the construction to the cylinder
gauge of PRS VI.A.1. At this point our local coordinates (`L`) go to the
desired half diamond and have all the fitting properties.

Like the end of the proof of *Matching the defining scale* in PRS V.E.5,
we use the one-sheeted covering argument. Unlike there, we work right on
the closed diamond (omitting spatial infinity). Also we make no assumption
of working perturbatively. To see openness right up to the boundary we
will use a connectedness argument on the inside.

Paths through the file:

* Three ingredients at the top are applied at `Input.local_props`, `Input.bij`,
  `Input.atlas` respectively in logical order:
  * `opens_of_core`: For a through-boundary local diffeo to target D with a
    dense convex core, if the closed source domain has a
    dense interior set exactly the preimage of the core, we already
    have local openness onto D (even at vertex, face etc.).
  * `bijOn_of_unique`: propagate the statement “exactly one preimage”. We'll
    use uniqueness at the image of the vertex. For properness use compact
    truncations and escape toward spatial infinity.
  * `glue_inverse`: through-boundary inversion for the parameter family.
    We use gluing of germ representatives for this step.
* Now that we have both directions (`Atlas`), check remaining inverse
  properties at `Atlas.tail`. In particular, common chart germs on the
  source tail give common inverse germs in the far end of the target.
* `Fill` builds Cartesian coordinates on the open diamond: respecting time
  slices, agreeing on the seam as prescribed via the above diffeomorphisms,
  equal to identity near the origin. This is just one chart to use for all
  family members.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Global

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix RealArith

open _root_.Filter _root_.Set TopologicalSpace
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Topological ingredients -/

section

variable {Y : Type*} [TopologicalSpace Y]

lemma each_of_locally_constant {D : Set Y} (conn : IsPreconnected D)
    (P : Y → Prop) (some : ∃ y ∈ D, P y)
    (yes : ∀ y ∈ D, P y → ∀ᶠ z in 𝓝[D] y, P z)
    (no : ∀ y ∈ D, ¬ P y → ∀ᶠ z in 𝓝[D] y, ¬ P z) :
    ∀ y ∈ D, P y := by
  obtain ⟨x, hx, hxP⟩ := some
  intro y hy
  refine (conn.induction₂ (fun a b => P a ↔ P b) ?_ (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hx hy).mp hxP
  intro z hz
  by_cases e : P z
  · exact (yes z hz e).mono fun _ h => iff_of_true e h
  · exact (no z hz e).mono fun _ h => iff_of_false e h

end

/-! ### Local openness -/

section

variable {X Y : Type*} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Metric

/-- Openness on the entire target, from a dense convex core. The inverse of
a core point which lands in `Z` always lies in the interior. So in a small
ball around `f x` in a through-boundary chart, the condition that the local
inverse lands in `Z` is closed, and both open and closed when restricted to
the core. -/
theorem opens_of_core {Z : Set X} {D C : Set Y} {x : X}
    (f : OpenPartialHomeomorph X Y) (hx : x ∈ f.source)
    (core : Convex ℝ C) (dense : D ⊆ closure C)
    (closed : IsClosed Z)
    (touches : x ∈ closure (Z ∩ f ⁻¹' C))
    (inner : ∀ p ∈ Z, f p ∈ C → Z ∈ 𝓝 p)
    {U : Set X} (hU : U ∈ 𝓝 x) :
    f '' (U ∩ Z) ∈ 𝓝[D] (f x) := by
  have hu : f.symm ⁻¹' U ∈ 𝓝 (f x) :=
    (f.continuousAt_symm (f.map_source hx)).preimage_mem_nhds (by rwa [f.left_inv hx])
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (f.open_target.mem_nhds (f.map_source hx)) hu)
  have mem : ball (f x) r ∈ 𝓝 (f x) := ball_mem_nhds _ hr
  have no {y} (hy : y ∈ ball (f x) r) (hz : f.symm y ∉ Z) :
      ∀ᶠ w in 𝓝 y, f.symm w ∉ Z :=
    (f.continuousAt_symm (sub hy).1).eventually (closed.isOpen_compl.eventually_mem hz)
  have land : ∀ y ∈ ball (f x) r ∩ C, f.symm y ∈ Z := by
    apply each_of_locally_constant ((convex_ball ..).inter core).isPreconnected
    · obtain ⟨p, ⟨hs, hb⟩, hz, hc⟩ := mem_closure_iff_nhds.mp touches _
        (inter_mem (f.open_source.mem_nhds hx) ((f.continuousAt hx).preimage_mem_nhds mem))
      exact ⟨f p, ⟨hb, hc⟩, by rwa [f.left_inv hs]⟩
    · rintro y ⟨hy, hc⟩ hz
      exact nhdsWithin_le_nhds ((f.continuousAt_symm (sub hy).1).preimage_mem_nhds
        (inner _ hz (by rwa [f.right_inv (sub hy).1])))
    · exact fun _ hy hz => (no hy.1 hz).filter_mono nhdsWithin_le_nhds
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨_, mem, ?_⟩
  rintro y ⟨hy, hd⟩
  refine ⟨f.symm y, ⟨(sub hy).2, ?_⟩, f.right_inv (sub hy).1⟩
  by_contra hz
  obtain ⟨w, ⟨hb, hw⟩, hc⟩ := mem_closure_iff_nhds.mp (dense hd) _
    (inter_mem (isOpen_ball.mem_nhds hy) (no hy hz))
  exact hw (land _ ⟨hb, hc⟩)

end

/-! ### One-sheeted covering -/

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Global bijectivity by propagating uniqueness. `upper` says that at each
target point, every neighborhood of its fiber also contains the nearby fibers. -/
theorem bijOn_of_unique [T2Space X] {Z : Set X} {D : Set Y} {f : X → Y}
    (conn : IsPreconnected D) (maps : MapsTo f Z D)
    (opens : ∀ x ∈ Z, ∀ U ∈ 𝓝 x, f '' (U ∩ Z) ∈ 𝓝[D] (f x))
    (upper : ∀ y ∈ D, ∀ U, (∀ x ∈ Z, f x = y → U ∈ 𝓝 x) →
      ∀ᶠ z in 𝓝[D] y, ∀ x ∈ Z, f x = z → x ∈ U)
    (local_inj : ∀ x ∈ Z, ∃ U ∈ 𝓝 x, InjOn f U)
    (one : ∃ y ∈ D, ∃! x, x ∈ Z ∧ f x = y) :
    BijOn f Z D := by
  suffices all : ∀ y ∈ D, ∃! x, x ∈ Z ∧ f x = y from
    ⟨maps, fun _ hx _ hz e => (all _ (maps hz)).unique ⟨hx, e⟩ ⟨hz, rfl⟩,
      fun y hy => (all y hy).exists⟩
  apply each_of_locally_constant conn _ one
  · rintro _ hy ⟨x, ⟨hx, rfl⟩, hu⟩
    obtain ⟨U, hU, iU⟩ := local_inj x hx
    have a := upper _ hy U (fun x' hz e => (hu x' ⟨hz, e⟩).symm ▸ hU)
    filter_upwards [a, opens x hx U hU] with y hy h
    obtain ⟨z, ⟨hz, hz'⟩, rfl⟩ := h
    exact ⟨z, ⟨hz', rfl⟩, fun p hp => iU (hy p hp.1 hp.2) hz hp.2⟩
  · intro y hy hn
    by_cases e : ∃ x ∈ Z, f x = y
    · obtain ⟨x, hx, rfl⟩ := e
      obtain ⟨v, hv, ev, ne⟩ : ∃ v ∈ Z, f v = f x ∧ v ≠ x := by
        by_contra! he
        exact hn ⟨x, ⟨hx, rfl⟩, fun v h => he v h.1 h.2⟩
      obtain ⟨U, V, hU, hV, hxU, hvV, d⟩ := t2_separation ne.symm
      have a := opens v hv V (hV.mem_nhds hvV)
      rw [ev] at a
      filter_upwards [opens x hx U (hU.mem_nhds hxU), a] with y hx hv h
      obtain ⟨u, ⟨hu, hu'⟩, eu⟩ := hx
      obtain ⟨v, ⟨hv, hv'⟩, ev⟩ := hv
      exact disjoint_left.mp d hu ((h.unique ⟨hv', ev⟩ ⟨hu', eu⟩) ▸ hv)
    · filter_upwards [upper _ hy ∅ (fun x hx h => (e ⟨x, hx, h⟩).elim)] with y h u
      obtain ⟨x, hx, e⟩ := u.exists
      exact h x hx e

end

/-! ### Gluing the through-boundary inverse -/

section Inverse

variable {X : Type} [TopologicalSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : X → E → E} {x : X} {p : E}

lemma map_through (tf : Through f x p) (jf : (fderiv ℝ (f x) p).IsInvertible) :
    map (fun z => (z.1, f z.1 z.2)) (𝓝 (x, p)) = 𝓝 (x, f x p) := by
  rw [nhds_prod_eq, nhds_prod_eq]
  exact tf.tends.map_eq (by simp) jf

lemma inverse_through (tf : Through f x p) (jf : (fderiv ℝ (f x) p).IsInvertible)
    {g : X → E → E} (left : ∀ᶠ z in 𝓝 (x, p), g z.1 (f z.1 z.2) = z.2) :
    Through g x (f x p) := by
  rw [Through, ← map_through tf jf, eventually_map]
  have e := tf.tends.eventually_invertible (by simp) jf
  rw [← nhds_prod_eq] at e
  filter_upwards [tf, e, eventually_eventually_nhds.mpr left] with z h j l
  exact h.inverse (by simp) j (by rwa [← nhds_prod_eq])
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually l)

/-- A family of through-boundary local diffeomorphisms that are bijective,
with upper semicontinuous fibers, admits an inverse through the boundary.
Glue local left inverses as germs (on the total space, not individual parameter fibers). -/
theorem glue_inverse [SecondCountableTopology X] [RegularSpace X]
    [SecondCountableTopology E] {Z : X → Set E} {D : Set E}
    (bij : ∀ x, BijOn (f x) (Z x) D)
    (tf : ∀ x p, p ∈ Z x → Through f x p)
    (jf : ∀ x p, p ∈ Z x → (fderiv ℝ (f x) p).IsInvertible)
    (upper : ∀ x q, q ∈ D → ∀ U, (∀ p ∈ Z x, f x p = q → U ∈ 𝓝 (x, p)) →
      ∀ᶠ z in 𝓝 (x, q), ∀ p ∈ Z z.1, f z.1 p = z.2 → (z.1, p) ∈ U) :
    ∃ g : X → E → E,
      (∀ x p, p ∈ Z x → ∀ᶠ z in 𝓝 (x, p), g z.1 (f z.1 z.2) = z.2) ∧
      (∀ x q, q ∈ D → g x q ∈ Z x ∧ Through g x q ∧
        ∀ᶠ z in 𝓝 (x, q), f z.1 (g z.1 z.2) = z.2) := by
  -- Demand left inversion on a neighborhood of the fiber point.
  let P (z : X × E) (g : X × E → E) := ∀ p ∈ Z z.1, f z.1 p = z.2 →
    ∀ᶠ u in 𝓝 (z.1, p), g (u.1, f u.1 u.2) = u.2
  let S : Set (X × E) := {z | z.2 ∈ D}
  -- Local solutions: the left inverse given by parametric IFT keeps
  -- working near fibers of nearby points by 'upper'.
  have ex : ∀ z ∈ S, ∃ g, ∀ᶠ w in 𝓝 z, w ∈ S → P w g := by
    rintro ⟨x, q⟩ (hq : q ∈ D)
    obtain ⟨p, hp, rfl⟩ := (bij x).surjOn hq
    obtain ⟨v, -, -, left, -⟩ := (tf _ _ hp).tends.exists_inverse (by simp) (jf _ _ hp)
    rw [← nhds_prod_eq] at left
    have h := eventually_eventually_nhds.mpr left
    refine ⟨fun z => v z.1 z.2, ?_⟩
    exact (upper x _ hq _ (fun p' hp' e => ((bij x).injOn hp' hp e).symm ▸ h)).mono
      (fun _ hw _ => hw)
  -- Uniqueness as germs: the forward map covers a whole neighborhood.
  obtain ⟨g, hg⟩ := glue_germs P ex (by
    rintro ⟨x, q⟩ (hq : q ∈ D) u v hu hv
    obtain ⟨p, hp, rfl⟩ := (bij x).surjOn hq
    rw [EventuallyEq, ← map_through (tf _ _ hp) (jf _ _ hp), eventually_map]
    exact ((hu _ hp rfl).and (hv _ hp rfl)).mono fun _ h => h.1.trans h.2.symm)
  have l x p (hp : p ∈ Z x) : ∀ᶠ z in 𝓝 (x, p), g (z.1, f z.1 z.2) = z.2 := by
    obtain ⟨v, hv, e⟩ := hg (x, f x p) ((bij x).mapsTo hp)
    filter_upwards [hv _ hp rfl, (tf _ _ hp).graph.eventually e] with _ h e using e.trans h
  refine ⟨fun x q => g (x, q), l, ?_⟩
  intro x q hq
  obtain ⟨p, hp, rfl⟩ := (bij x).surjOn hq
  refine ⟨?_, inverse_through (tf _ _ hp) (jf _ _ hp) (l _ _ hp), ?_⟩
  · have e : g (x, f x p) = p := (l _ _ hp).self_of_nhds
    simpa only [e] using hp
  · rw [← map_through (tf _ _ hp) (jf _ _ hp), eventually_map]
    exact (l _ _ hp).mono fun z h => congrArg (f z.1) h

end Inverse

open Cabinet CapWing Real

/-! ## Openness including on the face -/

def core : Set (V 4) := {q | 0 < q 0 ∧ q 0 + rad (sp q) < π}

lemma core_convex : Convex ℝ core := by
  have : ConvexOn ℝ {q : V 4 | 0 < q 0} (fun q => q 0 + rad (sp q)) := by
    refine ⟨convex_halfSpace_gt ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _, ?_⟩
    intro p _ q _ a b ha hb _
    have h := rad_add_le (a • sp p) (b • sp q)
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb] at h
    simp only [Pi.add_apply, Pi.smul_apply, sp_add, sp_smul, smul_eq_mul]
    rarith [h]
  exact this.convex_lt π

lemma core_dense : half ⊆ closure core := by
  intro q hq
  have h : MapsTo (fun t => tx t (sp q)) (Ioo 0 (π - rad (sp q))) core := by
    intro t ht
    simpa only [core, mem_ofPred_eq, mem_Ioo, tx_zero, sp_tx, lt_sub_iff_add_lt] using ht
  rw [← tx_sp q]
  apply h.closure (continuous_id.tx continuous_const)
  rw [closure_Ioo (sub_pos.mpr hq.2.2).ne]
  exact ⟨hq.1, le_sub_iff_add_le.mpr hq.2.1⟩

lemma half_connected : IsPreconnected half :=
  core_convex.isPreconnected.subset_closure
    (fun _ h => ⟨h.1.le, h.2.le, (le_add_of_nonneg_left h.1.le).trans_lt h.2⟩) core_dense

lemma bulk_dense {w : CapWing} {R} (hw : w.Sound R) :
    w.bulk R ⊆ closure {p ∈ w.bulk R | 0 < depth R p} := by
  intro p hp
  have c : Continuous (fun t => tx t (sp p)) := continuous_id.tx continuous_const
  have h : Tendsto (fun t => tx t (sp p)) (𝓝[>] (p 0)) (𝓝 p) := by
    simpa only [tx_sp] using (c.tendsto (p 0)).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [h.eventually (bulk_near hw hp), self_mem_nhdsWithin]
    with t e (lt : p 0 < t)
  have ht : 0 < depth R (tx t (sp p)) := by
    rw [depth, sp_tx, tx_zero]
    exact sub_pos.mpr ((sub_nonneg.mp (hw.depth_nonneg hp.1)).trans_lt lt)
  exact ⟨e.mpr ht.le, ht⟩

section

variable {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X}
  {L I : Charts X} {b : Bool} {x : X} {p q : V 4}

structure Input (a : Car X) (r : Raw X) (L : Charts X) : Prop where
  prep : Prepared a r
  sketch : Sketch a L
  full : Full a L

namespace Input

variable (h : Input a r L)
include h

lemma jac (hp : p ∈ (a.cap b x).area a.R) :
    (fderiv ℝ (L b x) p).IsInvertible := by
  have hi := h.sketch.inj _ _ _ hp
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

lemma core_iff (hp : p ∈ (a.cap b x).area a.R) :
    L b x p ∈ core ↔ p ∈ (a.cap b x).bulk a.R ∧ 0 < depth a.R p := by
  have hw := h.prep.sound b x
  have e := (h.sketch.time _ _ _ hp).2.1
  obtain ⟨hm, f⟩ := h.full _ _ _ hp
  constructor
  · rintro ⟨t, r⟩
    exact ⟨⟨hp, (hw.Ω_nonneg hp).lt_of_ne' (f.not.mp r.ne)⟩,
      (hw.depth_nonneg hp).lt_of_ne' (e.not.mp t.ne')⟩
  · rintro ⟨⟨_, u⟩, d⟩
    exact ⟨hm.1.lt_of_ne' (e.not.mpr d.ne'), hm.2.1.lt_of_ne (f.not.mpr u.ne')⟩

lemma touches (hp : p ∈ (a.cap b x).area a.R) :
    p ∈ closure ((a.cap b x).area a.R ∩ L b x ⁻¹' core) := by
  rw [← (h.prep.ready.sweep b).closure x] at hp
  have sub := bulk_dense (h.prep.sound b x)
  refine closure_mono ?_ (closure_minimal sub isClosed_closure hp)
  exact fun _ ht => ⟨ht.1.1, (h.core_iff ht.1.1).mpr ht⟩

variable [Static.API]

lemma local_props (hp : p ∈ (a.cap b x).area a.R) :
    (∃ U ∈ 𝓝 p, InjOn (L b x) U) ∧
    (∀ U ∈ 𝓝 p, L b x '' (U ∩ (a.cap b x).area a.R) ∈ 𝓝[half] (L b x p)) := by
  have hw := h.prep.sound b x
  have t := h.sketch.smooth _ _ _ hp
  obtain ⟨A, e⟩ := h.jac hp
  have de : HasFDerivAt (L b x) (A : V 4 →L[ℝ] V 4) p := e.symm ▸ t.da.hasFDerivAt
  let g := t.cd.toOpenPartialHomeomorph _ de (by simp)
  have mem : p ∈ g.source := t.cd.mem_toOpenPartialHomeomorph_source de (by simp)
  refine ⟨⟨_, g.open_source.mem_nhds mem, g.injOn⟩, fun U hU => ?_⟩
  refine opens_of_core g mem core_convex core_dense hw.closed (h.touches hp) ?_ hU
  intro v hv hcv
  obtain ⟨u, d⟩ := (h.core_iff hv).mp hcv
  exact (bulk_deep hw u d).mono fun _ hq => hq.1

/-! ## Properness and bijectivity -/

variable [CompactSpace X] [MetrizableSpace X]

/-- Upper semicontinuity of fibers (parameter included). -/
lemma upper (hq : q ∈ half) (U)
    (hU : ∀ p ∈ (a.cap b x).area a.R, L b x p = q → U ∈ 𝓝 (x, p)) :
    ∀ᶠ z in 𝓝 (x, q), ∀ p ∈ (a.cap b z.1).area a.R,
      L b z.1 p = z.2 → (z.1, p) ∈ U := by
  obtain ⟨t, ht, ht'⟩ := exists_between hq.2.2
  obtain ⟨M, hM⟩ := h.sketch.small (π - t) (sub_pos.mpr ht')
  simp only [sub_sub_cancel] at hM
  -- Below radial threshold t, we only need to exclude preimages
  -- outside U in the truncation of radius M.
  let K := {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ rad (sp z.2) ≤ M} \ interior U
  let f (z : X × V 4) := (z.1, L b z.1 z.2)
  have c : IsClosed (f '' K) := by
    apply IsCompact.isClosed
    apply ((trunc h.prep b M).diff isOpen_interior).image_of_continuousOn
    exact fun z hz => (show ContinuousAt f z from
      (h.sketch.smooth _ _ _ hz.1.1).graph).continuousWithinAt
  have n : (x, q) ∉ f '' K := by
    rintro ⟨⟨y, p⟩, ⟨⟨hp, -⟩, hn⟩, e⟩
    cases e
    exact hn (mem_interior_iff_mem_nhds.mpr (hU p hp rfl))
  have cr : Continuous (fun z : X × V 4 => rad (sp z.2)) :=
    continuous_rad.comp (continuous_sp.comp continuous_snd)
  filter_upwards [c.isOpen_compl.eventually_mem n,
    (cr.tendsto (x, q)).eventually (gt_mem_nhds ht)]
    with z hz (htz : rad (sp z.2) < t) p hp e
  rw [← e] at htz
  have hm : rad (sp p) ≤ M := le_of_not_ge fun he => htz.not_gt (hM _ _ _ hp he).2
  apply interior_subset
  by_contra hu
  exact hz ⟨(z.1, p), ⟨⟨hp, hm⟩, hu⟩, Prod.ext rfl e⟩

lemma bij (b x) : BijOn (L b x) ((a.cap b x).area a.R) half := by
  have m : MapsTo (L b x) ((a.cap b x).area a.R) half := fun _ hp => (h.full _ _ _ hp).1
  refine bijOn_of_unique half_connected m (fun _ hp => (h.local_props hp).2)
    ?_ (fun _ hp => (h.local_props hp).1) ?_
  · intro q hq U hU
    have s := h.upper hq (Prod.snd ⁻¹' U) (fun p hp e =>
      continuous_snd.continuousAt.preimage_mem_nhds (hU p hp e))
    exact ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually s).filter_mono nhdsWithin_le_nhds
  · have hv : (a.cap b x).v ∈ (a.cap b x).area a.R :=
      Or.inl (h.prep.sound b x).shape.vertex
    refine ⟨_, m hv, _, ⟨hv, rfl⟩, ?_⟩
    rintro p ⟨hp, e⟩
    apply (h.sketch.time _ _ _ hp).2.2.mp
    rw [e]
    exact (h.sketch.time _ _ _ hv).2.2.mpr rfl

end Input

structure Atlas (a : Car X) (r : Raw X) (L I : Charts X) : Prop extends Input a r L where
  left (b : Bool) (x : X) (p : V 4) : p ∈ (a.cap b x).area a.R →
    ∀ᶠ z in 𝓝 (x, p), I b z.1 (L b z.1 z.2) = z.2
  back (b : Bool) (x : X) (q : V 4) : q ∈ half →
    I b x q ∈ (a.cap b x).area a.R ∧ Through (I b) x q ∧
      ∀ᶠ z in 𝓝 (x, q), L b z.1 (I b z.1 z.2) = z.2

lemma Input.atlas [Static.API] [CompactSpace X] [MetrizableSpace X] (h : Input a r L) :
    ∃ I, Atlas a r L I := by
  choose I hl hb using fun b => glue_inverse (h.bij b) (h.sketch.smooth b)
    (fun _ _ => h.jac) (fun _ _ => h.upper)
  exact ⟨I, h, hl, hb⟩

namespace Atlas

variable (h : Atlas a r L I)
include h

lemma right (b x) (hq : q ∈ half) : L b x (I b x q) = q :=
  (h.back b x q hq).2.2.self_of_nhds

lemma det (b x) (hq : q ∈ half) : (jacmat (I b x) q).det ≠ 0 := by
  obtain ⟨hp, t, e⟩ := h.back b x q hq
  exact det_of_inverse t.da (h.sketch.smooth _ _ _ hp).da
    ((tendsto_const_nhds.prodMk_nhds tendsto_id).eventually e)

/-! ## The inverse at the end -/

/-- A common forward germ at a common point gives a common inverse germ. -/
lemma agree (i : X) (hq : q ∈ half) (hi : I b x q ∈ (a.cap b i).area a.R)
    (e : L b x =ᶠ[𝓝 (I b x q)] L b i) :
    I b x =ᶠ[𝓝 q] I b i := by
  obtain ⟨-, t, u⟩ := h.back b x q hq
  have t := t.cd.continuousAt
  filter_upwards [t.eventually e, (tendsto_const_nhds.prodMk_nhds t).eventually (h.left _ _ _ hi),
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually u]
    with z ez (l : I b i (L b i (I b x z)) = _) (r : L b x (I b x z) = z)
  rw [← ez, r] at l
  exact l.symm

variable [Static.API] [CompactSpace X]

/-- Near spatial infinity the inverse avoids any given truncation uniformly. -/
lemma far (b : Bool) (M : ℝ) :
    ∀ᶠ s in 𝓝 π, ∀ q ∈ half, rad (sp q) = s → ∀ x, M ≤ rad (sp (I b x q)) := by
  let K := {z : X × V 4 | z.2 ∈ (a.cap b z.1).area a.R ∧ rad (sp z.2) ≤ M}
  let f (z : X × V 4) := rad (sp (L b z.1 z.2))
  have c : IsClosed (f '' K) := by
    apply IsCompact.isClosed
    apply (trunc h.prep b M).image_of_continuousOn
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact (continuous_rad.comp continuous_sp).continuousAt.comp (h.sketch.smooth _ _ _ hz.1).ten
  have n : π ∉ f '' K := by
    rintro ⟨z, hz, e⟩
    exact (h.full _ _ _ hz.1).1.2.2.ne e
  filter_upwards [c.isOpen_compl.eventually_mem n] with s hs q hq e x
  refine le_of_not_ge fun hp => hs ⟨(x, I b x q), ⟨(h.back _ _ _ hq).1, hp⟩, ?_⟩
  simpa only [f, h.right b x hq] using e

lemma tail :
    ∃ ε > 0, ∀ q ∈ half, π - ε < rad (sp q) → ∀ b x,
      I b x q ∈ wedge a.R ∧ EndChart a.R (I b x q) q ∧
        ∀ i, I b x =ᶠ[𝓝 q] I b i := by
  obtain ⟨N, hN⟩ := h.sketch.tail
  choose M hM using distant h.prep
  obtain ⟨ε, hε, sub⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all.mpr fun b => h.far b (max (M b) N))
  refine ⟨ε, hε, ?_⟩
  intro q hq hs b x
  have hd : dist (rad (sp q)) π < ε := by
    rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr hq.2.2)]
    exact sub_lt_comm.mp hs
  obtain ⟨m, n⟩ := max_le_iff.mp (sub hd b q hq rfl x)
  have hp := (h.back b x q hq).1
  have w := (hM _ _ _ m).mp hp
  obtain ⟨endChart, e⟩ := hN _ _ _ hp n
  rw [h.right _ _ hq] at endChart
  exact ⟨w, endChart, fun i => h.agree i hq (.inr w) (e i)⟩

end Atlas
end

/-!
## A Cartesian chart on the open diamond

We want a diffeomorphism `V 4 → openD` respecting time slicing and reversal,
fixed on a neighborhood of zero. In the reverse direction (`get`), stretch
time and radius by factors blowing up at the appropriate boundaries.
Equivalently, in the forward direction (`put`), shrink by factors vanishing
there. Namely, to find diamond coordinates (s, z) of (t, x) we solve

    λ = gap(λ t),         s = λ t
    μ = room(s, μ x),     z = μ x

Gap and room are nonnegative cutoffs: gap positive precisely in the time
range and there room positive precisely in the diamond. Both equations
have unique solution by radial monotonicity and continuity; smooth
dependence follows by the implicit function theorem.

After that basic construction there is just one adjustment: precompose
with a spatial coordinate change constant in time, to get the same
coordinates on the seam as we have from the wings.
-/

namespace Fill

lemma invertible_scalar {A : ℝ →L[ℝ] ℝ} (h : A 1 ≠ 0) : A.IsInvertible := by
  refine ⟨(Units.mk0 _ h) • ContinuousLinearEquiv.refl ℝ ℝ, ContinuousLinearMap.ext_ring ?_⟩
  exact mul_one (A 1)

/-! ### Scalar fixed point -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conditions for both scalar equations. -/
structure Dial (f : E × ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  unit (x) (t) : f (x, t) ∈ Icc 0 1
  anti (x) : AntitoneOn (fun t => f (x, t)) (Ici 0)
  first (x) : 0 < f (x, 0)

open Classical in
def spot (f : E × ℝ → ℝ) (x : E) : ℝ :=
  epsilon fun t => f (x, t) = t

namespace Dial

variable {f : E × ℝ → ℝ} (h : Dial f)
include h

lemma slice (x) : ContDiff ℝ ∞ (fun t => f (x, t)) :=
  h.cd.comp (contDiff_const.prodMk contDiff_id)

open Classical in
lemma fixed (x) : f (x, spot f x) = spot f x := by
  obtain ⟨t, -, e⟩ := exists_mem_Icc_isFixedPt_of_mapsTo
    (h.slice x).continuous.continuousOn zero_le_one (fun t _ => h.unit x t)
  exact epsilon_spec ⟨t, e⟩

lemma pos (x) : 0 < spot f x := by
  have e := h.fixed x
  refine lt_of_le_of_ne ((h.unit x _).1.trans_eq e) ?_
  intro he
  rw [← he] at e
  exact (h.first x).ne' e

lemma eq {x} {t} (e : f (x, t) = t) : spot f x = t := by
  have hn : t ∈ Ici 0 := (h.unit x t).1.trans_eq e
  rcases le_total t (spot f x) with ht | ht
  · exact le_antisymm ((h.fixed x).symm.trans_le ((h.anti x hn (h.pos x).le ht).trans_eq e)) ht
  · exact le_antisymm ht (e.symm.trans_le ((h.anti x (h.pos x).le hn ht).trans_eq (h.fixed x)))

/-- Smooth effective factor. -/
lemma smooth [CompleteSpace E] : ContDiff ℝ ∞ (spot f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have d : deriv (fun t => f (x, t)) (spot f x) ≤ 0 := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds (h.pos x))]
    exact (h.anti x).derivWithin_nonpos
  have di : (fderiv ℝ (fun t => f (x, t) - t) (spot f x)).IsInvertible := by
    apply invertible_scalar
    change deriv (fun t => f (x, t) - id t) _ ≠ 0
    rw [deriv_fun_sub ((h.slice x).differentiable (by simp) _) differentiableAt_id,
      deriv_id]
    exact (sub_ne_zero.mpr (d.trans_lt zero_lt_one).ne)
  obtain ⟨_, g, hg, -, -, he, -⟩ :=
    ((h.cd.sub contDiff_snd).contDiffAt.tendsCAt (l := pure ())).exists_implicit
      (by simp) (sub_eq_zero.mpr (h.fixed x)) di
  apply hg.contDiffAt.congr_of_eventuallyEq
  exact he.mono fun _ hz => h.eq (sub_eq_zero.mp hz)

end Dial
end

/-! ### Time -/

def gap (s : ℝ) := smoothTransition (π ^ 2 - s ^ 2)
def wait (z : ℝ × ℝ) := gap (z.2 * z.1)
def clock (t : ℝ) := spot wait t * t
def stretch (s : ℝ) := s / gap s

lemma gap_ok {s} : gap s ≠ 0 ↔ |s| < π := by
  rw [gap, Ne, smoothTransition.zero_iff_nonpos, not_le, sub_pos, sq_lt_sq, abs_of_pos pi_pos]

lemma gap_even (s) : gap (-s) = gap s := by simp only [gap, neg_sq]

lemma gap_cd : ContDiff ℝ ∞ gap :=
  smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

lemma waiting : Dial wait where
  cd := gap_cd.comp (contDiff_snd.mul contDiff_fst)
  unit _ _ := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  anti t _ hu _ _ le := by
    apply smoothTransition.monotone
    apply sub_le_sub_left
    rw [mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu le _) (sq_nonneg t)
  first t := by
    apply smoothTransition.pos_of_pos
    simpa using (sq_pos_of_pos pi_pos)

lemma clock_eq (t) : gap (clock t) = spot wait t :=
  waiting.fixed t

lemma clock_range (t) : |clock t| < π :=
  gap_ok.mp ((clock_eq t).trans_ne (waiting.pos t).ne')

lemma stretch_clock (t) : stretch (clock t) = t := by
  rw [stretch, clock_eq, clock]
  exact mul_div_cancel_left₀ _ (waiting.pos t).ne'

lemma clock_stretch {s} (h : |s| < π) : clock (stretch s) = s := by
  have e : gap s * stretch s = s := mul_div_cancel₀ _ (gap_ok.mpr h)
  have hfix : wait (stretch s, gap s) = gap s := congrArg gap e
  rw [clock, waiting.eq hfix, e]

lemma clock_cd : ContDiff ℝ ∞ clock := waiting.smooth.mul contDiff_id
lemma stretch_cd {s} (h : |s| < π) : ContDiffAt ℝ ∞ stretch s :=
  contDiffAt_id.div gap_cd.contDiffAt (gap_ok.mpr h)

lemma clock_zero : clock 0 = 0 := mul_zero _
lemma stretch_zero : stretch 0 = 0 := zero_div _
lemma stretch_neg (s) : stretch (-s) = -stretch s := by rw [stretch, gap_even, neg_div]; rfl

lemma deriv_clock_ne (t) : deriv clock t ≠ 0 := by
  have se := ((stretch_cd (clock_range t)).differentiableAt (by simp)).hasDerivAt
  have h := se.comp t ((clock_cd.differentiable (by simp)) t).hasDerivAt
  rw [show stretch ∘ clock = id from funext stretch_clock] at h
  exact right_ne_zero_of_mul ((h.unique (hasDerivAt_id t)).trans_ne one_ne_zero)

lemma clock_mono : StrictMono clock := by
  refine (clock_cd.continuous.strictMono_of_inj
    (Function.LeftInverse.injective stretch_clock)).resolve_right fun ha => ?_
  exact (ha zero_lt_one).not_gt (clock_zero.trans_lt (mul_pos (waiting.pos _) zero_lt_one))

lemma deriv_clock_pos (t) : 0 < deriv clock t :=
  lt_of_le_of_ne (clock_mono.monotone.deriv_nonneg) (deriv_clock_ne t).symm

/-! ### Space -/

def room (s : ℝ) (x : V 3) :=
  smoothTransition ((π - s) ^ 2 - rad x ^ 2) *
    smoothTransition ((π + s) ^ 2 - rad x ^ 2)

lemma room_ok {s} {x} (h : |s| < π) : room s x ≠ 0 ↔ |s| + rad x < π := by
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  rw [room, Ne, mul_eq_zero, smoothTransition.zero_iff_nonpos, smoothTransition.zero_iff_nonpos,
    not_or, not_le, not_le, sub_pos, sub_pos,
    sq_lt_sq₀ (rad_nonneg x) (sub_nonneg.mpr hu.le),
    sq_lt_sq₀ (rad_nonneg x) ((neg_le_iff_add_nonneg').mp hl.le),
    ← lt_sub_iff_add_lt, abs_lt]
  refine and_comm.trans (and_congr ?_ ?_) <;> constructor <;> intro e <;> rarith [e]

lemma room_neg (s) (x) : room (-s) x = room s x := by
  rw [room, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]; rfl

lemma room_cd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → ℝ} {x : E → V 3} (hs : ContDiff ℝ ∞ s) (hx : ContDiff ℝ ∞ x) :
    ContDiff ℝ ∞ (fun t => room (s t) (x t)) :=
  (smoothTransition.contDiff.comp
    (((contDiff_const.sub hs).pow 2).sub (contDiff_sq_rad.comp hx))).mul
    (smoothTransition.contDiff.comp
      (((contDiff_const.add hs).pow 2).sub (contDiff_sq_rad.comp hx)))

def shrink (z : V 4 × ℝ) := room (clock (z.1 0)) (z.2 • sp z.1)

lemma shrinking : Dial shrink where
  cd := room_cd (clock_cd.comp (t_cd.comp contDiff_fst))
    (contDiff_snd.smul contDiff_fst.sp)
  unit _ _ :=
    ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
      (mul_le_of_le_one_left (smoothTransition.nonneg _) (smoothTransition.le_one _)).trans
        (smoothTransition.le_one _)⟩
  anti p a ha b hb le := by
    have h : rad (a • sp p) ^ 2 ≤ rad (b • sp p) ^ 2 := by
      rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb, mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha le _) (sq_nonneg _)
    exact mul_le_mul (smoothTransition.monotone (sub_le_sub_left h _))
      (smoothTransition.monotone (sub_le_sub_left h _)) (smoothTransition.nonneg _)
      (smoothTransition.nonneg _)
  first p := by
    refine lt_of_le_of_ne (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)) ?_
    refine Ne.symm ((room_ok (clock_range _)).mpr ?_)
    simpa using clock_range (p 0)

/-! ### Both directions -/

def put (p : V 4) := tx (clock (p 0)) (spot shrink p • sp p)

def get (q : V 4) := tx (stretch (q 0)) ((room (q 0) (sp q))⁻¹ • sp q)

lemma put_cd : ContDiff ℝ ∞ put :=
  (clock_cd.comp t_cd).tx (shrinking.smooth.smul contDiff_sp)

lemma time {q} (h : q ∈ openD) : |q 0| < π :=
  lt_of_le_of_lt (le_add_of_nonneg_right (rad_nonneg _)) h

lemma room_ne {q} (h : q ∈ openD) : room (q 0) (sp q) ≠ 0 :=
  (room_ok (time h)).mpr h

lemma get_cd {q} (h : q ∈ openD) : ContDiffAt ℝ ∞ get q :=
  ((stretch_cd (time h)).comp q (f := fun p : V 4 => p 0) t_cd.contDiffAt).tx
    (((room_cd t_cd contDiff_sp).contDiffAt.inv (room_ne h)).smul contDiff_sp.contDiffAt)

lemma room_put (p) : room (put p 0) (sp (put p)) = spot shrink p := by
  rw [put, tx_zero, sp_tx]
  exact shrinking.fixed p

lemma put_mem (p) : put p ∈ openD :=
  (room_ok (s := put p 0) (by rw [put, tx_zero]; exact clock_range _)).mp
    ((room_put p).trans_ne (shrinking.pos p).ne')

lemma get_put (p) : get (put p) = p := by
  rw [get, room_put, put, tx_zero, sp_tx, stretch_clock,
    inv_smul_smul₀ (shrinking.pos p).ne', tx_sp]

lemma put_get {q} (h : q ∈ openD) : put (get q) = q := by
  have e : shrink (get q, room (q 0) (sp q)) = room (q 0) (sp q) := by
    dsimp only [shrink, get]
    rw [tx_zero, sp_tx, clock_stretch (time h), smul_inv_smul₀ (room_ne h)]
  rw [put, shrinking.eq e, get, tx_zero, sp_tx, clock_stretch (time h),
    smul_inv_smul₀ (room_ne h), tx_sp]

lemma put_zero : put 0 = 0 := by
  simp [put, clock_zero]

lemma get_id : get =ᶠ[𝓝 0] id := by
  let m₁ (q : V 4) : ℝ := (π - q 0) ^ 2 - rad (sp q) ^ 2
  let m₂ (q : V 4) : ℝ := (π + q 0) ^ 2 - rad (sp q) ^ 2
  let m₃ (q : V 4) : ℝ := π ^ 2 - (q 0) ^ 2
  have c₁ : ContDiff ℝ ∞ m₁ :=
    ((contDiff_const.sub t_cd).pow 2).sub (contDiff_sq_rad.comp contDiff_sp)
  have c₂ : ContDiff ℝ ∞ m₂ :=
    ((contDiff_const.add t_cd).pow 2).sub (contDiff_sq_rad.comp contDiff_sp)
  have c₃ : ContDiff ℝ ∞ m₃ := contDiff_const.sub (t_cd.pow 2)
  have h : 1 < π ^ 2 := one_lt_pow₀ (one_lt_two.trans_le two_le_pi) (by decide)
  have h₁ : 1 < m₁ 0 := by simpa [m₁] using h
  have h₂ : 1 < m₂ 0 := by simpa [m₂] using h
  have h₃ : 1 < m₃ 0 := by simpa [m₃] using h
  filter_upwards [(c₁.continuous.tendsto 0).eventually (le_mem_nhds h₁),
    (c₂.continuous.tendsto 0).eventually (le_mem_nhds h₂),
    (c₃.continuous.tendsto 0).eventually (le_mem_nhds h₃)] with q h₁ h₂ h₃
  change tx (q 0 / smoothTransition (m₃ q))
    ((smoothTransition (m₁ q) * smoothTransition (m₂ q))⁻¹ • sp q) = q
  rw [smoothTransition.one_of_one_le h₁, smoothTransition.one_of_one_le h₂,
    smoothTransition.one_of_one_le h₃, div_one, one_mul, inv_one, one_smul, tx_sp]

lemma put_id : put =ᶠ[𝓝 0] id := by
  have h : Tendsto put (𝓝 0) (𝓝 0) := by simpa only [put_zero] using put_cd.continuous.tendsto 0
  filter_upwards [h.eventually get_id] with p hp
  exact hp.symm.trans (get_put p)

lemma get_orient (b q) : get (orient b q) = orient b (get q) := by
  cases b <;> simp [get, orient, sign, room_neg, stretch_neg]

lemma oriented {q} (hq : q ∈ openD) (b) : orient b q ∈ openD := by
  cases b <;> simpa [openD, orient, sign] using hq

lemma put_orient (b p) : put (orient b p) = orient b (put p) := by
  simpa only [get_orient, get_put] using put_get (oriented (put_mem p) b)

lemma get_time (q) : get q 0 = stretch (q 0) := tx_zero ..
lemma put_time (p) : put p 0 = clock (p 0) := tx_zero ..

/-! ### Seam adjustment -/

lemma adjusted {u v : V 3 → V 3} (cu : ContDiff ℝ ∞ u) (cv : ContDiff ℝ ∞ v)
    (vu : ∀ y, v (u y) = y) (uv : ∀ y, u (v y) = y)
    (near : u =ᶠ[𝓝 0] id) :
    ∃ F, OpenChart F ∧ ∀ y, F (tx 0 y) = put (tx 0 (u y)) := by
  let F (p : V 4) := put (tx (p 0) (u (sp p)))
  let G (q : V 4) := tx (get q 0) (v (sp (get q)))
  have cF : ContDiff ℝ ∞ F := put_cd.comp (t_cd.tx (cu.comp contDiff_sp))
  have left : Function.LeftInverse G F := by
    intro p
    simp only [F, G, get_put, tx_zero, sp_tx, vu, tx_sp]
  refine ⟨F, ⟨?_, cF, ?_, ?_, ?_, ?_⟩, fun y => by simp [F]⟩
  · refine ⟨fun _ _ => put_mem _, left.injective.injOn, ?_⟩
    intro q hq
    refine ⟨G q, mem_univ _, ?_⟩
    simp only [F, G, tx_zero, sp_tx, uv, tx_sp, put_get hq]
  · intro p
    have cG : ContDiffAt ℝ ∞ G (F p) :=
      (t_cd.tx (cv.comp contDiff_sp)).contDiffAt.comp (F p)
        (f := get) (get_cd (put_mem _))
    exact det_of_inverse (cF.differentiable (by simp) p) (cG.differentiableAt (by simp))
      (.of_forall left)
  · have tend : Tendsto sp (𝓝 (0 : V 4)) (𝓝 0) := by
      simpa using continuous_sp.tendsto (0 : V 4)
    filter_upwards [tend.eventually near, put_id] with p e e'
    simpa only [F, e, id_eq, tx_sp] using e'
  · exact ⟨clock, by simp [F, put_time], deriv_clock_pos⟩
  · intro b p
    dsimp only [F]
    rw [← put_orient]
    simp [orient]

lemma half_zero {q : V 4} (hq : q 0 = 0) : q ∈ half ↔ q ∈ openD := by
  simp only [half, openD, mem_ofPred_eq, hq, abs_zero, zero_add]
  exact ⟨fun h => h.2.2, fun h => ⟨le_rfl, h.le, h⟩⟩

lemma chart [Static.API] {X : Type} [TopologicalSpace X] {a : Car X} {r : Raw X}
    {L I : Charts X} (h : Atlas a r L I) (b : Bool) (x : X) :
    ∃ F, OpenChart F ∧ ∀ b x y, L b x (base a.R y) = F (tx 0 y) := by
  -- t and q both parametrize the same seam; change coordinates
  -- by a spatial diffeomorphism u so q ∘ u = t.
  let t (y : V 3) := L b x (base a.R y)
  let q (y : V 3) := put (tx 0 y)
  let u (y : V 3) := sp (get (t y))
  let v (y : V 3) := sp (I b x (q y))
  have hw := h.prep.sound b x
  obtain ⟨_, -, seam⟩ := h.sketch.seam
  have hb y := (hw.base_mem y).1
  have tz y : t y 0 = 0 := by simp [t, seam]
  have qz y : q y 0 = 0 := by simp [q, put_time, clock_zero]
  have ht y : t y ∈ openD := (half_zero (tz y)).mp (h.full _ _ _ (hb y)).1
  have hq y : q y ∈ half := (half_zero (qz y)).mpr (put_mem _)
  have ct y : ContDiffAt ℝ ∞ t y :=
    (h.sketch.smooth _ _ _ (hb y)).cd.comp y (base_cd hw.radius).contDiffAt
  have cq : ContDiff ℝ ∞ q := put_cd.comp (contDiff_const.tx contDiff_id)
  have cu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun y =>
    ((get_cd (ht y)).comp y (ct y)).sp
  have cv : ContDiff ℝ ∞ v := contDiff_iff_contDiffAt.mpr fun y =>
    ((h.back _ _ _ (hq y)).2.1.cd.comp y cq.contDiffAt).sp
  have qu y : q (u y) = t y := by
    have e : get (t y) 0 = 0 := by rw [get_time, tz, stretch_zero]
    dsimp only [q, u]
    rw [← e, tx_sp, put_get (ht y)]
  have tv y : t (v y) = q y := by
    have e := h.right b x (hq y)
    have d := (h.sketch.time _ _ _ (h.back b x _ (hq y)).1).2.1.mp (by rw [e, qz])
    dsimp only [t, v]
    rw [depth_eq d, e]
  have vu y : v (u y) = y := by
    have e : I b x (t y) = base a.R y := (h.left _ _ _ (hb y)).self_of_nhds
    dsimp only [v]
    rw [qu, e, sp_base]
  have uv y : u (v y) = y := by simp only [u, tv, q, get_put, sp_tx]
  have near : u =ᶠ[𝓝 0] id := by
    have org : t 0 = 0 := by
      dsimp only [t]
      rw [base_origin hw.radius, (h.sketch.core b).self_of_nhds x, stamp_origin]
    have tb : Tendsto (base a.R) (𝓝 0) (𝓝 0) := by
      simpa only [base_origin hw.radius] using (base_cd hw.radius).continuous.tendsto 0
    have tt := (ct 0).continuousAt.tendsto
    rw [org] at tt
    filter_upwards [tb.eventually (h.sketch.core b), tt.eventually get_id] with y e ge
    simp only [u, ge, id_eq]
    simp only [t, e x, stamp, sp_tx, sp_base]
  obtain ⟨F, hF, e⟩ := adjusted cu cv vu uv near
  refine ⟨F, hF, fun b' x' y => ?_⟩
  rw [e, seam b', ← seam b x]
  exact (qu y).symm

end Fill

/-! ## Assembly -/

public theorem api [Static.API] : GlobalAPI where
  build {X} _ _ _ {a r} _ {L} _ ha hs hp hf := by
    have u : Input a r L := ⟨ha, hs, hf⟩
    obtain ⟨I, h⟩ := u.atlas
    let x := r.label fun _ _ => ⟨0, by simp⟩
    obtain ⟨F, chart, seam⟩ := Fill.chart h true x
    exact ⟨I, F, {
      sketch := hs
      pointed := hp
      full := hf
      bij := u.bij
      smooth := fun _ _ _ hq => (h.back _ _ _ hq).2.1
      left := h.left
      right := fun _ _ _ hq => (h.back _ _ _ hq).2.2
      det := fun _ _ _ hq => h.det _ _ hq
      tail := h.tail
      chart := chart
      seam := seam }⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.G.Gauge.Global.api

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.G.Gauge.Global
