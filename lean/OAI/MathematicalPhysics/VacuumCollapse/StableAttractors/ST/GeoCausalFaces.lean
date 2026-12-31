module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapDef
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone -- internal
import Mathlib.Analysis.Calculus.LocalExtr.Basic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalCalculus -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalMapping -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGlueRelative -- internal
import Mathlib.Analysis.Calculus.Implicit -- internal
import Mathlib.Analysis.Calculus.ContDiff.RCLike

-- internal

/-!
# Faces, gates, local compactness

API for `Boundary`.

* `lcAt_chart`: local compactness inside the spacetime ↔ box locally closed.
* `InFace.box`: under the conditions of `InFace`, we **fill**
  the side locally. Use submersion coordinates.
* `not_lt_of_barrier`: a barrier criterion to establish gating.
* `BaseAt.minimal`: at an inward spacelike face, not even a nontrivial
  causal path can end there.
* Pull `InFace` along local diffeomorphisms. To pull `InGate` we
  also require cone preservation. For `BaseAt`, get equivalence
  assuming the cones match at the point; this suffices for temporal tests.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S T : ST} {p q : S} {A D : Set S} {f : S → ℝ} {c : Chart 4 S}

/-! ## Local compactness -/

-- begin internal

private lemma compact_nhds {x : S.pts} (h : S.LCAt x) :
    ∃ K, IsCompact K ∧ K ∈ 𝓝 x := by
  obtain ⟨K, w, s, c⟩ := h
  rw [← map_nhds_subtype_val] at w
  refine ⟨_, ?_, w⟩
  rwa [IsInducing.subtypeVal.isCompact_iff, image_preimage_eq_of_subset
    (by rwa [Subtype.range_val])]

-- end internal

lemma LCAt.exists_compact (h : S.LCAt p) (hp : p ∈ S.pts) (hd : D ∈ 𝓝[S.pts] p) :
    ∃ K ∈ 𝓝[S.pts] p, K ⊆ S.pts ∩ D ∧ IsCompact K := /-impl-/ by
  let x : S.pts := ⟨p, hp⟩
  have e : map Subtype.val (𝓝 x) = 𝓝[S.pts] p := map_nhds_subtype_val x
  rw [← e] at hd ⊢
  obtain ⟨K, c, w⟩ := compact_nhds (x := x) h
  obtain ⟨U, ⟨i, k, _⟩, s⟩ := (c.isCompact_isClosed_basis_nhds w).mem_iff.mp hd
  refine ⟨_, image_mem_map i, ?_, k.image continuous_subtype_val⟩
  rintro _ ⟨y, j, rfl⟩
  exact ⟨y.property, s j⟩

lemma LCAt.eventually (h : S.LCAt p) : ∀ᶠ q in 𝓝[S.pts] p, S.LCAt q := /-impl-/ by
  obtain ⟨K, hk, i, c⟩ := h
  filter_upwards [eventually_eventually_nhdsWithin.mpr (eventually_mem_set.mpr hk)] with q r
  exact ⟨K, r, i, c⟩

lemma LC.rev (h : S.LC) : S.rev.LC := /-impl-/
  h

lemma LC.locallyCompactSpace (h : S.LC) : LocallyCompactSpace S.pts := /-impl-/ by
  have : WeaklyLocallyCompactSpace S.pts := ⟨fun x => compact_nhds (h _ x.property)⟩
  infer_instance

lemma LC.sub (h : S.LC) (hd : RelOpen S.pts D) : (S.sub D).LC := /-impl-/ by
  intro p i
  obtain ⟨K, w, s, c⟩ := (h _ i.1).exists_compact i.1 (hd.nhds i.2)
  exact ⟨K, nhdsWithin_mono _ inter_subset_left w, s, c⟩

lemma LC.sub_closed (h : S.LC) (hd : RelClosed S.pts D) : (S.sub D).LC := /-impl-/ by
  intro p i
  obtain ⟨K, w, s, c⟩ := h _ i.1
  refine ⟨K ∩ D, ?_, fun _ j => ⟨s j.1, j.2⟩, (hd.restrict s).isCompact c⟩
  exact inter_mem (nhdsWithin_mono _ inter_subset_left w)
    (mem_of_superset self_mem_nhdsWithin inter_subset_right)

-- begin internal

private lemma local_closed_compact {u : Set (X 4)} {x}
    (h : ∀ᶠ y in 𝓝 x, y ∈ closure u → y ∈ u) :
    ∃ K ∈ 𝓝[u] x, K ⊆ u ∧ IsCompact K := by
  obtain ⟨r, hr, s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ hr))
    (mem_of_superset self_mem_nhdsWithin subset_closure), ?_,
    (isCompact_closedBall ..).inter_right isClosed_closure⟩
  exact fun _ i => s i.1 i.2

-- end internal

lemma lcAt_chart (hc : c.Valid S.pts) (hp : p ∈ c.dom) :
    S.LCAt p ↔ ∀ᶠ x in 𝓝 (c.coord p), x ∈ closure c.box → x ∈ c.box := /-impl-/ by
  constructor
  · intro h
    obtain ⟨K, w, s, k⟩ := h.exists_compact (hc.mem hp) (hc.dom_mem hp)
    have i : K ⊆ c.dom := fun _ j => (s j).2
    have j : c.coord '' K ∈ 𝓝[c.box] (c.coord p) := by
      rw [← hc.coord_map hp]
      exact image_mem_map w
    obtain ⟨U, hU, z⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp j
    have r := closure_minimal (s := interior U ∩ c.box)
      ((inter_subset_inter_left _ interior_subset).trans z)
      (k.image_of_continuousOn (hc.cont.mono i)).isClosed
    filter_upwards [interior_mem_nhds.mpr hU] with x a b
    exact (hc.maps.mono_left i).image_subset (r (isOpen_interior.inter_closure ⟨a, b⟩))
  · intro h
    obtain ⟨K, w, s, k⟩ := local_closed_compact h
    refine ⟨_, ?_, ((hc.inv_maps.mono_left s).image_subset.trans hc.subset),
      k.image_of_continuousOn (hc.inv_cont.mono s)⟩
    rw [← hc.pt_map' hp]
    exact image_mem_map w

/-! ## Single faces -/

lemma InFace.zero (h : S.InFace A f p) : f p = 0 := /-impl-/
  (mem_of_mem_nhdsWithin h.pt h.defines).mp h.mem

lemma InFace.rev (h : S.InFace A f p) : S.rev.InFace A f p := /-impl-/
  ⟨h.pt, h.mem, h.reg, h.nonzero, h.defines, h.side, h.lc, h.interior⟩

-- begin internal

private lemma derivative_ne (hs : S.Regular 1) (hc : S.IsChart 1 c) (hp : p ∈ c.dom)
    (hf : S.FuncAt 1 f p) :
    (∃ v, S.deriv f p v ≠ 0) ↔ eDeriv c.box (f ∘ c.pt) (c.coord p) ≠ 0 := by
  constructor
  · rintro ⟨v, n⟩ e
    rw [hf.deriv_chart hs.good hc hp, e] at n
    exact n rfl
  · contrapose!
    intro h
    exact ContinuousLinearMap.ext fun v => (hf.eDeriv_chart hs.good hc hp v).trans (h _)

-- end internal

lemma InFace.not_interior (h : S.InFace A f p) (hs : S.Regular 1) : ¬ S.Interior p := /-impl-/ by
  intro hin
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart h.pt
  have i := mem_interior_iff_mem_nhds.mp ((hc.interior_iff hs.good pc).mp hin)
  have hx := hc.maps pc
  obtain ⟨F, e, hF⟩ := (h.reg.in_chart hs.good hc pc).extension hx
  apply (derivative_ne hs hc pc h.reg).mp h.nonzero
  rw [eDeriv_eq hc.thick hx hF e]
  have z : F (c.coord p) = 0 := (e.self_of_nhdsWithin hx).trans (by
    rw [Function.comp_apply, hc.left pc, h.zero])
  have m : IsLocalMin F (c.coord p) := by
    change ∀ᶠ x in 𝓝 (c.coord p), F (c.coord p) ≤ F x
    rw [← nhdsWithin_eq_nhds.mpr i]
    filter_upwards [e, (hc.pt_tendsto' pc).eventually h.side] with x a b
    rwa [z, a]
  exact m.fderiv_eq_zero

lemma InFace.eventually (h : S.InFace A f p) (hs : S.Regular 1) :
    ∀ᶠ q in 𝓝[S.pts] p, q ∈ A → S.InFace A f q := /-impl-/ by
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart h.pt
  have d := CNearAt.eDeriv_reg (k := 0) (h.reg.in_chart hs.good hc pc) hc.thick
  have t := (d.continuousWithinAt (hc.maps pc)).tendsto.comp (hc.coord_tendsto pc)
  have n := (derivative_ne hs hc pc h.reg).mp h.nonzero
  filter_upwards [hc.dom_mem pc, h.reg.eventually hs.good.one h.pt,
    eventually_eventually_nhdsWithin.mpr h.defines, eventually_eventually_nhdsWithin.mpr h.side,
    h.lc.eventually, eventually_eventually_nhdsWithin.mpr h.interior,
    t.eventually (eventually_ne_nhds n)] with q i j d s l r m a
  exact ⟨hc.mem i, a, j, (derivative_ne hs hc i j).mpr m, d, s, l, r⟩

-- begin internal

private lemma sector {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : X 4} {F : X 4 → ℝ} (e : OpenPartialHomeomorph (X 4) (ℝ × Y))
    (hx : x ∈ e.source) (fst : ∀ y, (e y).1 = F y) {D} (hD : D ∈ 𝓝 x) :
    ∃ s, IsPreconnected s ∧ (∀ y ∈ s, y ∈ D ∧ 0 < F y) ∧
      ∀ᶠ y in 𝓝 x, 0 ≤ F y → y ∈ closure s := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds (e.map_source hx)) (e.tendsto_symm hx hD))
  let half := Ioi (0 : ℝ) ×ˢ (univ : Set Y)
  have con : Convex ℝ half := (convex_Ioi _).prod convex_univ
  refine ⟨_, ((convex_ball (e x) r).inter con).isPreconnected.image e.symm
    (e.continuousOn_symm.mono (fun _ i => (h i.1).1)), ?_, ?_⟩
  · rintro _ ⟨z, i, rfl⟩
    rw [← fst, e.right_inv (h i.1).1]
    exact ⟨(h i.1).2, i.2.1⟩
  · filter_upwards [e.open_source.mem_nhds hx,
      e.continuousAt hx (Metric.ball_mem_nhds _ hr)] with y i j p
    rw [← e.left_inv i]
    refine mem_closure_image (e.continuousAt_symm (e.map_source i)) ?_
    apply Metric.isOpen_ball.inter_closure
    exact ⟨j, by simpa [half, closure_prod_eq, fst] using p⟩

/-- Positive sector fills: near a regular boundary point of a thick set,
local closedness and the side condition force equality to the closed
positive side if all boundary lies on the zero surface. -/
private lemma fills {u : Set (X 4)} {x} {F : X 4 → ℝ}
    (th : Thick u) (hx : x ∈ u) (hF : CAt 1 F x) (hne : fderiv ℝ F x ≠ 0)
    (locality : ∀ᶠ y in 𝓝 x, y ∈ closure u →
      y ∈ u ∧ 0 ≤ F y ∧ (0 < F y → y ∈ interior u)) :
    ∀ᶠ y in 𝓝 x, y ∈ u ↔ 0 ≤ F y := by
  -- In submersion coordinates, a connected sector of the positive side.
  have d := hF.hasStrictFDerivAt (by simp)
  have sur : (fderiv ℝ F x).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.surjective (fun h => hne
      (ContinuousLinearMap.coe_injective h)))
  obtain ⟨s, con, good, near⟩ := sector _ (d.mem_implicitToOpenPartialHomeomorph_source sur)
    (d.implicitToOpenPartialHomeomorph_fst sur) locality

  -- It's covered by interior and exterior; not all exterior by thickness.
  have cover : s ⊆ interior u ∪ (closure u)ᶜ := fun y hy =>
    or_iff_not_imp_right.mpr fun c => ((good y hy).1 (not_not.mp c)).2.2 (good y hy).2
  have dis : Disjoint (interior u) (closure u)ᶜ :=
    disjoint_compl_right.mono_left (interior_subset.trans subset_closure)
  have sub : s ⊆ interior u := by
    rcases con.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl dis cover with h | h
    · exact h
    obtain ⟨y, i, g, n⟩ := ((th.frequently_interior hx).and_eventually
      ((locality.and near).filter_mono nhdsWithin_le_nhds)).exists
    have j := n (g (subset_closure (interior_subset i))).2.1
    obtain ⟨z, iz, sz⟩ := mem_closure_iff.mp j _ isOpen_interior i
    exact (Set.disjoint_left.mp dis iz (h sz)).elim
  filter_upwards [near, locality] with y n g
  exact ⟨fun i => (g (subset_closure i)).2.1,
    fun p => (g (closure_mono (sub.trans interior_subset) (n p))).1⟩

-- end internal

/-- A defining function dictates the chart image exactly. -/
lemma InFace.box (h : S.InFace A f p) (hs : S.Regular 1)
    (hc : S.IsChart 1 c) (hp : p ∈ c.dom)
    {F : X 4 → ℝ} (hF : CAt 1 F (c.coord p))
    (he : F =ᶠ[𝓝[c.box] (c.coord p)] f ∘ c.pt) :
    ∀ᶠ x in 𝓝 (c.coord p), x ∈ c.box ↔ 0 ≤ F x := /-impl-/ by
  have n := (derivative_ne hs hc hp h.reg).mp h.nonzero
  rw [eDeriv_eq hc.thick (hc.maps hp) hF he] at n
  refine fills hc.thick (hc.maps hp) hF n ?_
  have b : ∀ᶠ y in 𝓝[c.box] (c.coord p), 0 ≤ F y ∧ (0 < F y → y ∈ _root_.interior c.box) := by
    filter_upwards [he, self_mem_nhdsWithin,
      (hc.pt_tendsto' hp).eventually ((h.side.and h.defines).and h.interior)]
      with y e i k
    rw [e]
    refine ⟨k.1.1, fun pos => ?_⟩
    have u := k.2 (fun j => pos.ne' (k.1.2.mp j))
    exact hc.right i ▸ ((hc.interior_iff hs.good (hc.inv_maps i)).mp u)
  filter_upwards [(lcAt_chart hc.toValid hp).mp h.lc, eventually_nhdsWithin_iff.mp b]
    with _ w v i
  exact ⟨w i, v (w i)⟩

lemma InFace.of_box (hs : S.Regular 1)
    (hc : S.IsChart 1 c) (hp : p ∈ c.dom) (ha : p ∈ A)
    {F : X 4 → ℝ} (hF : CAt 1 F (c.coord p))
    (he : F =ᶠ[𝓝[c.box] (c.coord p)] f ∘ c.pt)
    (hne : fderiv ℝ F (c.coord p) ≠ 0)
    (box : ∀ᶠ x in 𝓝 (c.coord p), x ∈ c.box ↔ 0 ≤ F x)
    (defines : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ f q = 0) :
    S.InFace A f p := /-impl-/ by
  have hx := hc.maps hp
  have r : S.FuncAt 1 f p := .of_chart hs.good hc hp
    ((CNearAt.of_cAt hF (by simp)).congr he.symm)
  have eq : ∀ᶠ q in 𝓝[S.pts] p, F (c.coord q) = f q := by
    filter_upwards [(hc.coord_tendsto hp).eventually he, hc.dom_mem hp] with q e i
    rw [e, Function.comp_apply, hc.left i]
  have n : ∃ v, S.deriv f p v ≠ 0 :=
    (derivative_ne hs hc hp r).mpr (by rw [eDeriv_eq hc.thick hx hF he]; exact hne)
  have k := (eventually_eventually_nhds.mpr box).and (hF.eventually (by simp))
  have t := (hc.coord_tendsto hp).mono_right nhdsWithin_le_nhds
  have s : ∀ᶠ q in 𝓝[S.pts] p, 0 ≤ f q := by
    filter_upwards [eq, t.eventually box, hc.dom_mem hp] with q e b i
    rw [← e]
    exact b.mp (hc.maps i)
  refine ⟨hc.mem hp, ha, r, n, defines, s, (lcAt_chart hc.toValid hp).mpr ?_, ?_⟩
  · filter_upwards [k, box] with x k b i
    have := mem_closure_iff_nhdsWithin_neBot.mp i
    refine b.mpr (ge_of_tendsto
      (k.2.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := c.box))) ?_)
    exact eventually_nhdsWithin_iff.mpr (k.1.mono fun _ h => h.mp)
  · filter_upwards [t.eventually k, hc.dom_mem hp, defines, s, eq] with q k i d b e a
    refine (hc.interior_iff hs.good i).mpr (mem_interior_iff_mem_nhds.mpr ?_)
    have pos : 0 < F (c.coord q) := e.symm ▸ b.lt_of_ne (Ne.symm (mt d.mpr a))
    filter_upwards [k.1, k.2.continuousAt.eventually (lt_mem_nhds pos)] with x h p
    exact h.mpr p.le

lemma BaseAt.pt (h : S.BaseAt A p) : p ∈ S.pts := /-impl-/ by
  obtain ⟨_, h, _⟩ := h
  exact h.pt

lemma BaseAt.mem (h : S.BaseAt A p) : p ∈ A := /-impl-/ by
  obtain ⟨_, h, _⟩ := h
  exact h.mem

lemma BaseAt.not_interior (h : S.BaseAt A p) (hs : S.Regular 1) : ¬ S.Interior p := /-impl-/ by
  obtain ⟨_, h, _⟩ := h
  exact h.not_interior hs

lemma BaseAt.eventually (h : S.BaseAt A p) (hs : S.Regular 1) :
    ∀ᶠ q in 𝓝[S.pts] p, q ∈ A → S.BaseAt A q := /-impl-/ by
  obtain ⟨f, h, t⟩ := h
  filter_upwards [h.eventually hs, t.eventually hs h.pt] with q k a i
  exact ⟨f, k i, a⟩

lemma Base.mem_iff (h : S.Base A) (hs : S.Regular 1) (hp : p ∈ S.pts) :
    p ∈ A ↔ ¬ S.Interior p := /-impl-/
  ⟨fun i => (h.face _ i).not_interior hs,
    fun n => by_contra (fun i => n (h.interior p hp i))⟩

lemma Base.slice (h : S.Base A) : S.Slice A := /-impl-/ by
  refine ⟨h.sub, fun p i => ?_⟩
  obtain ⟨f, k, t⟩ := h.face p i
  exact ⟨f, t, k.defines⟩

lemma Base.relClosed (h : S.Base A) (hs : S.Regular 1) : RelClosed S.pts A := /-impl-/ by
  refine ⟨h.sub, fun p i => (h.mem_iff hs i.2).mpr (fun hi => ?_)⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp i.1
  obtain ⟨q, j, k⟩ := (((hi.eventually hs.good).filter_mono (nhdsWithin_mono _ h.sub)).and
    eventually_mem_nhdsWithin).exists
  exact (h.face _ k).not_interior hs j

/-! ## Inward gate -/

lemma InGate.eventually (h : S.InGate p) : ∀ᶠ q in 𝓝[S.pts] p, S.InGate q := /-impl-/ by
  filter_upwards [h.lc.eventually, eventually_eventually_nhdsWithin.mpr h.ends] with _ i j
  exact ⟨i, j⟩

lemma Regular.inGate (hs : S.Regular 1) (hp : S.Interior p) : S.InGate p := /-impl-/ by
  obtain ⟨c, hc, pc⟩ := hs.good.exists_chart hp.1
  have i := (hc.interior_iff hs.good pc).mp hp
  exact ⟨(lcAt_chart hc.toValid pc).mpr ((eventually_mem_set.mpr
    (mem_interior_iff_mem_nhds.mp i)).mono fun _ j _ => j),
    (hp.eventually hs.good).mono fun _ j _ _ => j⟩

lemma inGate_out (hs : S.Regular 1) (hp : S.Interior p) : S.rev.InGate p := /-impl-/
  hs.rev.inGate hp

lemma InGate.interior (h : S.InGate p) (hqp : S.Lt q p) : S.Interior p := /-impl-/
  (mem_of_mem_nhdsWithin hqp.right h.ends) hqp

/-- Criterion via a barrier through each boundary point. -/
lemma not_lt_of_barrier (hs : S.Regular 1)
    (hf : S.FuncAt 1 f p)
    (hmin : ∀ᶠ q in 𝓝[S.pts] p, f p ≤ f q)
    (pos : ∀ v, S.Timelike p v → 0 < S.deriv f p v) :
    ¬ S.Lt q p := /-impl-/ by
  intro h
  obtain ⟨_, _, x, v, hx, _, _, rfl⟩ := h.last_arc
  have r := right_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have t := hx.tangent 1 r
  have d := hf.comp_tangent t hs.good r
  have m : IsLocalMinOn (f ∘ x) (Icc 0 1) 1 := t.tendsto.eventually hmin
  have neg := m.hasFDerivWithinAt_nonneg d.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc ..).segment_subset r
      (left_mem_Icc.mpr zero_le_one)))
  exact (pos _ (hx.time _ r)).not_ge (by simpa using neg)

lemma InFace.inGate (h : S.InFace A f p) (hs : S.Regular 1)
    (hpos : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A →
      ∀ v, S.Timelike q v → 0 < S.deriv f q v) :
    S.InGate p := /-impl-/ by
  refine ⟨h.lc, ?_⟩
  filter_upwards [h.interior, h.eventually hs, hpos] with q i j k z lt
  refine i (fun a => not_lt_of_barrier hs (j a).reg ?_ (k a) lt)
  rw [(j a).zero]
  exact (j a).side

lemma BaseAt.inGate (h : S.BaseAt A p) (hs : S.Regular 1) : S.InGate p := /-impl-/ by
  obtain ⟨f, k, t⟩ := h
  exact k.inGate hs ((t.eventually hs k.pt).mono
    fun _ t _ _ v => t.pos _ v.future v.ne)

lemma Base.inGate (h : S.Base A) (hs : S.Regular 1) (hp : p ∈ S.pts) : S.InGate p := /-impl-/ by
  by_cases i : p ∈ A
  · exact (h.face _ i).inGate hs
  · exact hs.inGate (h.interior _ hp i)

lemma BaseAt.minimal (h : S.BaseAt A p) (hs : S.Regular 1) (hqp : S.Le q p) : q = p := /-impl-/ by
  obtain ⟨f, h, t⟩ := h
  obtain ⟨K, hk, s, c⟩ := h.lc.exists_compact h.pt (h.side.and (t.eventually hs h.pt))
  have m {r} (l : S.LeIn (S.pts ∩ K) r p) : r = p := by
    by_contra n
    have lt := l.strict hs (fun _ i => (s i.2).2.2) n
    rw [h.zero] at lt
    exact lt.not_ge (s l.left_mem.2).2.1
  rcases hqp.entry c.isClosed (mem_of_mem_nhdsWithin h.pt hk) with l | ⟨r, i, _, l⟩
  · exact m l
  · rw [m l] at i
    exfalso
    apply mem_closure_iff_frequently.mp i
    filter_upwards [eventually_nhdsWithin_iff.mp (eventually_mem_set.mpr hk)] with _ h j
    exact j.2 (h j.1)

lemma Base.acausal (h : S.Base A) (hs : S.Regular 1) : S.Acausal A := /-impl-/ by
  intro p q r i k a b
  have m := h.face r k
  exact (m.minimal hs (a.trans b)).trans (m.minimal hs b).symm

lemma Gated.lc (h : S.Gated) : S.LC := /-impl-/
  fun p i => (h p i).elim (fun k => k.lc) (fun k => k.lc)

lemma Gated.rev (h : S.Gated) : S.rev.Gated := /-impl-/ by
  intro p i
  exact (h p i).elim
    (fun k => Or.inr ((congrArg (fun τ => ({S with τ} : ST).InGate p) (neg_neg S.τ)).mpr k))
    Or.inl

lemma Regular.gated (hs : S.Regular 1) (ho : S.Open) : S.Gated := /-impl-/
  fun _ i => Or.inl (hs.inGate (ho.interior hs.good i))

lemma Base.gated (h : S.Base A) (hs : S.Regular 1) : S.Gated := /-impl-/
  fun _ i => Or.inl (h.inGate hs i)

/-! ## Locality -/

lemma Slice.rev (h : S.Slice A) (hs : S.Regular 1) : S.rev.Slice A := /-impl-/ by
  refine ⟨h.sub, fun p i => ?_⟩
  obtain ⟨f, t, e⟩ := h.defines p i
  exact ⟨_, t.rev hs (h.sub i), e.mono fun _ w => w.trans (neg_eq_zero).symm⟩

lemma Slice.subdomain (h : S.Slice A) (hs : S.Regular 1)
    (hd : (S.sub D).Regular 1) :
    (S.sub D).Slice (A ∩ D) := /-impl-/ by
  refine ⟨fun _ i => ⟨h.sub i.1, i.2⟩, fun p i => ?_⟩
  obtain ⟨f, t, e⟩ := h.defines p i.1
  refine ⟨_, t.sub hs hd ⟨h.sub i.1, i.2⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin, e.filter_mono (nhdsWithin_mono _
    (show (S.sub D).pts ⊆ S.pts from inter_subset_left))] with q i w
  exact ⟨fun j => w.mp j.1, fun j => ⟨w.mpr j, i.2⟩⟩

variable {F : S → T} {B : Set T}

-- begin internal

section
variable (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
  (hf : S.MapAt T.toAtlas 1 F p)
  (d : (S.diff T.toAtlas F p).det ≠ 0)
  (onto : 𝓝[T.pts] (F p) ≤ Filter.map F (𝓝[S.pts] p))
include hs ht hp hf d onto

private lemma int_update :
    ∀ᶠ q in 𝓝[S.pts] p, S.Interior q ↔ T.Interior (F q) := by
  filter_upwards [self_mem_nhdsWithin, hf.eventually hs.good.one ht.good.one hp,
    hf.eventually_det hs.good ht.good hp d,
    hf.eventually_onto hs.good ht.good hp (Mat.mv_injective d) onto] with q i m e o
  exact m.interior_iff hs.good ht.good i e o

private lemma lc_update : S.LCAt p ↔ T.LCAt (F p) := by
  obtain ⟨u, v, s, i, t, g, k⟩ := hf.exists_homeo_open hs.good ht.good hp (Mat.mv_injective d) onto
  constructor
  · intro h
    obtain ⟨K, w, b, c⟩ := h.exists_compact hp (s.nhds i)
    have j : K ⊆ u := fun _ r => (b r).2
    exact ⟨_, onto (image_mem_map w), (k.maps.mono_left j).image_subset.trans t.subset,
      c.image_of_continuousOn (k.cont.mono j)⟩
  · intro h
    obtain ⟨K, w, b, c⟩ := h.exists_compact (hf.mem_pts hp) (t.nhds (k.maps i))
    have j : K ⊆ v := fun _ r => (b r).2
    refine ⟨_, ?_, (k.inv_maps.mono_left j).image_subset.trans s.subset,
      c.image_of_continuousOn (k.inv_cont.mono j)⟩
    filter_upwards [s.nhds i, hf.tendsto w] with q a b
    exact ⟨_, b, k.left a⟩

end

-- end internal

lemma InFace.of_map {g : T → ℝ} (h : T.InFace B g (F p))
    (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
    (hf : S.MapAt T.toAtlas 1 F p)
    (hne : (S.diff T.toAtlas F p).det ≠ 0)
    (onto : 𝓝[T.pts] (F p) ≤ Filter.map F (𝓝[S.pts] p))
    (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ F q ∈ B) :
    S.InFace A (g ∘ F) p := /-impl-/ by
  have ei := int_update hs ht hp hf hne onto
  obtain ⟨v, n⟩ := h.nonzero
  obtain ⟨w, rfl⟩ := Mat.mv_surjective hne v
  refine ⟨hp, (mem_of_mem_nhdsWithin hp he).mpr h.mem, h.reg.comp hf hs.good ht.good hp,
    ⟨w, ?_⟩, ?_, hf.tendsto.eventually h.side, (lc_update hs ht hp hf hne onto).mpr h.lc, ?_⟩
  · rw [h.reg.deriv_comp hf hs.good ht.good hp]
    exact n
  · filter_upwards [he, hf.tendsto.eventually h.defines] with _ i j
    exact i.trans j
  · filter_upwards [he, ei, hf.tendsto.eventually h.interior] with _ i j k a
    exact j.mpr (k (mt i.mpr a))

lemma ConeIsoAt.baseAt (hf : S.ConeIsoAt T F p)
    (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
    (onto : 𝓝[T.pts] (F p) ≤ Filter.map F (𝓝[S.pts] p))
    (he : ∀ᶠ q in 𝓝[S.pts] p, q ∈ A ↔ F q ∈ B) :
    S.BaseAt A p ↔ T.BaseAt B (F p) := /-impl-/ by
  constructor
  · rintro ⟨g, h, t⟩
    have r := hf.map.mem_pts hp
    obtain ⟨u, k, e⟩ := hf.tempoAt hs ht hp t
    have v := (ht.oriented _ r).timelike_dual
    refine ⟨_, ⟨r, (mem_of_mem_nhdsWithin hp he).mp h.mem, k.reg, ⟨_, (k.pos _ v.future v.ne).ne'⟩,
      onto ?_, onto ?_, (lc_update hs ht hp hf.map hf.det onto).mp h.lc, onto ?_⟩, k⟩
    · rw [mem_map]
      filter_upwards [e, he, h.defines] with q a b c
      change F q ∈ B ↔ (u ∘ F) q = 0
      rw [a, ← b, c]
    · rw [mem_map]
      filter_upwards [e, h.side] with _ a b
      exact b.trans a.ge
    · rw [mem_map]
      filter_upwards [he, h.interior, int_update hs ht hp hf.map hf.det onto] with _ a b c i
      exact c.mp (b (mt a.mp i))
  · rintro ⟨g, h, t⟩
    exact ⟨_, h.of_map hs ht hp hf.map hf.det onto he, t.comp hs ht hp hf.toConeMapAt⟩

lemma InGate.of_map (h : T.InGate (F p))
    (hs : S.Regular 1) (ht : T.Regular 1) (hp : p ∈ S.pts)
    (hf : ∀ᶠ q in 𝓝[S.pts] p, S.ConeMapAt T F q)
    (onto : 𝓝[T.pts] (F p) ≤ Filter.map F (𝓝[S.pts] p)) :
    S.InGate p := /-impl-/ by
  have m := mem_of_mem_nhdsWithin hp hf
  refine ⟨(lc_update hs ht hp m.map m.det onto).mpr h.lc, ?_⟩
  filter_upwards [eventually_eventually_nhdsWithin.mpr hf, m.map.tendsto.eventually h.ends,
    int_update hs ht hp m.map m.det onto] with q k l i r j
  obtain ⟨_, _, x, v, hx, _, _, rfl⟩ := j.last_arc
  have w := (hx.tangent 1 (right_mem_Icc.mpr zero_le_one)).tendsto.eventually k
  have b : 𝓝[≤] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 :=
    nhdsWithin_le_of_mem (Icc_mem_nhdsLE zero_lt_one)
  obtain ⟨a, ha, s⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp (b (inter_mem self_mem_nhdsWithin w))
  have sub : Icc a 1 ⊆ Icc 0 1 := fun _ j => (s j).1
  have arc := (hx.mono sub).map hs ht (fun _ j => (s j).2)
  exact i.mpr (l (arc.lt ha Subset.rfl))

-- begin internal

private lemma sub_nhds (hd : RelOpen S.pts D) (hp : p ∈ D) :
    𝓝[S.pts] p ≤ Filter.map id (𝓝[(S.sub D).pts] p) := by
  rw [Filter.map_id]
  exact nhdsWithin_le_of_mem (inter_mem self_mem_nhdsWithin (hd.nhds hp))

-- end internal

lemma Base.subdomain (h : S.Base A) (hs : S.Regular 1) (hd : RelOpen S.pts D) :
    (S.sub D).Base (A ∩ D) := /-impl-/ by
  have r := hs.sub hd.thickSub
  have k := sub_coneEmb hs r
  refine ⟨fun _ i => ⟨h.sub i.1, i.2⟩, fun p i => ?_, ?_⟩
  · have hp : p ∈ (S.sub D).pts := ⟨h.sub i.1, i.2⟩
    refine ((k.cone _ hp).baseAt r hs hp (sub_nhds hd i.2) ?_).mpr (h.face _ i.1)
    filter_upwards [self_mem_nhdsWithin] with q j
    exact ⟨(·.1), fun b => ⟨b, j.2⟩⟩
  · intro p hp n
    have m := k.cone _ hp
    exact (m.map.interior_iff r.good hs.good hp m.det (sub_nhds hd hp.2)).mpr
      (h.interior _ hp.1 (fun i => n ⟨i, hp.2⟩))

lemma Gated.sub (h : S.Gated) (hs : S.Regular 1) (hd : RelOpen S.pts D) :
    (S.sub D).Gated := /-impl-/ by
  have r := hs.sub hd.thickSub
  have k := sub_coneEmb hs r
  intro p hp
  rcases h _ hp.1 with i | i
  · exact Or.inl (i.of_map (T := S) (F := id) r hs hp
      (eventually_mem_nhdsWithin.mono fun _ j => k.coneMapAt j) (sub_nhds hd hp.2))
  · exact Or.inr (i.of_map (T := S.rev) (F := id) r.rev hs.rev hp
      (eventually_mem_nhdsWithin.mono fun _ j => k.rev.coneMapAt j) (sub_nhds (S := S.rev) hd hp.2))

/-! ## Coordinate spacetime -/

section coord

variable {s : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}
  {p : X 4} {f : X 4 → ℝ} {A : Set (X 4)}

lemma inFace_coord (hs : (coord s G τ).Regular 1)
    (hp : p ∈ s) (ha : p ∈ A) (hf : CAt 1 f p) (hne : fderiv ℝ f p ≠ 0)
    (box : ∀ᶠ x in 𝓝 p, x ∈ s ↔ 0 ≤ f x)
    (defines : ∀ᶠ x in 𝓝[s] p, x ∈ A ↔ f x = 0) :
    (coord s G τ).InFace A f p := /-impl-/
  InFace.of_box hs (hs.good.one.isChart Atlas.euclid_mem) hp ha hf .rfl hne box defines

lemma baseAt_coord (hs : (coord s G τ).Regular 1)
    (hp : p ∈ s) (ha : p ∈ A) (hf : CAt 1 f p)
    (pos : ∀ v, StableAttractors.Future (G p) (τ p) v → v ≠ 0 → 0 < fderiv ℝ f p v)
    (box : ∀ᶠ x in 𝓝 p, x ∈ s ↔ 0 ≤ f x)
    (defines : ∀ᶠ x in 𝓝[s] p, x ∈ A ↔ f x = 0) :
    (coord s G τ).BaseAt A p := /-impl-/ by
  have v := (hs.oriented p hp).timelike_dual
  refine ⟨f, inFace_coord hs hp ha hf ?_ box defines, (tempoAt_coord hs hp hf).mpr pos⟩
  intro e
  have b := pos _ v.future v.ne
  rw [e, zero_apply] at b
  exact lt_irrefl _ b

lemma lcAt_coord (G : X 4 → Mat 4) (τ : X 4 → X 4) (_hp : p ∈ s)
    (h : ∀ᶠ x in 𝓝 p, x ∈ closure s → x ∈ s) :
    (coord s G τ).LCAt p := /-impl-/
  local_closed_compact h

end coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
