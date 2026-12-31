module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasProduct
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTensor
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts

-- internal

/-!
# The tangent bundle

We use the `Proto` construction by assigning a reference frame at
each point, this time a point (z) in the total space of the tangent
bundle. No horizontal distribution is needed.

The constructions work for general boundary and finite regularity
(typically we require the base atlas at least C²).

* General `Proto` atlas builder: final topology of chart
  parameterizations; use chain rule to make a coherent choice
  of tangent spaces from the chart Jacobians.
* Apply to (`k≥1`) `M.tan`: from order `k+1` get order `k`,
  as is clear from explicit transitions.
* Basic tangent bundle API, e.g., in terms of plots.
* Differential as tangent bundle map; includes a proof via
  local left inverses that this preserves embeddings.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Atlas.Extensions
open _root_.Set Filter
open scoped Topology Accelerate FastAdditive
set_option autoImplicit false

/-! ## Constructing an atlas -/

namespace Proto

variable {d : ℕ} {P : Type} {B : Proto d P} {m k : ℕ∞}

-- begin internal

private structure Arrow (B : Proto d P) (k : ℕ∞) (c b : Chart d P) : Prop where
  src : B.ChartOK c
  tgt : B.ChartOK b
  op : RelOpen c.box (c.overlap b)
  reg : CNear (max 1 k) (b.coord ∘ c.pt) (c.overlap b)

variable {a c b : Chart d P} {p : P}

private theorem Valid.arrow (h : B.Valid k) (hc : c ∈ B.charts) (hb : b ∈ B.charts) :
    Arrow B k c b :=
  ⟨h.chartOK _ hc, h.chartOK _ hb, h.isOpen _ hc _ hb, h.smooth _ hc _ hb⟩

private theorem Arrow.near (h : Arrow B k c b) {x} (hx : x ∈ c.overlap b) :
    CNearAt (max 1 k) (b.coord ∘ c.pt) c.box x :=
  (h.reg _ hx).mono_of_mem_nhdsWithin (h.op.nhds hx)

private theorem Arrow.tendsto (h : Arrow B k c b) {x} (hx : x ∈ c.overlap b) :
    Tendsto (b.coord ∘ c.pt) (𝓝[c.box] x) (𝓝[b.box] (b.coord (c.pt x))) :=
  (h.near hx).tendsto hx.1 ((eventually_mem_set.mpr (h.op.nhds hx)).mono
    fun _ hy => h.tgt.maps hy.2)

-- Final topology

private theorem op_final {s : Set P}
    (hs : ∀ c ∈ B.charts, RelOpen c.box (c.box ∩ c.pt ⁻¹' s)) :
    IsOpen[B.finalTopology] s := by
  refine isOpen_iSup_iff.mpr fun ⟨c, hc⟩ => isOpen_coinduced.mpr ?_
  have := (relOpen_iff_subtype.mp (hs c hc)).2
  rw [preimage_inter, Subtype.coe_preimage_self, univ_inter] at this
  exact this

private theorem op_dom (hc : ∀ c ∈ B.charts, Arrow B k c b) :
    IsOpen[B.finalTopology] b.dom :=
  op_final fun c h => (hc c h).op

private theorem coord_cont (hc : ∀ c ∈ B.charts, Arrow B k c b) :
    letI := B.finalTopology
    ContinuousOn b.coord b.dom := by
  let := B.finalTopology
  change ContinuousOn _ _
  rw [continuousOn_open_iff (op_dom hc)]
  intro s hs
  refine op_final fun c hc' => ?_
  have ha := hc c hc'
  rw [preimage_inter, ← inter_assoc]
  exact ha.op.trans ((relOpen_of_open hs (subset_univ _)).preimage (mapsTo_univ _ _)
    ha.reg.continuousOn)

private theorem pt_cont (hc : c ∈ B.charts) :
    letI := B.finalTopology
    ContinuousOn c.pt c.box := by
  let := B.finalTopology
  refine continuousOn_iff_continuous_domRestrict.mpr ⟨fun s hs => ?_⟩
  exact isOpen_coinduced.mp (isOpen_iSup_iff.mp hs ⟨c, hc⟩)

private theorem pt_cont_of (h : B.Valid m)
    (hc : B.ChartOK c) (ha : ∀ b ∈ B.charts, Arrow B k c b) :
    letI := B.finalTopology
    ContinuousOn c.pt c.box := by
  let := B.finalTopology
  intro x hx
  obtain ⟨b, hb, hp⟩ := h.cover _ (hc.sub (hc.inv_maps hx))
  have ar := ha b hb
  have ho : x ∈ c.overlap b := ⟨hx, hp⟩
  have ht := (pt_cont hb _ (ar.tgt.maps hp)).tendsto.comp (ar.tendsto ho)
  rw [ar.tgt.left hp] at ht
  exact ht.congr' ((eventually_mem_set.mpr (ar.op.nhds ho)).mono fun _ hy => ar.tgt.left hy.2)

private theorem Valid.image_mem (h : B.Valid k) (hc : c ∈ B.charts) (hp : p ∈ c.dom)
    {s} (hs : s ∈ 𝓝[c.box] (c.coord p)) :
    letI := B.finalTopology
    c.pt '' s ∈ 𝓝 p := by
  let := B.finalTopology
  have ha := fun b hb => h.arrow (c := b) hb hc
  have hC := h.chartOK _ hc
  have ht := (coord_cont ha _ hp).tendsto_nhdsWithin hC.maps
  change _ ∈ 𝓝 p
  rw [← (op_dom ha).nhdsWithin_eq hp]
  exact le_map_of_right_inverse hC.left.eqOn.evWithin ht (image_mem_map hs)

private theorem Valid.op_full (h : B.Valid k) {s} (hs : B.pts ⊆ s) :
    IsOpen[B.finalTopology] s := by
  refine op_final fun c hc => ?_
  have hC := h.chartOK _ hc
  rw [inter_eq_self_of_subset_left (show c.box ⊆ c.pt ⁻¹' s from
    fun _ hx => hs (hC.sub (hC.inv_maps hx)))]
  exact relOpen_self

private theorem Valid.op_single (h : B.Valid k) (hp : p ∉ B.pts) :
    IsOpen[B.finalTopology] ({p} : Set P) := by
  refine op_final fun c hc => ?_
  have hC := h.chartOK _ hc
  have : c.box ∩ c.pt ⁻¹' {p} = ∅ :=
    eq_empty_of_forall_notMem fun x ⟨hx, (he : c.pt x = p)⟩ =>
      hp (he ▸ hC.sub (hC.inv_maps hx))
  rw [this]
  exact relOpen_empty

private theorem Valid.final_t2 (h : B.Valid k) : @T2Space P B.finalTopology := by
  let := B.finalTopology
  refine t2Space_iff_nhds.mpr fun p q hn => ?_
  by_cases hp : p ∈ B.pts
  · by_cases hq : q ∈ B.pts
    · obtain ⟨c, hc, hpc⟩ := h.cover p hp
      obtain ⟨b, hb, hqb⟩ := h.cover q hq
      have hC := h.chartOK _ hc
      have hB := h.chartOK _ hb
      obtain ⟨u, hu, v, hv, hd⟩ := h.sep _ hc _ hb _ (hC.maps hpc) _ (hB.maps hqb)
        (by rwa [hC.left hpc, hB.left hqb])
      exact ⟨_, h.image_mem hc hpc hu, _, h.image_mem hb hqb hv, hd⟩
    · exact ⟨B.pts, (h.op_full Subset.rfl).mem_nhds hp,
        {q}, (h.op_single hq).mem_nhds rfl, disjoint_singleton_right.mpr hq⟩
  · have hs : B.pts ⊆ {p}ᶜ := fun _ hx (he : _ = p) => hp (he ▸ hx)
    exact ⟨{p}, (h.op_single hp).mem_nhds rfl,
      _, (h.op_full hs).mem_nhds hn.symm, disjoint_compl_right⟩

-- end internal

theorem Valid.topology_eq (h : B.Valid k) : B.atlas.topo = B.finalTopology := /-impl-/ by
  change B.protectedTopology.val = _
  rw [protectedTopology, dite_eq_left h.final_t2]

theorem Valid.isOpen_pts (h : B.Valid k) : IsOpen B.atlas.pts := /-impl-/ by
  rw [h.topology_eq]
  exact h.op_full Subset.rfl

-- begin internal
-- Jacobian cocycle and reference frames.

private def J (c b : Chart d P) (p : P) :=
  eJac c.box (b.coord ∘ c.pt) (c.coord p)

private theorem Arrow.over (h : Arrow B k c b) (hc : p ∈ c.dom) (hb : p ∈ b.dom) :
    c.coord p ∈ c.overlap b :=
  ⟨h.src.maps hc, show c.pt (c.coord p) ∈ b.dom by rwa [h.src.left hc]⟩

private theorem Arrow.mul (h : Arrow B k a c) (g : Arrow B m c b)
    (ha : p ∈ a.dom) (hc : p ∈ c.dom) (hb : p ∈ b.dom) :
    (J c b p).mm (J a c p) = J a b p := by
  have hx := h.over ha hc
  have ht := h.tendsto hx
  rw [h.src.left ha] at ht
  refine (((g.near (g.over hc hb)).of_le (le_max_left ..)).eJac_chain
    ((h.near hx).of_le (le_max_left ..)) h.src.thick hx.1 ht).symm.trans ?_
  exact eJac_congr ((eventually_mem_set.mpr (h.op.nhds hx)).mono fun _ hy =>
    congrArg b.coord (g.src.left hy.2))

private theorem Arrow.det (h : Arrow B k c b) (g : Arrow B m b c)
    (hc : p ∈ c.dom) (hb : p ∈ b.dom) : (J c b p).det ≠ 0 := by
  refine Mat.det_ne_of_left_inv ((h.mul g hc hb hc).trans ?_)
  rw [← eJac_id h.src.thick (h.src.maps hc)]
  exact eJac_congr h.src.right.eqOn.evWithin

private theorem Valid.ref (h : B.Valid m) (hp : p ∈ B.pts) :
    B.refChart p ∈ B.charts ∧ p ∈ (B.refChart p).dom :=
  Classical.epsilon_spec (h.cover p hp)

private theorem Arrow.compat {l} (g : Arrow B k c b) (h : B.Valid m)
    (hc : ∀ a ∈ B.charts, Arrow B l a c)
    (hc' : ∀ a ∈ B.charts, Arrow B l c a) :
    (B.framed c).Compat (B.framed b) k := by
  intro p hpc hpb
  refine ⟨g.near (g.over hpc hpb), ?_⟩
  obtain ⟨ha, hpa⟩ := h.ref (g.src.sub hpc)
  have hd := (hc _ ha).det (hc' _ ha) hpa hpc
  change J c b p = (J (B.refChart p) b p).mm (J (B.refChart p) c p).inv
  rw [← (hc _ ha).mul g hpa hpc hpb, Mat.mm_assoc, Mat.mm_inv hd, Mat.mm_one]

-- end internal

/-- Criterion for an additional chart to be compatible. -/
theorem Valid.isChart (h : B.Valid m) {c : Chart d P} (hc : B.ChartOK c)
    (hb : ∀ b ∈ B.charts,
      RelOpen c.box (c.overlap b) ∧ RelOpen b.box (b.overlap c) ∧
      CNear (max 1 k) (b.coord ∘ c.pt) (c.overlap b) ∧
      CNear (max 1 k) (c.coord ∘ b.pt) (b.overlap c)) :
    B.atlas.IsChart k (B.framed c) := /-impl-/ by
  have hin : ∀ b ∈ B.charts, Arrow B k b c := fun b h' =>
    ⟨h.chartOK _ h', hc, (hb b h').2.1, (hb b h').2.2.2⟩
  have hout : ∀ b ∈ B.charts, Arrow B k c b := fun b h' =>
    ⟨hc, h.chartOK _ h', (hb b h').1, (hb b h').2.2.1⟩
  constructor
  · rw [h.topology_eq]
    let := B.finalTopology
    change (B.framed c).Valid B.pts
    refine ⟨⟨hc.maps, hc.inv_maps, hc.left, hc.right,
      (coord_cont hin :), (pt_cont_of h hc hout :)⟩,
      (relOpen_of_open (op_dom hin) hc.sub :), hc.thick, fun p hp => ?_⟩
    obtain ⟨ha, hpa⟩ := h.ref (hc.sub hp)
    exact (hin _ ha).det (hout _ ha) hpa hp
  · rintro _ ⟨b, h', rfl⟩
    exact (hin b h').compat h (fun _ ha => h.arrow ha h') (fun _ ha => h.arrow h' ha)
  · rintro _ ⟨b, h', rfl⟩
    exact (hout b h').compat h hin hout

/-- Atlas constructed from unframed charts. -/
theorem Valid.good (h : B.Valid k) : B.atlas.Good k := /-impl-/ by
  have hC : ∀ c ∈ B.charts, B.atlas.IsChart k (B.framed c) :=
    fun c hc => h.isChart (h.chartOK _ hc) fun _ hb =>
      ⟨h.isOpen _ hc _ hb, h.isOpen _ hb _ hc, h.smooth _ hc _ hb, h.smooth _ hb _ hc⟩
  constructor
  · intro p hp
    obtain ⟨c, hc, hp⟩ := h.cover p hp
    exact ⟨_, ⟨c, hc, rfl⟩, hp⟩
  · rintro _ ⟨c, hc, rfl⟩; exact (hC _ hc).toValid
  · rintro _ ⟨c, hc, rfl⟩; exact (hC _ hc).to_compat

end Proto

/-! ## Tangent bundle atlas -/

namespace Atlas

variable {d e a : ℕ} {M : Atlas d} {N : Atlas e} {L : Atlas a}
  {k i j m n l : ℕ∞}
  {p : M} {c : Chart d M} {b : Chart e N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E}
  {u : E → M} {r : M → E} {f : M → N} {g : N → L}

variable {z : M.TanPt}

@[ext] theorem TanPt.ext {z w : M.TanPt} (hp : z.base = w.base) (hv : z.vec = w.vec) :
    z = w := by cases z; cases w; cases hp; cases hv; rfl

@[simp] theorem mem_tan : z ∈ M.tan.pts ↔ z.base ∈ M.pts := Iff.rfl

@[simp] theorem tanChart_dom :
    (M.tanChart c).dom = {z | z.base ∈ c.dom} := rfl

@[simp] theorem tanChart_box :
    (M.tanChart c).box = {x | X.fst x ∈ c.box} := rfl

@[simp] theorem tanChart_coord (z) :
    (M.tanChart c).coord z =
      X.append (c.coord z.base) ((c.jac z.base).mv z.vec) := rfl

@[simp] theorem tanChart_pt (x) :
    (M.tanChart c).pt x =
      ⟨c.pt (X.fst x), (c.jac (c.pt (X.fst x))).inv.mv (X.snd x)⟩ := rfl

theorem tanChart_mem (hc : c ∈ M.charts) : M.tanChart c ∈ M.tan.charts := /-impl-/
  ⟨c, hc, rfl⟩

-- begin internal

private theorem raw_ok (hc : c.Valid M.pts) : M.tanProto.ChartOK (M.tanRaw c) := by
  constructor
  · exact fun _ hz => hc.mem hz
  · intro z hz
    simpa only [tanRaw, mem_ofPred, X.fst_append] using hc.maps hz
  · exact fun _ hx => hc.inv_maps hx
  · intro z hz
    simp only [tanRaw, X.fst_append, X.snd_append, hc.left hz, Mat.inv_mv_mv (hc.det _ hz)]
  · intro x hx
    simp only [tanRaw, hc.right hx, Mat.mv_inv_mv (hc.det _ (hc.inv_maps hx)), X.append_fst_snd]
  · have h := (hc.thick.prod thick_univ).homeomorph_preimage
      (X.appendEquiv d d).symm.toHomeomorph
    rw [prod_univ] at h
    exact h

private abbrev cyl (U : Set (X d)) : Set (X (d+d)) := X.fst ⁻¹' U

private theorem cyl_tendsto {U : Set (X d)} {x : X (d+d)} :
    Tendsto X.fst (𝓝[cyl U] x) (𝓝[U] (X.fst x)) :=
  X.continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hx => hx)

private theorem raw_arrow {b : Chart d M} (hc : c.Valid M.pts) (hb : b.Valid M.pts)
    (h : c.Compat b (k+1)) (hk : 1 ≤ k) :
    Proto.Arrow M.tanProto k (M.tanRaw c) (M.tanRaw b) := by
  refine ⟨raw_ok hc, raw_ok hb, ⟨inter_subset_left, ?_⟩, ?_⟩
  · intro x hx
    exact cyl_tendsto ((hc.overlap_relOpen hb).nhds hx)
  · intro x hx
    rw [max_eq_right hk]
    have hx' : X.fst x ∈ c.overlap b := hx
    have hf := (h.overlap_near hc _ hx').of_le le_self_add
    have hj := h.transJac_reg hc hb _ hx'
    have hf' := hf.chain' (cNearAt_clm (X.fstL d d)) (cyl_tendsto (x := x))
    have hj' := hj.chain' (cNearAt_clm (X.fstL d d)) (cyl_tendsto (x := x))
    have := hf'.xappend (hj'.mv (cNearAt_clm (X.sndL d d)))
    simp only [Function.comp_apply, Chart.transJac, Mat.mm_mv] at this
    exact this

private theorem sep_of {Y : Type} [TopologicalSpace Y] [T2Space Y] {P : Type}
    {c b : Chart d P} {x y} (f : P → Y)
    (h : f (c.pt x) ≠ f (b.pt y))
    (hc : ContinuousWithinAt (f ∘ c.pt) c.box x)
    (hb : ContinuousWithinAt (f ∘ b.pt) b.box y) :
    ∃ u ∈ 𝓝[c.box] x, ∃ v ∈ 𝓝[b.box] y, Disjoint (c.pt '' u) (b.pt '' v) := by
  obtain ⟨u, v, hu, hv, hd⟩ := t2_separation_nhds h
  exact ⟨_, hc hu, _, hb hv, (hd.preimage f).mono
    (image_preimage_subset _ (f ⁻¹' u)) (image_preimage_subset _ (f ⁻¹' v))⟩

private theorem raw_base (hc : c.Valid M.pts) {x} (hx : x ∈ (M.tanRaw c).box) :
    ContinuousWithinAt (TanPt.base ∘ (M.tanRaw c).pt) (M.tanRaw c).box x :=
  (hc.inv_cont _ hx).tendsto.comp cyl_tendsto

private theorem tan_valid (hM : M.Good (k+1)) (hk : 1 ≤ k) : M.tanProto.Valid k := by
  have ha := fun {c b} hc hb => raw_arrow (c := c) (b := b)
    (hM.valid hc) (hM.valid hb) (hM.compat hc hb) hk
  constructor
  · intro z hz
    obtain ⟨c, hc, hp⟩ := hM.cover z.base hz
    exact ⟨_, ⟨c, hc, rfl⟩, hp⟩
  · rintro _ ⟨c, hc, rfl⟩; exact raw_ok (hM.valid hc)
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩; exact (ha hc hb).op
  · rintro _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩; exact (ha hc hb).reg
  -- Separation via ordinary charts (same base point) or base projections.
  rintro _ ⟨c, hc, rfl⟩ _ ⟨b, hb, rfl⟩ x hx y hy hn
  let B := M.tanRaw b
  let C := M.tanRaw c
  by_cases he : (C.pt x).base = (B.pt y).base
  · have g := ha hc hb
    have hp := g.tgt.inv_maps hy
    have hp' : C.pt x ∈ B.dom := show _ ∈ b.dom from he.symm ▸ hp
    exact sep_of B.coord (g.tgt.left.injOn.ne hp' hp hn)
      ((g.near ⟨hx, hp'⟩).continuousWithinAt hx)
      (((ha hb hb).near ⟨hy, hp⟩).continuousWithinAt hy)
  · exact sep_of TanPt.base he (raw_base (hM.valid hc) hx) (raw_base (hM.valid hb) hy)

private theorem tan_charts_eq :
    M.tanProto.atlas.charts = M.tan.charts :=
  image_image ..

private theorem tan_eq : M.tan = M.tanProto.atlas := by
  change _ = { M.tan with charts := M.tanProto.atlas.charts }
  rw [tan_charts_eq]

-- end internal

/-- The tangent bundle atlas. -/
theorem Good.tan (hM : M.Good (k+1)) (hk : 1 ≤ k) : M.tan.Good k := /-impl-/ by
  rw [tan_eq]
  exact (tan_valid hM hk).good

theorem Open.tan (ho : M.Open) : M.tan.Open := /-impl-/ by
  rintro _ ⟨c, hc, rfl⟩
  exact (ho _ hc).preimage X.continuous_fst

theorem Good.tan_open_pts (hM : M.Good 2) : IsOpen M.tan.pts := /-impl-/
  (tan_valid (k := 1) hM le_rfl).isOpen_pts

theorem IsChart.tan (hc : M.IsChart (k+1) c) (hM : M.Good 2) (hk : 1 ≤ k) :
    M.tan.IsChart k (M.tanChart c) := /-impl-/ by
  have hv := tan_valid (k := 1) hM le_rfl
  have hC : M.tanProto.atlas.IsChart k (M.tanChart c) := by
    refine hv.isChart (raw_ok hc.toValid) ?_
    rintro _ ⟨b, hb, rfl⟩
    have a := raw_arrow hc.toValid (hM.valid hb) (hc.to_compat hb) hk
    have a' := raw_arrow (hM.valid hb) hc.toValid (hc.from_compat hb) hk
    exact ⟨a.op, a'.op, a.reg, a'.reg⟩
  exact ⟨hC.toValid, fun _ hb => hC.from_compat (tan_charts_eq.symm ▸ hb),
    fun _ hb => hC.to_compat (tan_charts_eq.symm ▸ hb)⟩

-- begin internal

private theorem int_box :
    (M.tanChart c).coord z ∈ interior (M.tanChart c).box ↔
    c.coord z.base ∈ interior c.box := by
  have ho : IsOpenMap (@X.fst d d) :=
    isOpenMap_fst.comp (X.appendEquiv d d).symm.toHomeomorph.isOpenMap
  change _ ∈ interior (X.fst ⁻¹' c.box) ↔ _
  rw [← ho.preimage_interior_eq_interior_preimage X.continuous_fst]
  simp

-- end internal

theorem interior_tan_iff (_hM : M.Good 2) :
    M.tan.Interior z ↔ M.Interior z.base := /-impl-/ by
  constructor
  · intro h
    exact ⟨h.1, fun _ hc hp => int_box.mp (h.2 (tanChart_mem hc) hp)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ hp
    exact int_box.mpr (h.2 hc hp)

/-! ## Plots -/

/-- Convergence of tangent vectors, in terms of convergence of the
base points (within `M.pts`) and the components in a chart. -/
theorem tendsto_tan_iff (hM : M.Good 2) (hc : M.IsChart 2 c)
    {α : Type*} {l : Filter α} {f : α → M.TanPt} (hp : z.base ∈ c.dom) :
    Tendsto f l (𝓝 z) ↔
      Tendsto (fun i => (f i).base) l (𝓝[M.pts] z.base) ∧
      Tendsto (fun i => (c.jac (f i).base).mv (f i).vec) l
        (𝓝 ((c.jac z.base).mv z.vec)) := /-impl-/ by
  have hz : z ∈ (M.tanChart c).dom := hp
  rw [← hM.tan_open_pts.nhdsWithin_eq (mem_tan.mpr (hc.mem hp)),
    (hc.tan hM (le_refl 1)).tendsto_iff hz, hc.tendsto_iff hp, and_assoc]
  let v (w : M.TanPt) := (c.coord w.base, (c.jac w.base).mv w.vec)
  exact and_congr Iff.rfl ((X.appendEquiv d d).isometry.tendsto_nhds_iff.symm.trans
    (Prod.tendsto_iff (v ∘ f) (v z)))

section
variable {z : E → M.TanPt}

/-- Plot germ in tangent bundle: plot on base, regular components in charts. -/
theorem plotAt_tan_iff (hM : M.Good 2) (hx : x ∈ s) :
    M.tan.PlotAt k z s x ↔ M.PlotAt k (fun y => (z y).base) s x ∧
      ∀ ⦃c⦄, c ∈ M.charts → (z x).base ∈ c.dom →
        CNearAt k (fun y => (c.jac (z y).base).mv (z y).vec) s x := /-impl-/ by
  constructor
  · intro h
    refine ⟨⟨h.mem, ?_, ?_⟩, ?_⟩
    · obtain ⟨c, hc, hp⟩ := hM.cover (z x).base (h.mem_pts hx)
      exact ((tendsto_tan_iff hM (hM.isChart hc) hp).mp h.cont).1.mono_right nhdsWithin_le_nhds
    · exact fun _ hc hp => (h.reg (tanChart_mem hc) hp).of_xappend.1
    · exact fun _ hc hp => (h.reg (tanChart_mem hc) hp).of_xappend.2
  · rintro ⟨h, hv⟩
    refine ⟨h.mem, ?_, ?_⟩
    · obtain ⟨c, hc, hp⟩ := hM.cover _ (h.mem_pts hx)
      exact (tendsto_tan_iff hM (hM.isChart hc) hp).mpr
        ⟨h.tendsto, (hv hc hp).continuousWithinAt hx⟩
    · rintro _ ⟨c, hc, rfl⟩ hp
      exact (h.reg hc hp).xappend (hv hc hp)

theorem plot_tan_iff (hM : M.Good 2) :
    M.tan.Plot k z s ↔ M.Plot k (fun y => (z y).base) s ∧
      ∀ x ∈ s, ∀ ⦃c⦄, c ∈ M.charts → (z x).base ∈ c.dom →
        CNearAt k (fun y => (c.jac (z y).base).mv (z y).vec) s x := /-impl-/ by
  rw [plot_iff, plot_iff]
  rw [forall₂_congr fun x hx => plotAt_tan_iff hM (x := x) hx]
  simp only [forall_and]

theorem plotAt_tan_chart (hM : M.Good 2) (hc : M.IsChart (k+1) c) (hx : x ∈ s) (hk : 1 ≤ k)
    (hp : (z x).base ∈ c.dom) :
    M.tan.PlotAt k z s x ↔
      M.PlotAt k (fun y => (z y).base) s x ∧
        CNearAt k (fun y => (c.jac (z y).base).mv (z y).vec) s x := /-impl-/ by
  refine ⟨fun hz => ⟨((plotAt_tan_iff hM hx).mp hz).1, ?_⟩, ?_⟩
  · exact (hz.in_chart (hM.tan (le_refl 1)) (hc.tan hM hk) hx hp).of_xappend.2
  · rintro ⟨h, hv⟩
    exact PlotAt.of_chart (hc.tan hM hk) hx (h.tendsto (hc.isOpen.nhds hp))
      ((h.in_chart hM (hc.of_le le_self_add) hx hp).xappend hv)

theorem PlotAt.base (hz : M.tan.PlotAt k z s x) (hM : M.Good 2) (hx : x ∈ s) :
    M.PlotAt k (fun y => (z y).base) s x := /-impl-/
  ((plotAt_tan_iff hM hx).mp hz).1

theorem Plot.base (hz : M.tan.Plot k z s) (hM : M.Good 2) :
    M.Plot k (fun y => (z y).base) s := /-impl-/
  ((plot_tan_iff hM).mp hz).1

end

theorem Good.map_base (hM : M.Good (k+1)) (hk : 1 ≤ k) :
    M.tan.Map M k TanPt.base := /-impl-/
  (map_iff_plots (hM.tan hk)).mpr fun _ hc => ((hM.tan hk).isChart hc).plot_pt.base
    (hM.of_le (add_le_add_left hk 1))

/-- Vector fields are sections of the tangent bundle. -/
theorem map_tan_section_iff (hM : M.Good (k+1)) (hk : 1 ≤ k) {v : M → X d} :
    M.Map M.tan k (fun p => ⟨p, v p⟩) ↔ M.Vector k v := /-impl-/ by
  have h₂ : M.Good 2 := hM.of_le (add_le_add_left hk 1)
  rw [map_iff_plots hM]
  refine forall₂_congr fun c hc => ?_
  rw [plot_iff]
  unfold CNear
  refine forall₂_congr fun x hx => ?_
  rw [plotAt_tan_chart h₂ (hM.isChart hc) hx hk ((hM.valid hc).inv_maps hx)]
  exact and_iff_right (((hM.isChart hc).plot_pt.plotAt hx).of_le le_self_add)

theorem PlotAt.vel_lift (hu : M.PlotAt (k+1) u s x) {v : E → E}
    (hv : CNearAt k v s x) (hM : M.Good 2) (hs : Thick s) (hx : x ∈ s) :
    M.tan.PlotAt k (fun y => ⟨u y, M.vel s u y (v y)⟩) s x := /-impl-/ by
  refine (plotAt_tan_iff hM hx).mpr ⟨hu.of_le le_self_add, fun c hc hp => ?_⟩
  refine (((hu.reg hc hp).eDeriv_reg hs).clm_apply hv).congr ?_
  filter_upwards [(hu.of_le (one_le_step _)).eventually hM.one hx, self_mem_nhdsWithin,
    hu.tendsto ((hM.valid hc).isOpen.nhds hp)] with y hyu hy hyc
  exact (hyu.eDeriv_chart hM (hM.isChart hc) hs hy hyc _).symm

theorem Plot.vel_lift (hu : M.Plot (k+1) u s) {v : E → E}
    (hv : CNear k v s) (hM : M.Good 2) (hs : Thick s) :
    M.tan.Plot k (fun y => ⟨u y, M.vel s u y (v y)⟩) s := /-impl-/
  plot_iff.mpr fun _ hx => (hu.plotAt hx).vel_lift (hv _ hx) hM hs hx

theorem plotAt_tan_euclid {U : Set (X d)} (hU : Thick U)
    {z : E → (euclid U).TanPt} (hx : x ∈ s) :
    (euclid U).tan.PlotAt k z s x ↔
      (∀ᶠ y in 𝓝[s] x, (z y).base ∈ U) ∧
      CNearAt k (fun y => ((z y).base : X d)) s x ∧
      CNearAt k (fun y => (z y).vec) s x := /-impl-/ by
  rw [plotAt_tan_iff (good_euclid hU) hx, plotAt_euclid hx, and_assoc]
  refine and_congr_right fun hm => and_congr_right fun _ => ?_
  constructor
  · intro h
    simpa using h euclid_mem (hm.self_of_nhdsWithin hx)
  · rintro h _ rfl _
    simpa using h

theorem plot_tan_euclid {U : Set (X d)} (hU : Thick U)
    {z : E → (euclid U).TanPt} :
    (euclid U).tan.Plot k z s ↔
      MapsTo (fun y => (z y).base) s U ∧
      CNear k (fun y => ((z y).base : X d)) s ∧
      CNear k (fun y => (z y).vec) s := /-impl-/ by
  rw [plot_iff]
  rw [forall₂_congr fun x hx => plotAt_tan_euclid hU (x := x) hx]
  simp only [forall_and]
  exact and_congr ⟨fun h _ hx => (h _ hx).self_of_nhdsWithin hx, fun h _ _ => h.evWithin⟩ Iff.rfl

/-! ## Differentials as maps -/

-- begin internal

private theorem tan_fst_tendsto (c : Chart d M) (z : M.TanPt) :
    Tendsto X.fst (𝓝[(M.tanChart c).box] ((M.tanChart c).coord z))
      (𝓝[c.box] (c.coord z.base)) := by
  simpa using! cyl_tendsto (U := c.box) (x := (M.tanChart c).coord z)

private theorem cyl_coord_near (z : M.TanPt) {F : X d → E}
    (h : CNearAt k F c.box (c.coord z.base)) :
    CNearAt k (F ∘ X.fst) (M.tanChart c).box ((M.tanChart c).coord z) :=
  h.chain' (cNearAt_clm (X.fstL d d)) (tan_fst_tendsto c z)

-- end internal

theorem FuncAt.deriv_tan (hr : M.FuncAt (k+1) r z.base) (hM : M.Good m) :
    M.tan.FuncAt k (fun z => M.deriv r z.base z.vec) z := /-impl-/ by
  rintro _ ⟨c, hc, rfl⟩ hp
  have g := hM.isChart hc
  refine ((cyl_coord_near z ((hr hc hp).eDeriv_reg g.thick)).clm_apply
    (cNearAt_clm (X.sndL d d))).congr ?_
  have ht := (g.pt_tendsto' hp).comp (tan_fst_tendsto c z)
  filter_upwards [ht.eventually ((hr.of_le (one_le_step k)).eventually hM.one (g.mem hp)),
    self_mem_nhdsWithin] with y hr hy
  have := hr.eDeriv_chart hM g (g.inv_maps hy) (X.snd y)
  rw [Function.comp_apply, g.right hy] at this
  exact this.symm

-- begin internal

private def tanFunc (r : M → X e) (z : M.TanPt) :=
  X.append (r z.base) (M.deriv r z.base z.vec)

private theorem FuncAt.tanFunc {r : M → X e} (hr : M.FuncAt (k+1) r z.base) (hM : M.Good m) :
    M.tan.FuncAt k (tanFunc r) z := by
  rintro _ ⟨c, hc, rfl⟩ hp
  exact (cyl_coord_near z ((hr hc hp).of_le le_self_add)).xappend
    (hr.deriv_tan hM (tanChart_mem hc) hp)

-- end internal

/-- Regularity of the differential as a map on tangent bundles.
Check in target tangent charts, where we simply have to take the
differential of each component (`tanFunc`). -/
theorem MapAt.tan (hf : M.MapAt N (k+1) f z.base)
    (hM : M.Good 2) (hN : N.Good 2) (hz : z ∈ M.tan.pts) :
    M.tan.MapAt N.tan k (M.tanMap N f) z := /-impl-/ by
  have ht := hM.tan (le_refl 1)
  have hbase := ((hM.map_base (le_refl 1)).mapAt hz).tendsto
  have hr : ∀ b ∈ N.charts, f z.base ∈ b.dom →
      M.tan.FuncAt k ((N.tanChart b).coord ∘ M.tanMap N f) z := by
    intro b hb hq
    have g := hN.isChart hb
    refine (((mapAt_iff_func.mp hf).2 b hb hq).tanFunc hM).congr ht ?_
    filter_upwards [hbase self_mem_nhdsWithin,
      hbase.eventually ((hf.of_le (one_le_step k)).eventually hM.one hN.one hz),
      hf.tendsto.comp hbase (g.dom_mem hq)] with w hw hf hq'
    change f w.base ∈ b.dom at hq'
    have he := (g.one.funcAt_coord hq').deriv_comp hf hM hN hw w.vec
    rw [g.deriv_coord hN hq'] at he
    rw [tanFunc, he]
    rfl
  rw [mapAt_iff_func]
  constructor
  · obtain ⟨b, hb, hq⟩ := hN.cover _ (hf.mem_pts hz)
    have g := hN.isChart hb
    have hp : M.tanMap N f z ∈ (N.tanChart b).dom := hq
    exact ((g.tan hN (le_refl 1)).tendsto_iff hp).mpr
      ⟨hf.tendsto.comp hbase (g.dom_mem hq), (hr _ hb hq).continuousWithinAt ht hz⟩
  · rintro _ ⟨b, hb, rfl⟩; exact hr _ hb

theorem Map.tan (hf : M.Map N (k+1) f) (hM : M.Good 2) (hN : N.Good 2) :
    M.tan.Map N.tan k (M.tanMap N f) := /-impl-/
  (map_iff (hM.tan (le_refl 1))).mpr fun _ hz => (hf.mapAt hz).tan hM hN hz

theorem MapAt.tanMap_comp (hg : N.MapAt L 1 g (f z.base))
    (hf : M.MapAt N 1 f z.base)
    (hM : M.Good m) (hN : N.Good n) (hL : L.Good l) (hz : z ∈ M.tan.pts) :
    M.tanMap L (g ∘ f) z = N.tanMap L g (M.tanMap N f z) := /-impl-/ by
  refine TanPt.ext rfl ?_
  dsimp only [tanMap]
  rw [hg.diff_comp hf hM hN hL hz, Mat.mm_mv]

theorem tanMap_id (hM : M.Good m) (hz : z ∈ M.tan.pts) :
    M.tanMap M id z = z := /-impl-/ by
  refine TanPt.ext rfl ?_
  dsimp only [tanMap]
  rw [diff_id hM hz, Mat.one_mv]

-- begin internal

/-- For an immersion, one can locally recover tangent coordinates from
the output of `tanMap` by taking the differential of a local left inverse.
Note the `∀ v` (without localizing in the fibers). -/
private theorem tan_left (hf : M.MapAt N 2 f z.base) (hM : M.Good 2) (hN : N.Good 2)
    (hc : M.IsChart 2 c) (hp : z.base ∈ c.dom)
    (hd : Function.Injective (M.diff N f z.base).mv) :
    ∃ R : N.TanPt → X (d+d), N.tan.FuncAt 1 R (M.tanMap N f z) ∧
      ∀ᶠ q in 𝓝[M.pts] z.base, ∀ v,
        R (M.tanMap N f ⟨q, v⟩) = (M.tanChart c).coord ⟨q, v⟩ := by
  have hk : (1 : ℕ∞) ≤ 2 := one_le_step 1
  obtain ⟨r, hr, he⟩ := hf.left_chart_finite hM hN hc hp hd hk (by simp)
  refine ⟨tanFunc r, FuncAt.tanFunc hr hN, ?_⟩
  filter_upwards [hf.eventually hM hN (hc.mem hp),
    hf.tendsto.eventually (hr.eventually hN (hf.mem_pts (hc.mem hp))),
    eventually_eventually_nhdsWithin.mpr he, hc.dom_mem hp]
    with q hf hr he hq v
  exact congrArg₂ X.append (he.self_of_nhdsWithin (hc.mem hq))
    ((hf.of_le hk).deriv_left (hr.of_le hk) hM hN hc hq he v)

-- end internal

theorem MapAt.tan_immersion (hf : M.MapAt N 2 f z.base)
    (hM : M.Good 2) (hN : N.Good 2) (hz : z ∈ M.tan.pts)
    (hd : Function.Injective (M.diff N f z.base).mv) :
    Function.Injective (M.tan.diff N.tan (M.tanMap N f) z).mv := /-impl-/ by
  obtain ⟨c, hc, hp⟩ := hM.exists_chart (mem_tan.mp hz)
  obtain ⟨R, hR, he⟩ := tan_left hf hM hN hc hp hd
  have g := hc.tan hM (le_refl 1)
  have hz' : z ∈ (M.tanChart c).dom := hp
  have t := hM.tan (le_refl 1)
  have he' : R ∘ M.tanMap N f =ᶠ[𝓝[M.tan.pts] z] (M.tanChart c).coord :=
    (((hM.map_base (le_refl 1)).mapAt hz).tendsto.eventually he).mono fun _ hw => hw _
  exact (hf.tan hM hN hz).immersion_of_left hR t (hN.tan (le_refl 1)) g hz' he'

/-- Differential of an embedding is itself an embedding. -/
theorem Embedding.tan (hf : M.Embedding N (k+1) f)
    (hM : M.Good 2) (hN : N.Good 2) (hk : 1 ≤ k) :
    M.tan.Embedding N.tan k (M.tanMap N f) := /-impl-/ by
  have hmap := hf.toMap.tan hM hN
  have hf' := hf.toMap.of_le (show 2 ≤ k+1 from add_le_add_left hk 1)
  refine ⟨hmap, ?_, ?_, fun _ hz => (hf'.mapAt hz).tan_immersion hM hN hz (hf.immersion _ hz)⟩
  · rintro ⟨p, u⟩ hp ⟨q, v⟩ hq he
    obtain rfl : p = q := hf.inj hp hq (congrArg TanPt.base he)
    obtain rfl : u = v := hf.immersion _ hp (congrArg TanPt.vec he)
    rfl
  -- Inverse continuity: convergence of base points, then use `tan_left`.
  intro z hz l hl ht
  obtain ⟨c, hc, hp⟩ := hM.exists_chart (mem_tan.mp hz)
  obtain ⟨R, hR, he⟩ := tan_left (z := z) (hf'.mapAt hz) hM hN hc hp (hf.immersion _ hz)
  have hq := hmap.maps hz
  rw [← hN.tan_open_pts.nhdsWithin_eq hq] at ht
  have hb : Tendsto TanPt.base l (𝓝[M.pts] z.base) :=
    hf.tendsto_of_comp hz hl (((hN.map_base (le_refl 1)).cont _ hq).tendsto.comp ht)
  have hw := (hR.continuousWithinAt (hN.tan (le_refl 1)) hq).tendsto.comp ht
  rw [show R (M.tanMap N f z) = _ from (he.self_of_nhdsWithin hz) z.vec] at hw
  rw [← tendsto_id', ← hM.tan_open_pts.nhdsWithin_eq hz,
    (hc.tan hM (le_refl 1)).tendsto_iff (p := z) hp]
  exact ⟨hb (hc.dom_mem hp), hw.congr' ((hb.eventually he).mono fun _ hw => hw _)⟩

/-! ## Evaluation -/

theorem Func.func_deriv_tan (hr : M.Func (k+1) r) (hM : M.Good 2) :
    M.tan.Func k (fun z => M.deriv r z.base z.vec) := /-impl-/
  fun _ hz => (hr _ hz).deriv_tan hM

theorem Metric.func_quad {G : M → Mat d} (h : M.Metric k G) (hM : M.Good 2) :
    M.tan.Func k (fun z => (G z.base).bil z.vec z.vec) := /-impl-/ by
  rintro z hz _ ⟨c, hc, rfl⟩ hp
  have := cyl_coord_near z (h _ hc _ ((hM.valid hc).maps hp))
  simpa only [Function.comp_def, Chart.metric, Mat.pull_bil] using!
    this.bil (cNearAt_clm (X.sndL d d)) (cNearAt_clm (X.sndL d d))

theorem Covector.func_dot {w : M → X d} (hw : M.Covector k w) (hM : M.Good 2) :
    M.tan.Func k (fun z => w z.base ⬝ᵥ z.vec) := /-impl-/ by
  rintro z hz _ ⟨c, hc, rfl⟩ hp
  have := cyl_coord_near z (hw _ hc _ ((hM.valid hc).maps hp))
  simpa only [Function.comp_def, Chart.cov, Mat.one_bil, Mat.dot_tp_mv] using!
    (cNearAt_const (c := Mat.one d)).bil (cNearAt_clm (X.sndL d d)) this

end Atlas

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
