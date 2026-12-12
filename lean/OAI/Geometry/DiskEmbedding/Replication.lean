import OAI.Geometry.DiskEmbedding.NestedDecompositions
import OAI.Topology.Shrinking.DiskCollapse

/-!
A stage pairs a torus in the model sphere with a framed region in the target. Small patches
extend the partial identification along attaching tori. Shrinkable plugs fill the gaps between
height intervals.
-/

/-! ## Model belt coordinates -/

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  OAI.Topology.InvarianceOfDomain OAI.Topology.InvarianceOfDomain.OnePointInversion
open scoped OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

abbrev ProductPlane := Topology.Cell.Plane × Topology.Cell.Plane

abbrev TorusChart := Topology.Cell.Plane × Topology.Cell.SquareCircle

abbrev CollarChart := TorusChart × ℝ

abbrev ModelSphere := OnePoint ProductPlane

@[simp] theorem dimension : Module.finrank ℝ ProductPlane = 4 := by
  simp [ProductPlane, Topology.Cell.Plane]

abbrev circleVec (x : Topology.Cell.SquareCircle) := x.val.val

@[simp] theorem norm_circleVec (x : Topology.Cell.SquareCircle) : ‖circleVec x‖ = 1 := x.prop

def squareSphereHomeo :
    Topology.Cell.SquareCircle ≃ₜ Metric.sphere (0 : Topology.Cell.Plane) 1 where
  toFun x := ⟨circleVec x, mem_sphere_zero_iff_norm.mpr x.prop⟩
  invFun x := ⟨⟨x.val, sphere_subset_closedBall x.prop⟩, mem_sphere_zero_iff_norm.mp x.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

private theorem one_lt_rank : 1 < Module.rank ℝ OAI.Topology.Cell.Plane := by
  rw [← Module.finrank_eq_rank]; norm_num [Topology.Cell.Plane]

scoped instance : PathConnectedSpace Topology.Cell.SquareCircle := by
  let _ :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere one_lt_rank
        (0 : Topology.Cell.Plane) zero_le_one)
  exact squareSphereHomeo.symm.surjective.pathConnectedSpace squareSphereHomeo.symm.continuous

def basepoint : Topology.Cell.SquareCircle :=
  squareSphereHomeo.symm ⟨(1, 0), mem_sphere_zero_iff_norm.mpr (by simp)⟩

scoped instance : Inhabited Topology.Cell.SquareCircle := ⟨basepoint⟩

abbrev logPolar (v : Topology.Cell.SquareCircle × ℝ) : OAI.Topology.Cell.Plane := Real.exp v.2 • circleVec v.1

theorem logPolar_openEmbedding : IsOpenEmbedding logPolar := polarMap_openEmbedding.comp
 ((squareSphereHomeo.prodCongr Real.expOrderIso.toHomeomorph).isOpenEmbedding)

@[simp] theorem norm_logPolar (v : Topology.Cell.SquareCircle × ℝ) :
    ‖logPolar v‖ = Real.exp v.2 := by
  rw [logPolar, norm_smul_of_nonneg (Real.exp_pos _).le, norm_circleVec, mul_one]

@[simp] theorem range_logPolar : range logPolar = {0}ᶜ := by
  change range (polarMap Topology.Cell.Plane ∘
      (squareSphereHomeo.prodCongr Real.expOrderIso.toHomeomorph)) = _
  rw [range_comp]; simp [range_polarMap]

/-- Collar coordinates with logarithmic radius in the second plane. -/
abbrev collarMap (x : CollarChart) : ModelSphere := point (x.1.1, logPolar (x.1.2, x.2))

theorem collarMap_openEmbedding : IsOpenEmbedding collarMap :=
  OnePoint.isOpenEmbedding_coe.comp ((IsOpenEmbedding.id.prodMap logPolar_openEmbedding).comp
    (Homeomorph.prodAssoc Topology.Cell.Plane Topology.Cell.SquareCircle ℝ).isOpenEmbedding)

def solidTorus : Set TorusChart := Topology.Cell.unitBox Topology.Cell.Plane ×ˢ univ

def boundaryTorus : Set TorusChart := Topology.Cell.boxBoundary Topology.Cell.Plane ×ˢ univ

@[simp] theorem mem_solidTorus (x : TorusChart) : x ∈ solidTorus ↔ ‖x.1‖ ≤ 1 :=
  (and_iff_left (mem_univ x.2)).trans mem_closedBall_zero_iff

@[simp] theorem mem_boundaryTorus (x : TorusChart) : x ∈ boundaryTorus ↔ ‖x.1‖ = 1 :=
  (and_iff_left (mem_univ x.2)).trans mem_sphere_zero_iff_norm

lemma interior_solidTorus :
    (interior solidTorus) = ball 0 1 ×ˢ (univ : Set Topology.Cell.SquareCircle) := by
  rw [solidTorus, interior_prod_eq, Topology.Cell.unitBox, interior_closedBall _ one_ne_zero,
      interior_univ]

@[simp] lemma mem_interior_solidTorus (x : TorusChart) : x ∈ interior solidTorus ↔ ‖x.1‖ < 1 :=
  interior_solidTorus ▸ (and_iff_left (mem_univ x.2)).trans mem_ball_zero_iff

lemma boundaryTorus_subset : boundaryTorus ⊆ solidTorus :=
  prod_mono sphere_subset_closedBall Subset.rfl

lemma diff_interior : solidTorus \ interior solidTorus = boundaryTorus := by
  ext x; rw [Set.mem_sdiff, mem_solidTorus, mem_interior_solidTorus, mem_boundaryTorus, not_lt]; exact le_antisymm_iff.symm

lemma compact_solidTorus : IsCompact solidTorus := (isCompact_closedBall ..).prod isCompact_univ

lemma connected_solidTorus : IsConnected solidTorus :=
  ( (convex_closedBall (0 : Topology.Cell.Plane) 1).isConnected ⟨0,
        mem_closedBall_self zero_le_one⟩).prod isConnected_univ

lemma connected_boundaryTorus : IsConnected boundaryTorus :=
  (isPathConnected_sphere one_lt_rank _ zero_le_one).isConnected.prod isConnected_univ

private theorem connected_diff_interior {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : IsPreconnected A) (v : B ⊆ A)
    (b : IsClosed B) (p : (frontier B).Nonempty) (k : IsPreconnected (frontier B)) :
      IsConnected (A \ interior B) := by
  let T := A \ interior B
  have m : frontier B ⊆ T := fun x h => ⟨v (b.frontier_subset h), h.2⟩
  refine ⟨p.mono m, ?_⟩
  apply isPreconnected_iff_subset_of_disjoint.mpr
  intro u w x y a d
  have i {u w : Set X} (x : IsOpen u) (y : IsOpen w) (a : T ⊆ u∪w) (d : T∩(u∩w)=∅)
      (e : frontier B ⊆ u) : T ⊆ u := by
    let W := w \ B
    let V := u ∪ interior B
    have P : A ⊆ V∪ W := by
      intro z h; by_cases t : z ∈ interior B; exact Or.inl (Or.inr t)
      rcases a ⟨h,t⟩ with g|g; exact Or.inl (Or.inl g)
      by_cases v : z ∈ B; exact Or.inl (Or.inl (e ⟨subset_closure v, t⟩))
      exact Or.inr ⟨g, v⟩
    have u' : A ∩ (V∩W) = ∅ := eq_empty_iff_forall_notMem.mpr (by
      rintro z ⟨u,r|r,t,f⟩; exact notMem_empty z (d ▸ (show z∈ T∩_ from ⟨⟨u,notMem_subset interior_subset f⟩,r,t⟩)); exact f (interior_subset r))
    rcases isPreconnected_iff_subset_of_disjoint.mp h V W (x.union isOpen_interior) (y.sdiff b) P u' with g|g
    · exact fun t z => (g z.1).resolve_right z.2
    obtain ⟨z, p⟩ := p; exact ( (g (sdiff_subset (m p))).2 (b.frontier_subset p)).elim
  rcases isPreconnected_iff_subset_of_disjoint.mp k u w x y (m.trans a) (subset_empty_iff.mp ((inter_subset_inter_left (u∩w) m).trans (subset_of_eq d))) with k|k
  · exact Or.inl (i x y a d k)
  exact Or.inr (i y x (union_comm u w ▸ a) (by rw [inter_comm w u]; exact d) k)

structure TorusEmbedding where
  e : TorusChart → TorusChart
  embeds : IsOpenEmbedding e

namespace TorusEmbedding

def id : TorusEmbedding := ⟨_root_.id, IsOpenEmbedding.id⟩

def comp (c d : TorusEmbedding) : TorusEmbedding := ⟨c.e ∘ d.e, c.embeds.comp d.embeds⟩

variable (c : TorusEmbedding)

abbrev solid := c.e '' solidTorus

abbrev boundary := c.e '' boundaryTorus

lemma compact_solid : IsCompact c.solid := compact_solidTorus.image c.embeds.continuous

lemma boundary_subset : c.boundary ⊆ c.solid := image_mono boundaryTorus_subset

lemma frontier_solid : frontier c.solid = c.boundary := by
  unfold frontier solid; rw [c.compact_solid.isClosed.closure_eq, interior_image _ c.embeds,
    ← image_sdiff c.embeds.injective, diff_interior]

lemma connected_complement {ι : Type*} {c : ι→TorusEmbedding}
    (h : Pairwise (Disjoint on TorusEmbedding.solid ∘ c))
    (p : ∀ i, (c i).solid ⊆ solidTorus) (I : Set ι) (b : I.Finite) :
    IsConnected (solidTorus \ ⋃ i ∈ I, interior (c i).solid) := by
  induction I, b using Set.Finite.induction_on with
  | empty => simpa using connected_solidTorus
  | @insert i s m f k =>
    rw [biUnion_insert, union_comm, ← sdiff_sdiff]
    have w : IsConnected (frontier (c i).solid) := by
      rw [(c i).frontier_solid]; exact connected_boundaryTorus.image _
        (c i).embeds.continuous.continuousOn
    refine connected_diff_interior k.isPreconnected ?_ (c i).compact_solid.isClosed w.nonempty
      w.isPreconnected
    intro x a; refine ⟨p _ a, fun t => ?_⟩
    obtain ⟨j, t, f⟩ := mem_iUnion₂.mp t; exact disjoint_left.mp (h (show i ≠ j by rintro rfl; contradiction)) a (interior_subset f)

end TorusEmbedding
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

@[ext] structure HeightInterval where
  left : ℝ
  right : ℝ
  lt : left < right

namespace HeightInterval
variable (p q : HeightInterval)

abbrev full := Icc p.left p.right

abbrev inner := Ioo p.left p.right

lemma interior_full : interior p.full = p.inner := interior_Icc

lemma left_mem : p.left ∈ p.full := ⟨le_rfl, p.lt.le⟩

lemma right_mem : p.right ∈ p.full := ⟨p.lt.le, le_rfl⟩

lemma connected_full : IsConnected p.full := isConnected_Icc p.lt.le

abbrev len := p.right-p.left

lemma len_pos : 0 < p.len := sub_pos.mpr p.lt

structure Gap (p : HeightInterval) where
  interval : HeightInterval
  lo : p.left < interval.left
  hi : interval.right < p.right
  left_bound : interval.left-p.left < (3/4)*p.len
  right_bound : p.right-interval.right < (3/4)*p.len

namespace Gap
variable {p : HeightInterval} (k : p.Gap)

def leftBand : HeightInterval := ⟨_, _, k.lo⟩

def rightBand : HeightInterval := ⟨_, _, k.hi⟩

lemma complement_bands : p.full \ (k.leftBand.full ∪ k.rightBand.full) = k.interval.inner := by
  have x := k.lo; have z := k.hi
  ext y; simp [leftBand, rightBand]; grind

lemma disjoint : Disjoint k.leftBand.full k.rightBand.full := disjoint_left.mpr fun _x t u =>
  not_le_of_gt k.interval.lt (u.1.trans t.2)

lemma bands_subset : k.leftBand.full ∪ k.rightBand.full ⊆ p.full := union_subset
  (Icc_subset_Icc le_rfl (k.interval.lt.le.trans k.hi.le)) (Icc_subset_Icc
      (k.lo.le.trans k.interval.lt.le) le_rfl)

end Gap
end HeightInterval

abbrev Split (p : HeightInterval) := Option p.Gap

namespace Split
variable {p : HeightInterval}

def bands (s : Split p) := match s with
| none => {p}
| some v => ({v.leftBand,v.rightBand}: Set HeightInterval)

def remainder (s : Split p) := ⋃ i ∈ s.bands, i.full

theorem disjoint (s : Split p) : s.bands.PairwiseDisjoint HeightInterval.full := by
  intro i x j y t; cases s with
  | none => exact False.elim (t ((mem_singleton_iff.mp x).trans (mem_singleton_iff.mp y).symm))
  | some s =>
    rcases x with h|h <;> rcases y with u|u <;> simp_all only [mem_singleton_iff] <;> subst i <;> subst j
    all_goals first | contradiction | exact s.disjoint | exact s.disjoint.symm

theorem finite (s : Split p) : s.bands.Finite := by cases s <;> simp [Split.bands]

@[simp] lemma remainder_some (v : p.Gap) :
    remainder (some v) = v.leftBand.full ∪ v.rightBand.full := by
  rw [remainder, bands, biUnion_insert, biUnion_singleton]

@[simp] lemma remainder_none : remainder (p := p) none = p.full := by
  rw [remainder, bands, biUnion_singleton]

lemma remainder_subset (s : Split p) : s.remainder ⊆ p.full := by
  cases s
  · rw [remainder_none]
  rw [remainder_some]; apply HeightInterval.Gap.bands_subset

lemma closed_remainder (s : Split p) : IsClosed s.remainder :=
  s.finite.isClosed_biUnion (fun _ _ => isClosed_Icc)

end Split

namespace TorusEmbedding
variable (c d : TorusEmbedding)

abbrev map (r : CollarChart) : ModelSphere := collarMap (c.e r.1, r.2)

theorem map_openEmbedding : IsOpenEmbedding c.map :=
  collarMap_openEmbedding.comp (c.embeds.prodMap (IsOpenEmbedding.id (X := ℝ)))

abbrev region (A : Set ℝ) := c.map '' (solidTorus ×ˢ A)

abbrev side (A : Set ℝ) := c.map '' (boundaryTorus ×ˢ A)

lemma region_eq (A : Set ℝ) : c.region A = collarMap '' (c.solid ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(c.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : c.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩

lemma comp_region (A) : (c.comp d).region A = c.map '' (d.solid ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(d.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : d.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩

lemma comp_side (A) : (c.comp d).side A = c.map '' (d.boundary ×ˢ A) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, h, rfl⟩; exact ⟨(d.e z.1, z.2), ⟨mem_image_of_mem _ h.1, h.2⟩, rfl⟩
  rintro _ ⟨⟨b, t⟩, ⟨⟨a, v, u⟩, h⟩, rfl⟩; obtain rfl : d.e a = b := u; exact ⟨(a, t), ⟨v, h⟩, rfl⟩

variable {A B : Set ℝ}

lemma side_subset : c.side A ⊆ c.region A := image_mono (prod_mono_left boundaryTorus_subset)

lemma region_mono (h : A ⊆ B) : c.region A ⊆ c.region B := image_mono (prod_mono_right h)

lemma compact_region (h : IsCompact A) : IsCompact (c.region A) :=
  (compact_solidTorus.prod h).image c.map_openEmbedding.continuous

lemma comp_region_subset (h : d.solid ⊆ solidTorus) : (c.comp d).region A ⊆ c.region A := by
  rw [comp_region]; exact image_mono (prod_mono_left h)

lemma disjoint_outer_side (v : d.solid ⊆ interior solidTorus) :
    Disjoint ((c.comp d).region A) (c.side B) := by
  rw [comp_region]; apply disjoint_image_of_injective c.map_openEmbedding.injective
  refine disjoint_left.mpr (fun x h k => ?_)
  exact (subset_of_eq diff_interior.symm k.1).2 (v h.1)

lemma disjoint_comp {e : TorusEmbedding} (h : Disjoint d.solid e.solid) :
    Disjoint ((c.comp d).region A) ((c.comp e).region B) := by
  rw [comp_region, comp_region]; exact disjoint_image_of_injective c.map_openEmbedding.injective
    (disjoint_left.mpr (fun x v b => disjoint_left.mp h v.1 b.1))

lemma disjoint_heights (h : Disjoint A B) : Disjoint (c.region A) (c.region B) :=
  disjoint_image_of_injective c.map_openEmbedding.injective
    (disjoint_left.mpr (fun _x v b => disjoint_left.mp h v.2 b.2))

end TorusEmbedding

variable {ι : Type} [Finite ι]

structure DisjointTori (ι : Type) where
  embedding : ι → TorusEmbedding
  inside (i) : (embedding i).solid ⊆ interior solidTorus
  disjoint : Pairwise (Disjoint on TorusEmbedding.solid ∘ embedding)

namespace DisjointTori
variable (p : DisjointTori ι)

def complement := solidTorus \ ⋃ i, interior (p.embedding i).solid

omit [Finite ι] in
lemma complement_subset : p.complement ⊆ solidTorus := sdiff_subset

lemma connected_complement : IsConnected p.complement := by
  simpa [complement] using TorusEmbedding.connected_complement p.disjoint
    (fun i => (p.inside i).trans interior_subset) univ finite_univ

omit [Finite ι] in
lemma compact_complement : IsCompact p.complement :=
  compact_solidTorus.inter_right (isOpen_iUnion (fun _ => isOpen_interior)).isClosed_compl

omit [Finite ι] in
lemma outer_subset : boundaryTorus ⊆ p.complement := by
  rw [← diff_interior]
  intro x h; refine ⟨h.1, fun u => ?_⟩; obtain ⟨i, t⟩ := mem_iUnion.mp u; exact h.2 (p.inside _ (interior_subset t))

omit [Finite ι] in
lemma inter_solid (i) : p.complement ∩ (p.embedding i).solid = (p.embedding i).boundary := by
  rw [← TorusEmbedding.frontier_solid]; ext x; constructor
  · rintro ⟨⟨k, v⟩, d⟩; exact ⟨subset_closure d, fun a => v (mem_iUnion.mpr ⟨i, a⟩)⟩
  intro d; have h := (p.embedding i).compact_solid.isClosed.frontier_subset d
  refine ⟨⟨interior_subset (p.inside _ h), fun k => ?_⟩, h⟩
  obtain ⟨j, u⟩ := mem_iUnion.mp k
  by_cases s : i = j; subst j; exact d.2 u
  exact disjoint_left.mp (p.disjoint s) h (interior_subset u)

omit [Finite ι] in
lemma inner_subset (i) : (p.embedding i).boundary ⊆ p.complement :=
  (subset_of_eq (p.inter_solid i).symm).trans inter_subset_left

end DisjointTori
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

structure FramedRegion where
  carrier : Set ModelSphere
  attachingMap : Topology.Cell.SquareCircle × Topology.Cell.Disk → ModelSphere
  embedding : IsEmbedding attachingMap
  compact : IsCompact carrier
  mem_carrier (x) : attachingMap x ∈ carrier
  notMem_interior (x) : attachingMap x ∉ interior carrier

/-- A radius function on the height interval of an attaching collar. -/
structure RadiusParam (I : HeightInterval) where
  r : ℝ → ℝ
  cont : ContinuousOn r I.full
  strictMonoOn : StrictMonoOn r I.full
  pos : 0 < r I.left
  bound : r I.right < 1 -- Allow a little margin above the band.

/-- Normalized radii around the attachment. -/
noncomputable def RadiusParam.disk {I : HeightInterval} (p : RadiusParam I)
    (x : Topology.Cell.SquareCircle) {s : ℝ} (h : s ∈ I.full) :
    OAI.Topology.Cell.Disk :=
  let w := le_trans (le_of_lt p.pos) (p.strictMonoOn.monotoneOn I.left_mem h h.1)
  ⟨p.r s • circleVec x, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul_of_nonneg w, norm_circleVec, mul_one]
    exact (p.strictMonoOn.monotoneOn h I.right_mem h.2).trans p.bound.le)⟩

variable {ι : Type} [Finite ι] {H : FramedRegion} {p : HeightInterval}

structure TorusPlug (p : DisjointTori ι) (i : ι) where
  interval : HeightInterval
  shape : Set (Topology.Cell.Ball ProductPlane)
  radius : ℝ
  pos : 0 < radius
  lt_one : radius < 1
  profile : DiskCollapse.Profile shape radius
  chart : Topology.Cell.Ball ProductPlane → CollarChart
  embedding : IsEmbedding chart
  open_interior : IsOpen (chart '' Topology.Cell.ballBoundaryᶜ)
  contains_core : (p.embedding i).solid ×ˢ interval.full ⊆ chart '' shape
  inside_solid : chart '' shape ⊆ interior solidTorus ×ˢ univ
  boundary_contact : (((p.embedding i).boundary ×ˢ interval.inner) ∩ frontier (chart '' shape)).Nonempty
  controls_heights (j : ι) : (Prod.snd '' (((p.embedding j).solid ×ˢ (univ : Set ℝ)) ∩
    ((chart '' shape) \ ((p.embedding i).solid ×ˢ interval.full)))).Finite

structure InteriorBall (p : FramedRegion) where
  carrier : Set ModelSphere
  isChartBall : IsChartBall 4 carrier
  subset_interior : carrier ⊆ interior p.carrier

structure PatchData (H : FramedRegion) {p : HeightInterval} (r : RadiusParam p)
    (f : FramedRegion → Prop) (T : HeightInterval) (u : T.full ⊆ p.full) where
  Index : Type
  [fin : Finite Index]
  tori : DisjointTori Index
  patch : Set ModelSphere
  graph : Topology.CompactGraph (tori.complement ×ˢ T.full) patch
  subset_carrier : patch ⊆ H.carrier
  outer_marking (x : Topology.Cell.SquareCircle) (y : Topology.Cell.SquareCircle) (s) (h : s ∈ T.full) : graph.rel ((circleVec x, y), s) (H.attachingMap (x, r.disk y (u h)))
  outer_contact : patch \ interior H.carrier ⊆ {a | ∃ (x y : Topology.Cell.SquareCircle) (s : ℝ) (h : s∈T.full), a=H.attachingMap (x,r.disk y (u h))}
  child (i : Index) : FramedRegion
  child_valid (i : Index) : f (child i)
  childRadius (i : Index) : RadiusParam T
  inner_marking (i : Index) (x y : Topology.Cell.SquareCircle) (s) (h : s ∈ T.full) : graph.rel ((tori.embedding i).e (circleVec x, y), s)
    ((child i).attachingMap (x, (childRadius i).disk y h))
  childBall (i : Index) : InteriorBall H
  child_subset_interior (i) : (child i).carrier ⊆ interior ((childBall i).carrier)

  avoids_child_interior (i) : patch ∩ interior (child i).carrier = ∅
  plugs (i : Index) : Nonempty (TorusPlug tori i)

attribute [instance] PatchData.fin

variable (f : FramedRegion → Prop)

structure Refinement (f : FramedRegion→Prop) (H : FramedRegion) (p : HeightInterval)
    (r : RadiusParam p) (k : Split p) (δ : ℝ) where
  patchData (i : k.bands) : PatchData H r f i.val (Subset.trans (by
    exact subset_iUnion₂ (s := fun (p : HeightInterval) (_ : p ∈ k.bands) => p.full) i.val i.prop) k.remainder_subset)
  patches_disjoint : Pairwise (fun (i j : k.bands) => Disjoint (patchData i).patch (patchData j).patch)
  children_avoid_patches (i j : k.bands) (h : i ≠ j) : ∀ n : (patchData i).Index, Disjoint (((patchData i).child n).carrier) (patchData j).patch
  balls_disjoint : Pairwise (fun i j : Σ y : k.bands, (patchData y).Index => Disjoint ((patchData i.1).childBall i.2).carrier
    ((patchData j.1).childBall j.2).carrier)
  small_balls (i : k.bands) (v : (patchData i).Index) : SmallImage δ id ((patchData i).childBall v).carrier
  small_tori (i : k.bands) (v : (patchData i).Index) : SmallImage δ id ((patchData i).tori.embedding v).solid

def AdmitsRefinement : Prop := ∀ H, f H → ∀ p r k, ∀ δ > 0, Nonempty (Refinement f H p r k δ)

end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

variable {ι : Type} [Finite ι] {C : DisjointTori ι} {p : HeightInterval} {i j : ι}

namespace TorusPlug

abbrev image (h : TorusPlug C i) : Set CollarChart := h.chart '' h.shape

variable (f : TorusPlug C i)

omit [Finite ι] in
lemma compact : IsCompact f.image := f.profile.compact.image f.embedding.continuous

lemma solid_nonempty (c : TorusEmbedding) : c.solid.Nonempty := connected_solidTorus.1.image _

lemma core_nontrivial (c : TorusEmbedding) (p : HeightInterval) :
    (c.solid ×ˢ p.full).Nontrivial := by
  obtain ⟨x, h⟩ := solid_nonempty c; exact ⟨(x, p.left), ⟨h, p.left_mem⟩, (x, p.right), ⟨h, p.right_mem⟩,
    fun e => p.lt.ne (congrArg Prod.snd e)⟩

omit [Finite ι] in
lemma shrinkable_image {U : CollarChart→ModelSphere} (k : IsOpenEmbedding U) :
    Shrinkable (U '' f.image) := by
  unfold image; rw [← image_comp]
  have m := k.toIsEmbedding.comp f.embedding
  refine (Collapsible.image m f.profile.compact ?_ f.profile.avoids_boundary ?_
      (f.profile.collapsible f.pos f.lt_one)).shrinkable
  · exact ⟨Topology.Cell.center, f.profile.contains_disk _
        (by simpa [Topology.Cell.center] using f.pos.le) rfl⟩
  rw [image_comp]; exact k.isOpenMap _ f.open_interior

end TorusPlug

lemma map_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X→Y}
    {S : Set X} {x : X} (h : x ∈ frontier S) (p : IsEmbedding f) : f x ∈ frontier (f '' S) := by
  apply p.continuous.frontier_preimage_subset _
  rwa [preimage_image_eq S p.injective]

def changeHeight (e : ℝ≃ₜℝ) : CollarChart≃ₜ CollarChart := (Homeomorph.refl _).prodCongr e

private lemma changeHeight_prod (v : ℝ ≃ₜ ℝ) (B : Set TorusChart) (z : Set ℝ) :
    B ×ˢ (v '' z) = changeHeight v '' (B ×ˢ z) := by
  ext ⟨x, y⟩; change (_ ∧ _) ↔ _; constructor
  · rintro ⟨h, a, t, (u : v a = y)⟩; subst y; exact ⟨(x, a), ⟨h, t⟩, rfl⟩
  rintro ⟨⟨x', y'⟩, ⟨h, t⟩, k⟩; obtain ⟨rfl, v⟩ := Prod.mk.inj (show (x', v y') = (x, y) from k)
  exact ⟨h, y', t, v⟩

private lemma heights_changeHeight (v : ℝ ≃ₜ ℝ) (B : Set CollarChart) :
    Prod.snd '' (changeHeight v '' B) = v '' (Prod.snd '' B) := by
  rw [image_image, image_image]; rfl

structure PlacedPlug (p : HeightInterval) {C : DisjointTori ι} {i : ι} (f : TorusPlug C i) where
  gap : HeightInterval.Gap p
  heightMap : ℝ ≃ₜ ℝ
  image_interval : gap.interval.full = heightMap '' f.interval.full

namespace PlacedPlug
variable {f : TorusPlug C i} (v : PlacedPlug p f)

abbrev core := (C.embedding i).solid ×ˢ v.gap.interval.full

abbrev image := changeHeight v.heightMap '' f.image

omit [Finite ι] in
lemma contains_core : v.core ⊆ v.image := by
  unfold core image; rw [v.image_interval, changeHeight_prod]; exact image_mono f.contains_core

omit [Finite ι] in
lemma compact : IsCompact v.image := f.compact.image (changeHeight _).continuous

omit [Finite ι] in
lemma inside_solid (a) (h : a ∈ v.image) : a.1 ∈ interior solidTorus := by
  obtain ⟨t, u, rfl⟩ := h; exact (f.inside_solid u).1

omit [Finite ι] in

lemma boundary_contact :
    ∃ x ∈ v.core, x ∈ (C.embedding i).boundary ×ˢ v.gap.interval.inner ∧ x ∈ frontier v.image := by
  obtain ⟨x, ⟨t, v'⟩, a⟩ := f.boundary_contact
  have V : v.heightMap x.2 ∈ v.gap.interval.inner := by rw [← HeightInterval.interior_full,v.image_interval, ← Homeomorph.image_interior, HeightInterval.interior_full]; exact mem_image_of_mem _ v'
  exact ⟨changeHeight v.heightMap x, ⟨(C.embedding i).boundary_subset t, Ioo_subset_Icc_self V⟩,
      ⟨t, V⟩, map_frontier a (changeHeight _).isEmbedding⟩

omit [Finite ι] in
lemma controls_heights (j : ι) : (Prod.snd '' (((C.embedding j).solid ×ˢ (univ : Set ℝ)) ∩
    (v.image \ v.core))).Finite := by
  convert! ((f.controls_heights j).image v.heightMap) using 1; unfold core image
  rw [v.image_interval, changeHeight_prod, ← image_sdiff (changeHeight _).injective,
    ← heights_changeHeight, image_inter (changeHeight _).injective, ← changeHeight_prod, image_univ, v.heightMap.surjective.range_eq]

omit [Finite ι] in
lemma shrinkable_image (c : TorusEmbedding) : Shrinkable (c.map '' v.image) := by
  rw [show c.map '' _ = (c.map ∘ changeHeight v.heightMap) '' f.image from (image_comp ..).symm]; exact
    f.shrinkable_image (c.map_openEmbedding.comp (changeHeight v.heightMap).isOpenEmbedding)

end PlacedPlug

end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

private lemma scale_into_nhds (K : Set ℝ) (p : IsCompact K) {x : ℝ} {U : Set ℝ} (t : U∈𝓝 x) :
    ∃ k > (0 : ℝ), ∀ s ∈ K, k*s+x ∈ U := by
  obtain ⟨δ, h, v⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨R, w⟩ := p.isBounded.exists_norm_le
  let m := max (R+1) 1
  have d : 0 < m := zero_lt_one.trans_le (le_max_right ..)
  let k := δ/m
  have l : 0<k := by unfold k; positivity
  refine ⟨k, l, fun s s' => v ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Real.norm_eq_abs, abs_of_pos l]
  have i : R < m := lt_of_lt_of_le (by linarith) (le_max_left (R+1) 1)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ((w s s').trans_lt i) l)
    (le_of_eq (div_mul_cancel₀ _ d.ne'))

namespace HeightInterval

def middleThird (p : HeightInterval) : Set ℝ := Ioo (p.left + (1/3)*p.len) (p.left + (2/3)*p.len)

lemma infinite_middleThird (p : HeightInterval) : p.middleThird.Infinite :=
  Set.Ioo_infinite (by linarith [p.len_pos])

lemma middleThird_subset (p : HeightInterval) : p.middleThird ⊆ p.inner := by
  have q := p.len_pos; rintro x (t : _ < x ∧ _); constructor; linarith [t.1]; unfold HeightInterval.len at *; linarith [t.2]

end HeightInterval

variable {ι : Type} [Finite ι] {C : DisjointTori ι} (p : HeightInterval)

namespace TorusPlug
variable (f : ∀ i, TorusPlug C i)

omit [Finite ι] in
private theorem exists_placement {x : ℝ} (i : ι) {S : Set ℝ} (s : S∈𝓝 x) (v : S ⊆ p.middleThird) :
    ∃ T : PlacedPlug p (f i), Prod.snd '' T.image ⊆ S := by
  let g := f i
  obtain ⟨k, t, v'⟩ :=
    scale_into_nhds _ ((g.compact.image continuous_snd).union (isCompact_Icc (a := g.interval.left)
          (b := g.interval.right))) s
  let l : ℝ≃ₜℝ := affineHomeomorph k x t.ne'
  let T : HeightInterval := ⟨l g.interval.left, l g.interval.right, by
     change k*_+x < k*_+x; linarith [mul_lt_mul_of_pos_left g.interval.lt t]⟩
  have h : T.left ∈ p.middleThird := v (v' _ (Or.inr g.interval.left_mem))
  have d : T.right ∈ p.middleThird := v (v' _ (Or.inr g.interval.right_mem))
  have Z := T.lt
  let e : p.Gap := ⟨T,(p.middleThird_subset h).1,(p.middleThird_subset d).2,by linarith [h.2,p.len_pos],by
    have i := d.1; dsimp only [HeightInterval.len] at i ⊢; linarith [p.lt]⟩
  refine ⟨⟨e, l, (affineHomeomorph_image_Icc _ x g.interval.left g.interval.right t).symm⟩, ?_⟩
  rintro _ ⟨b, ⟨a, m, u⟩, rfl⟩
  rw [← u]; exact v' _ (Or.inl ⟨a, m, rfl⟩)

structure DisjointPlacements (f : ∀ i : ι, TorusPlug C i) (p : HeightInterval) (U : Set ℝ) where
  placement (i) : PlacedPlug p (f i)
  avoids_heights (i) : Prod.snd '' (placement i).image ⊆ p.inner \ U
  disjoint_heights : Pairwise (Disjoint on fun i => Prod.snd '' (placement i).image)

theorem exists_disjointPlacements {U : Set ℝ} (s : U.Finite) :
    Nonempty (DisjointPlacements f p U) := by
  classical
  let D := p.middleThird \ U
  let := Fintype.ofFinite ι
  let v : ι ↪ D := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    ((p.infinite_middleThird.sdiff s).natEmbedding _)
  let h := Subtype.val ∘ v
  obtain ⟨H, x, E⟩ := (finite_range h).t2_separation
  let A i := H (h i) ∩ D
  choose P T using fun i => exists_placement p f i ((x (h i)).2.inter (isOpen_Ioo.sdiff s.isClosed) |>.mem_nhds
    (show h i ∈ A i from ⟨(x _).1, (v i).prop⟩)) (inter_subset_right.trans sdiff_subset)
  exact ⟨⟨P, fun i => (T i).trans (inter_subset_right.trans
          (sdiff_subset_sdiff_left p.middleThird_subset)),
    fun i j k => Disjoint.mono ((T i).trans inter_subset_left) ((T j).trans inter_subset_left)
      (E (mem_range_self i) (mem_range_self j) (mt (fun e : h i = h j => v.injective (Subtype.ext e)) k))⟩⟩

end TorusPlug
end

end OAI.Geometry.DiskEmbedding.Replication

namespace OAI.Geometry.DiskEmbedding.Replication

open Function Set _root_.Topology TopologicalSpace Metric Filter OAI.Topology.Shrinking
  NestedDecompositions OAI.Topology.InvarianceOfDomain
open scoped Replication OAI.Topology.InvarianceOfDomain.OnePointInversion OnePoint

noncomputable section

abbrev IsFrontierWitness (S Flat Except : Set ModelSphere) (x : ModelSphere) :=
  x ∈ frontier S ∧ x ∈ Flat ∧ x ∉ Except

structure RegionPair where
  embedding : TorusEmbedding
  interval : HeightInterval
  split : Split interval
  framedRegion : FramedRegion
  radius : RadiusParam interval
  ball : Set ModelSphere
  isChartBall : IsChartBall 4 ball
  subset_interior : framedRegion.carrier ⊆ interior ball

namespace RegionPair
variable (g : RegionPair)

abbrev side := g.embedding.side g.interval.full

abbrev modelRegion := g.embedding.region g.interval.full

abbrev remainder := g.embedding.region g.split.remainder

abbrev overlap (x : Set ModelSphere) := g.modelRegion ∩ x

structure Compatible (g : RegionPair) {S V : Set ModelSphere} (b : Topology.CompactGraph S V)
    (G : Set ModelSphere) :
    Prop where
  marking (x y : Topology.Cell.SquareCircle) (k) (v : k ∈ g.interval.full) : b.rel (g.embedding.map ((circleVec x, y), k)) (g.framedRegion.attachingMap (x, g.radius.disk y v))
  overlap_subset_side : g.overlap S ⊆ g.side
  interior_disjoint : Disjoint (interior g.framedRegion.carrier) V
  covers_gap : g.modelRegion \ g.remainder ⊆ G
  finite_heights : (Prod.snd '' ((solidTorus ×ˢ g.split.remainder) ∩ (g.embedding.map ⁻¹' G))).Finite

def occupiedHeights (L : Set ModelSphere) :=
  Prod.snd '' ((solidTorus ×ˢ g.split.remainder) ∩ (g.embedding.map ⁻¹' L))

variable {g} {S V G : Set ModelSphere} {b : Topology.CompactGraph S V} (p : g.Compatible b G)

lemma remainder_subset : g.remainder ⊆ g.modelRegion :=
  g.embedding.region_mono g.split.remainder_subset

lemma compact_remainder : IsCompact g.remainder :=
  g.embedding.compact_region (IsCompact.of_isClosed_subset
  (isCompact_Icc (α := ℝ) (a := g.interval.left) (b := g.interval.right)) g.split.closed_remainder g.split.remainder_subset)

include p
lemma Compatible.mem_carrier {x y} (h : x ∈ g.side) (f : b.rel x y) :
    y ∈ g.framedRegion.carrier := by
  obtain ⟨⟨v, t⟩, ⟨i, d⟩, rfl⟩ := h
  let u := squareSphereHomeo.symm ⟨v.1, (show v ∈ boundaryTorus from i).1⟩
  rw [b.right_unique f (p.marking u v.2 t d)]; exact g.framedRegion.mem_carrier _

lemma Compatible.side_subset : g.side ⊆ S := by
  rintro _ ⟨x, ⟨v, i⟩, rfl⟩
  exact b.mem_dom (p.marking (squareSphereHomeo.symm ⟨x.1.1, (show x.1 ∈ boundaryTorus from v).1⟩)
      x.1.2 x.2 i)

lemma Compatible.both_meet : (S∩g.modelRegion).Nonempty ∧ (V∩g.framedRegion.carrier).Nonempty := by
  let x : CollarChart := ((circleVec basepoint, basepoint), g.interval.left)
  have v : g.embedding.map x ∈ g.side := mem_image_of_mem _ (show x ∈ boundaryTorus×ˢ _ from
    ⟨(mem_boundaryTorus _).mpr (norm_circleVec _), g.interval.left_mem⟩)
  obtain ⟨y, c⟩ := b.dom.mpr (p.side_subset v)
  exact ⟨⟨_, b.mem_dom c, TorusEmbedding.side_subset _ v⟩, ⟨y, b.mem_ran c, p.mem_carrier v c⟩⟩

end RegionPair

structure PartialIdentification (f : FramedRegion → Prop) where
  source : Set ModelSphere
  target : Set ModelSphere
  graph : Topology.CompactGraph source target
  connected_target : IsConnected target
  Index : Type
  [fin : Finite Index]
  regions : Index → RegionPair
  collapsedSets : Set (Set ModelSphere)
  finite_collapsedSets : collapsedSets.Finite
  compatible (i) : (regions i).Compatible graph (⋃₀ collapsedSets)
  valid (i) : f (regions i).framedRegion
  disjoint_regions : Pairwise (Disjoint on fun i => (regions i).modelRegion)
  disjoint_balls : Pairwise (Disjoint on fun i => (regions i).ball)
  exact_cover : sourceᶜ ⊆ (⋃₀ collapsedSets) ∪ (⋃ i, (regions i).modelRegion)
  disjoint_collapsedSets : collapsedSets.Pairwise Disjoint
  compact (g) : g ∈ collapsedSets → IsCompact g
  shrinkable (g) : g ∈ collapsedSets → Shrinkable g
  nontrivial (g) : g ∈ collapsedSets → g.Nontrivial
  witness (g) : g ∈ collapsedSets → ∃ x, IsFrontierWitness g source (⋃ i, (regions i).remainder) x
attribute [instance] PartialIdentification.fin

namespace PartialIdentification
variable {f : FramedRegion→Prop} (p : PartialIdentification f)
include p
lemma disjoint_carriers :
    Pairwise (Disjoint on fun i => (p.regions i).framedRegion.carrier) := fun i j h =>
  Disjoint.mono ((p.regions i).subset_interior.trans interior_subset)
    ((p.regions j).subset_interior.trans interior_subset) (p.disjoint_balls h)

end PartialIdentification

end

end OAI.Geometry.DiskEmbedding.Replication
