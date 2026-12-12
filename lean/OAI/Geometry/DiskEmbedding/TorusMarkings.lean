import OAI.Geometry.DiskEmbedding.AngleCompression
import OAI.Geometry.DiskEmbedding.TorusFamily

/-!
Coordinate changes absorb the outer and inner markings of a torus complement. The resulting
models admit the angular folds needed for tower reduction.
-/

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication TowerReduction

open scoped CircleHomeo

structure MarkedBoundary (ι X : Type) where
   carrier : Set X
   outer : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle→X
   inner : ι→Topology.Cell.SquareCircle→Topology.Cell.SquareCircle→X

structure TorusCoordinates (ι : Type) where
   outerMeridian : CircleHomeo
   outerLongitude : CircleHomeo
   innerMeridian : ι→CircleHomeo
   innerLongitude : ι→CircleHomeo

def identityCoordinates (ι) : TorusCoordinates ι :=
  ⟨Homeomorph.refl _, Homeomorph.refl _, fun _ => Homeomorph.refl _, fun _ => Homeomorph.refl _⟩

variable {ι X : Type} [Finite ι] [TopologicalSpace X]

structure RealizesCoordinates (L : MarkedBoundary ι X) (C : TorusFamily ι)
    (m : TorusCoordinates ι) :
    Prop where
    exists_graph : ∃b : Topology.CompactGraph C.complement L.carrier,
      (∀x y : Topology.Cell.SquareCircle, b.rel (circleVec (m.outerMeridian x), m.outerLongitude y) (L.outer x y)) ∧
      ∀i x y, b.rel (C.e i (circleVec (m.innerMeridian i x), m.innerLongitude i y)) (L.inner i x y)

abbrev RealizesMarking (L : MarkedBoundary ι X) (C : TorusFamily ι) : Prop :=
  RealizesCoordinates L C (identityCoordinates _)

def AdmitsTilt (L : MarkedBoundary ι X) : Prop :=
  ∀a b : ℝ, a < b → b < a+1 → ∀ε > 0, ∃C : TorusFamily ι,
   RealizesMarking L C ∧ ∀i, ApproximatesFold a b ε (C.narrow.embedding i) ∨
     ApproximatesFold b (a+1) ε (C.narrow.embedding i)

structure HasTorusModels (L : MarkedBoundary ι X) (b : Prop) : Prop where
  model : ∃C, RealizesMarking L C ∧ (b→HasPlugs C.narrow)
  tilt : b → AdmitsTilt L

namespace TorusFamily

def ProjectsToSides (C : TorusFamily ι) : Prop := ∀i,
   (∀x ∈ solidTorus, ProjectsToBottom x.2 (C.e i x).2) ∨
     (∀x ∈ solidTorus, ProjectsToTop x.2 (C.e i x).2)

-- Ambient and individual coordinate changes.
structure CoordChange (ι : Type) where
  outerChange : TorusChart ≃ₜ TorusChart
  innerChange : ι→TorusChart≃ₜ TorusChart
  outer_preserves_solid : outerChange '' solidTorus = solidTorus
  inner_preserves_solid(i) : innerChange i '' solidTorus = solidTorus
  inner_preserves_core(i) : innerChange i '' inner = inner

variable (C : TorusFamily ι) (v : CoordChange ι)

def reparam : TorusFamily ι where
  e i := v.outerChange ∘ C.e i ∘ v.innerChange i
  mapsTo i := mapsTo_iff_image_subset.mpr (by
    rw[image_comp, image_comp, v.inner_preserves_solid]
    exact (image_mono (mapsTo_iff_image_subset.mp (C.mapsTo _))).trans (by rw [v.outerChange.image_interior,v.outer_preserves_solid]))
  inj i := v.outerChange.injective.injOn.comp
    ((C.inj i).comp (v.innerChange i).injective.injOn (mapsTo_iff_image_subset.mpr (v.inner_preserves_solid _).le))
    (mapsTo_image ..)
  cont i := v.outerChange.continuous.comp_continuousOn ((C.cont i).comp (v.innerChange i).continuous.continuousOn
     (mapsTo_iff_image_subset.mpr (v.inner_preserves_solid _).le))
  disjoint := by
    intro i j n
    dsimp only [onFun]
    simp_rw [Set.image_comp, v.inner_preserves_solid]
    exact disjoint_image_of_injective v.outerChange.injective (C.disjoint n)

omit [Finite ι] in
lemma openSolidImage_reparam (i) :
    openSolidImage ((C.reparam v).e i) = v.outerChange '' openSolidImage (C.e i) := by
 unfold openSolidImage reparam
 rw[image_comp, image_comp, (v.innerChange i).image_interior, v.inner_preserves_solid]

omit [Finite ι] in
lemma complement_reparam : v.outerChange '' C.complement = (C.reparam v).complement := by
 unfold TorusFamily.complement
 rw [image_sdiff v.outerChange.injective, image_iUnion, v.outer_preserves_solid]
 simp_rw [openSolidImage_reparam]

omit [Finite ι] in
lemma admitsPlugs_reparam (h : ∀i, Nonempty (FramedMeridian (C.e i))) :
    HasPlugs (C.reparam v).narrow := by
 intro i
 have p : MapsTo v.outerChange (interior solidTorus) (interior solidTorus) :=
   mapsTo_iff_image_subset.mpr
       (by rw[v.outerChange.image_interior, v.outer_preserves_solid])
 obtain ⟨w⟩ : Nonempty (FramedMeridian (v.outerChange ∘ C.e i)) := (h i).some.postcomp
     v.outerChange.continuous.continuousOn p v.outerChange.injective.injOn (fun _ _ => rfl)
 exact w.exists_plug (by rw [image_narrow]; unfold reparam; rw [image_comp, image_comp, v.inner_preserves_core, image_comp])

end TorusFamily

namespace RealizesCoordinates

variable {L : MarkedBoundary ι X} {C : TorusFamily ι} {m : TorusCoordinates ι}

structure CorrectsMarking (v : TorusFamily.CoordChange ι) (m : TorusCoordinates ι) : Prop where
 outer x y : v.outerChange (circleVec (m.outerMeridian x), m.outerLongitude y) = (circleVec x, y)
 inner i x y : v.innerChange i (circleVec x, y) = (circleVec (m.innerMeridian i x), m.innerLongitude i y)

omit [Finite ι] in
lemma realizesMarking (j : RealizesCoordinates L C m) {v} (k : CorrectsMarking v m) :
    RealizesMarking L (C.reparam v) := by
 let t :=
   Topology.CompactGraph.ofContinuousOn C.compact_complement v.outerChange
     v.outerChange.continuous.continuousOn (C.complement_reparam v)
      v.outerChange.injective.injOn
 have turn {x} (h : x ∈ C.complement) : t.rel x (v.outerChange x) :=
   Topology.CompactGraph.ofContinuousOn_rel.mpr ⟨h, rfl⟩
 obtain ⟨b, e, g⟩ := j.exists_graph
 refine ⟨t.symm.trans b, ?_, ?_⟩
 · intro x y
   refine ⟨_, ?_, e x y⟩
   exact (k.outer x y) ▸ turn (b.mem_dom (e x y))
 intro i x y
 refine ⟨_, ?_, g i x y⟩
 rw [← k.inner i x y]
 exact turn (by rw[k.inner];exact b.mem_dom (g i x y))

end RealizesCoordinates

/-- A homeomorphism of the base plane and a continuous family of circle homeomorphisms. -/
structure FiberHomeo where
   base : Topology.Cell.Plane≃ₜTopology.Cell.Plane
   fiber : Topology.Cell.Plane→ CircleHomeo
   cont : Continuous fiber

namespace FiberHomeo

def toHomeo (r : FiberHomeo) : TorusChart≃ₜTorusChart where
  toFun x := (r.base x.1, r.fiber x.1 x.2)
  invFun x := (r.base.symm x.1, (r.fiber (r.base.symm x.1)).symm x.2)
  left_inv x:=by simp
  right_inv x:=by simp
  continuous_toFun:=by have:=r.cont; fun_prop
  continuous_invFun:=by have:=r.cont; fun_prop

lemma image_layer (r : FiberHomeo) {A : Set Topology.Cell.Plane} (h : ∀x, r.base x ∈ A ↔ x ∈ A) :
  r.toHomeo '' (A×ˢuniv) = A×ˢuniv := by
 apply r.toHomeo.surjective.preimage_injective
 rw [preimage_image_eq _ r.toHomeo.injective]
 ext x
 exact (and_congr (h _) (iff_of_true (mem_univ _) (mem_univ _))).symm

end FiberHomeo

def productHomeo (x y : CircleHomeo) : FiberHomeo :=
  ⟨radialExtension x, fun _ => y, continuous_const⟩

private lemma productHomeo_preserves_layer (x y : CircleHomeo) (d : ℝ) :
   (productHomeo x y).toHomeo '' (closedBall 0 d×ˢuniv) = closedBall 0 d×ˢuniv :=
 FiberHomeo.image_layer _ (by simp [productHomeo])

def TorusCoordinates.coordChange (m : TorusCoordinates ι) : TorusFamily.CoordChange ι where
  outerChange := (productHomeo m.outerMeridian.symm m.outerLongitude.symm).toHomeo
  innerChange i := (productHomeo (m.innerMeridian i) (m.innerLongitude i)).toHomeo
  outer_preserves_solid := productHomeo_preserves_layer ..
  inner_preserves_solid _ := productHomeo_preserves_layer ..
  inner_preserves_core _ := productHomeo_preserves_layer ..

omit [Finite ι] in
lemma TorusCoordinates.correctsMarking (m : TorusCoordinates ι) :
    RealizesCoordinates.CorrectsMarking m.coordChange m := by
 constructor
 · intro x y
   change (radialExtension _ _, m.outerLongitude.symm _) = _
   rw [radialExtension_circle, m.outerMeridian.symm_apply_apply, m.outerLongitude.symm_apply_apply]
 · intro i x y
   exact Prod.ext (radialExtension_circle _ _) rfl

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication TowerReduction
open scoped CircleHomeo
variable {ι X : Type}[Finite ι][TopologicalSpace X]

namespace TorusTilt

variable {α ε : ℝ}

private theorem uniform_radius_bound (C : TorusFamily ι) :
    ∃α, 0 < α ∧ α < (1 : ℝ) ∧ ∀i x, x ∈ solidTorus → ‖(C.e i x).1‖ ≤ α := by
 let S : Set TorusChart := {(0, basepoint)} ∪ ⋃i, C.e i '' solidTorus
 have c : IsCompact S := isCompact_singleton.union (isCompact_iUnion fun i =>
    compact_solidTorus.image_of_continuousOn (C.cont i))
 have w : S.Nonempty := ⟨(0, basepoint), Or.inl rfl⟩
 obtain ⟨u, y, z⟩ := c.exists_isMaxOn w continuous_fst.norm.continuousOn
 have l : ‖u.1‖ < 1 := by
    rcases y with k|k
    · obtain rfl : u = (0, basepoint) := k;simp
    obtain ⟨i, _, t, rfl⟩ := mem_iUnion.mp k
    exact (mem_interior_solidTorus _).mp (C.mapsTo i t)
 exact ⟨(‖u.1‖+1)/2,by positivity,by linarith,fun i x t=> le_trans
  (z (show C.e i x ∈ S from Or.inr (mem_iUnion.mpr ⟨i,x,t,rfl⟩))) (by dsimp;linarith)⟩

private theorem compress_subdisk
    (u : 0 < α)(v : α < 1)(w : 0 < ε) :
    ∃f : Topology.Cell.Plane ≃ₜ Topology.Cell.Plane,
      (∀ x, ‖x‖ = 1 → f x = x) ∧
      (∀x, ‖f x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀x, ‖x‖ ≤ α → ‖f x‖ ≤ ε := by
 let a := min ε (1/2)
 have p :
     Topology.Cell.RadialHomeomorphism.Height (E := Topology.Cell.Plane) (fun _ => α)
       (fun _ => 1) :=
   ⟨continuous_const, fun _ => u, fun _ => v, continuous_const⟩
 have b:0<a:=by unfold a; positivity
 have c : a < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have q :
     Topology.Cell.RadialHomeomorphism.Height (E := Topology.Cell.Plane) (fun _ => a)
       (fun _ => 1) :=
   ⟨continuous_const, fun _ => b, fun _ => c, continuous_const⟩
 have z (x : Topology.Cell.Plane) :
     ‖Topology.Cell.RadialHomeomorphism.shift p q x‖ = Topology.Cell.RadialHomeomorphism.adjust α a
       1 ‖x‖ := by
   rcases eq_or_ne x 0 with rfl|n
   · simp
   nth_rw 1 [Topology.Cell.RadialHomeomorphism.norm_smul_dir n, Topology.Cell.RadialHomeomorphism.norm_shift p q _ _ (norm_nonneg _)]
 refine ⟨Topology.Cell.RadialHomeomorphism.shift p q, ?_, ?_, ?_⟩

 · intro x h
   have n:x≠0:=by intro y;rw[y,norm_zero] at h;exact zero_ne_one h
   rw[Topology.Cell.RadialHomeomorphism.norm_smul_dir n,
       Topology.Cell.RadialHomeomorphism.shift_axis _ _ _ _ (norm_nonneg _), h,
       Topology.Cell.RadialHomeomorphism.adjust_hi u v le_rfl]
 · intro x
   rw[z]
   conv_lhs => rhs; rw [← Topology.Cell.RadialHomeomorphism.adjust_hi (b := a) u v (le_refl 1)]
   exact (Topology.Cell.RadialHomeomorphism.strictMono_adjust u v b c).le_iff_le
 intro x y
 rw[z]
 exact ((Topology.Cell.RadialHomeomorphism.strictMono_adjust u v b c).monotone y).trans
   ((Topology.Cell.RadialHomeomorphism.adjust_at_inner a u v).le.trans (min_le_left ..))

private lemma extend_annular_family {p q : CircleHomeo} (j : Joined p q) (v : α < 1) :
   ∃ f : Topology.Cell.Plane→CircleHomeo, Continuous f ∧
       (∀x : Topology.Cell.Plane, ‖x‖ ≤ α → f x = p) ∧ ∀x : Topology.Cell.Plane, ‖x‖ = 1 → f x =
         q := by
 let t(x : Topology.Cell.Plane) : ℝ := (‖x‖-α)/(1-α)
 have z:0<1-α:=by linarith
 refine ⟨fun x => j.somePath.extend (t x), by unfold t;fun_prop, ?_, ?_⟩
 · intro x k;exact Path.extend_of_le_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) z.le)
 intro x k
 exact Path.extend_of_one_le _ (by unfold t; rw[k, div_self z.ne'])

theorem admitsTilt {C : TorusFamily ι} {L : MarkedBoundary ι X} {m : TorusCoordinates ι}
    (d : RealizesCoordinates L C m)(p : C.ProjectsToSides) : AdmitsTilt L := by
 intro a b u w ε e
 obtain ⟨clock, k, g⟩ := AngleCompression.approx_in_path_component u w e m.outerLongitude.symm
 choose child link j r using (fun i => g (m.innerLongitude i).symm)
 obtain ⟨α, t, v, y⟩ := uniform_radius_bound C
 obtain ⟨s, δ, s', squeeze⟩ := compress_subdisk t v e
 obtain ⟨A, A', A₀, A₁⟩ := extend_annular_family k v
 choose B B' B₀ B₁ using (fun i => extend_annular_family (p := (child i).symm) (q := m.innerLongitude i)
      (CircleHomeo.joined_symm (link i)) (α:=1/2) (by norm_num))

 let F : FiberHomeo := ⟨(radialExtension m.outerMeridian.symm).trans s, A, A'⟩
 let G (i : ι) : FiberHomeo := ⟨radialExtension (m.innerMeridian i), B i, B' i⟩
 let V : TorusFamily.CoordChange ι :=
   ⟨F.toHomeo, fun i => (G i).toHomeo, F.image_layer (by
      intro x;rw[mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact (s' (radialExtension m.outerMeridian.symm x)).trans (by rw[norm_radialExtension (x:=x)])),
     fun i=>(G i).image_layer (by simp [G]),fun i=>(G i).image_layer (by simp [G])⟩
 refine ⟨C.reparam V, d.realizesMarking ?_, ?_⟩

 · constructor
   · intro x y
     change (s (radialExtension m.outerMeridian.symm _), A _ _) = _
     rw[radialExtension_circle, A₁ _ (norm_circleVec _), m.outerMeridian.symm_apply_apply,
         δ _ (norm_circleVec _),
        m.outerLongitude.symm_apply_apply]
   · intro i x y
     change (radialExtension _ _, B i _ _) = _
     rw[radialExtension_circle, B₁ i _ (norm_circleVec _)]
 intro i
 have o (h : Topology.Cell.SquareCircle→Topology.Cell.SquareCircle→Prop) (u b : ℝ)
   (p : ∀x : TorusChart, x ∈ solidTorus→ h x.2 (C.e i x).2)
   (w : AngleCompression.ApproximatesArc u b ε h clock (child i)) :
   ApproximatesFold u b ε ((C.reparam V).narrow.embedding i) := by
    intro x l z q m'
    rw [(C.reparam V).narrow_apply _ _ l]
    let t : TorusChart := ((1/2 : ℝ)•x.1, x.2)
    have ht : ‖t.1‖ ≤ 1/2 := by
      dsimp[t];rw[norm_smul_of_nonneg (by norm_num)];linarith [(mem_solidTorus x).mp l]
    let E := V.innerChange i t
    have he : E ∈ solidTorus := V.inner_preserves_solid i ▸
       (mem_image_of_mem (V.innerChange i) (TorusFamily.inner_sub ((TorusFamily.mem_inner _).mpr ht)))
    let D := C.e i E

    change dist (s (radialExtension m.outerMeridian.symm D.1), A D.1 D.2)
      ((0 : Topology.Cell.Plane), _) ≤ _
    rw [Prod.dist_eq, max_le_iff, A₀ D.1 (y _ _ he)]
    refine ⟨?_, (w D.2 E.2 z (p E he) q ?_).le⟩
    · simp only [dist_zero_right]
      exact squeeze (radialExtension m.outerMeridian.symm D.1) (by rw[norm_radialExtension];exact y _ _ he)
    change child i (B i t.1 x.2) = _
    rw[B₀ i _ ht, (child i).apply_symm_apply, m']
 exact (p i).imp (fun l => o _ _ _ l (j i)) (fun l => o _ _ _ l (r i))

end TorusTilt
open TorusFamily

theorem RealizesCoordinates.hasTorusModels {L : MarkedBoundary ι X} {m : TorusCoordinates ι}
    {C : TorusFamily ι}
   (d : RealizesCoordinates L C m) {b : Prop}
   (extra : b→ C.ProjectsToSides ∧ ∀i, Nonempty (FramedMeridian (C.e i))) : HasTorusModels L b :=
 ⟨⟨C.reparam m.coordChange, d.realizesMarking m.correctsMarking, fun h => C.admitsPlugs_reparam _
       (extra h).2⟩,
  fun h => TorusTilt.admitsTilt d (extra h).1⟩

end

end OAI.Geometry.DiskEmbedding

namespace OAI.Geometry.DiskEmbedding

open Set Function Filter _root_.Topology TopologicalSpace Metric Module

noncomputable section

open Replication

variable {ι κ : Type} [Finite ι] [Finite κ]

namespace TorusFamily
variable (L : TorusFamily ι) (W : ι→TorusFamily κ)

def compose : TorusFamily (ι×κ) where
  e i := L.e i.1 ∘ (W i.1).e i.2
  mapsTo i := (L.mapsTo i.1).comp (((W i.1).mapsTo i.2).mono_right interior_subset)
  inj i := (L.inj i.1).comp ((W i.1).inj i.2)
      (((W i.1).mapsTo i.2).mono_right interior_subset)
  cont i := (L.cont i.1).comp ((W i.1).cont i.2)
      (((W i.1).mapsTo i.2).mono_right interior_subset)
  disjoint := by
    rintro ⟨i, u⟩ ⟨j, v⟩ n
    rw [onFun, disjoint_left]
    rintro _ ⟨x, b, rfl⟩ ⟨y, d, e⟩
    obtain ⟨rfl, f⟩ := L.index_point_unique i (interior_subset ((W _).mapsTo u b))
       (interior_subset ((W _).mapsTo v d)) e.symm
    exact n (congrArg _ ((W i).index_point_unique _ b d f).1)

include W in
omit [Finite ι] [Finite κ] in
lemma complement_mono : L.complement ⊆ (L.compose W).complement :=
  sdiff_subset_sdiff_right (iUnion_subset fun i => by
    rintro _ ⟨x, d, rfl⟩
    exact mem_iUnion.mpr ⟨i.1, _, (W i.1).mapsTo i.2 (interior_subset d), rfl⟩)

omit [Finite ι] [Finite κ] in
lemma mem_complement_compose (i : ι) {x} (b : x ∈ solidTorus) :
    L.e i x ∈ (L.compose W).complement ↔ x ∈ (W i).complement := by
 constructor
 · intro h; refine ⟨b, fun u => ?_⟩
   obtain ⟨j, q, r, rfl⟩ := mem_iUnion.mp u
   exact h.2 (mem_iUnion.mpr ⟨(i, j), _, r, rfl⟩)
 intro h
 refine ⟨interior_subset (L.mapsTo _ b), fun u => ?_⟩
 obtain ⟨⟨t, j⟩, q, r, e⟩ := mem_iUnion.mp u
 obtain ⟨rfl, n⟩ :=
   L.index_point_unique _ (interior_subset ((W t).mapsTo j (interior_subset r))) b e
 exact h.2 (mem_iUnion.mpr ⟨_, _, r, n⟩)

omit [Finite ι] [Finite κ] in
lemma complement_compose :
   (L.compose W).complement = L.complement ∪ ⋃i, L.e i '' (W i).complement := by
 apply Subset.antisymm
 · intro y a
   by_cases k : y∈⋃i, openSolidImage (L.e i)
   · obtain ⟨i, x, p, rfl⟩ := mem_iUnion.mp k
     exact Or.inr (mem_iUnion.mpr ⟨_, _, (L.mem_complement_compose W i (interior_subset p)).mp a,
           rfl⟩)
   exact Or.inl ⟨a.1, k⟩
 exact union_subset (L.complement_mono W) (iUnion_subset fun i => by rintro _ ⟨x, u, rfl⟩; exact (L.mem_complement_compose W i u.1).mpr u)

omit [Finite ι] [Finite κ] in
lemma compose_markings (u : ∀i x, (L.e i x).2 = x.2)
    (w : ∀i, (W i).ProjectsToSides ∧ ∀r, Nonempty (FramedMeridian ((W i).e r))) :
    (L.compose W).ProjectsToSides ∧ ∀j, Nonempty (FramedMeridian ((L.compose W).e j)) := by
 constructor
 · intro j
   change (∀x ∈ solidTorus, ProjectsToBottom x.2 (L.e _ _).2) ∨
      (∀x ∈ solidTorus, ProjectsToTop x.2 (L.e _ _).2)
   simp_rw [u]
   exact (w j.1).1 j.2
 intro j
 exact ((w j.1).2 j.2).some.postcomp ((L.cont _).mono interior_subset)
   ((L.mapsTo _).mono_left interior_subset) ((L.inj _).mono interior_subset)
   (fun _ _ => rfl)

end TorusFamily

end

end OAI.Geometry.DiskEmbedding
