import OAI.Geometry.Skein.FramedFamily.FramedPoints
import OAI.Geometry.Skein.SignedDisk.Closure
import OAI.Geometry.Skein.SignedDisk.MovieMap.BlackboardEnds
import OAI.Geometry.Skein.SignedDisk.MovieMap.Connectors

/-!
The disk chart identifies ordered boundary points and their conormal fields with planar coordinates.
-/

namespace OAI.Geometry.Skein.SignedDisk

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open TangleCategory Skein

open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary Word)
open Projection

def OrderedConfig.signedBoundary (p : OrderedConfig) : OrientedBoundary := ⟨p.ord.n, p.sign⟩

abbrev TangleWord (p q : OrderedConfig) := Word p.signedBoundary q.signedBoundary

abbrev standardBox : Box := ⟨0, 1, -1, 1⟩

def yz (p : Skein.Euclidean 2) : TransversePlane := (p 0, p 1)

abbrev filmAmbient := interval Manifold.Collars.planeCylinder.inside

def filmCoords : filmAmbient.X → SpaceTime :=
  fun ((u, x), t) => (t.val, x.val, yz (u : Manifold.Collars.DiskPoint).val)

def modelCoords : filmAmbient.atlas.E → SpaceTime :=
  fun ((u, x), t) => (t, x, yz u)

variable {p q : OrderedConfig} {x y : TangleWord p q} {K : BallOperations}

def Represents {a b : DiskTangle p q} (d : UnlabelledFilm K a b) (f : Film standardBox x y) :
    Prop :=
  f.support = closure (filmCoords '' support d.val.val.w) ∧
    ∀ z ∈ support d.val.val.w, ∀ v, f.w.conormal (filmCoords z) (modelCoords v) =
      yz (d.val.val.w z v)

def edge (f : Film standardBox x y) (t : ℝ) : FramedCurve :=
  ⟨f.leaf t, (f.w.slice t).conormal⟩

variable {F : Sectors} {D : WordModel F}

abbrev WordModel.reducedWord (D : WordModel F) (x : TangleWord p q) :
    F.zero.field p q := D.reduced x

abbrev MovieEvaluation.reducedWord (M : SignedDisk.MovieEvaluation D) (f : Film standardBox x y) :
    (F.zero.field p q).cohomology (D.reducedWord x) (D.reducedWord y) :=
  Morita.BundledCategory.StrictFunctor.mapCohomology (F.reduce (boundaryList p.signedBoundary)
      (boundaryList q.signedBoundary)) (x := D.cube x) (y := D.cube y) (M.eval f)

structure DiagramComparison (K : BallOperations) (T : TangleOperations)
    (M : SignedDisk.MovieEvaluation D) where
  tangleAction : TangleAction K T F.zero.toSector
  windingNumber {p q : OrderedConfig} : DiskTangle p q → ℤ
  comparison {p q : OrderedConfig} (a : DiskTangle p q) (x : TangleWord p q) :
    (F.zero.field p q).cohomology (D.reducedWord x) (tangleAction.obj a)

  natural {p q : OrderedConfig} {a b : DiskTangle p q} {x y : TangleWord p q} (d : UnlabelledFilm K a b)
      (f : Film standardBox x y) (h : Represents d f) :
    windingNumber a = Framing.omega (edge f 0) ∧ windingNumber b = windingNumber a ∧
    Morita.Homogeneous ⟨0, -windingNumber a⟩ (comparison a x) ∧ Morita.IsInvertible (comparison a x) ∧
    Morita.Homogeneous ⟨0, -windingNumber b⟩ (comparison b y) ∧ Morita.IsInvertible (comparison b y) ∧
    tangleAction.eval d ⋄ comparison a x = comparison b y ⋄ M.reducedWord f

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk TangleCategory Skein

open Manifold.TangentOrientation in
lemma TangleCategory.d_subtypeVal (x : Manifold.Collars.planeDisk.X) :
    FramedFamily.derivAt Manifold.Collars.planeDisk.toOpenManifold
      (Manifold.Collars.euclidean 2).toOpenManifold Subtype.val x = .id ℝ (Skein.Euclidean 2) := by
  have h : x ∈ chartDomain Manifold.Collars.planeDisk.atlas.I x := mem_extChartAt_source _
  have k := (toChart_eq_mfderiv h).symm
  rw [toChart, transition_self] at k
  exact k

lemma TangleCategory.plate_here (x : Manifold.Collars.DiskPoint) :
    FramedFamily.LocalDiffeoAt Manifold.Collars.planeDisk.toOpenManifold
      (Manifold.Collars.euclidean 2).toOpenManifold Subtype.val x :=
  FramedFamily.localDiffeoAt_val (A := (Manifold.Collars.euclidean 2).toOpenManifold)
    ⟨disk 2, show IsOpen (disk 2) from Metric.isOpen_ball⟩ x

open Manifold.TangentOrientation in
lemma TangleCategory.d_plateCoords (x : Manifold.Collars.DiskPoint) :
    Manifold.Collars.planeDisk.orientation.field x = standardOrientation 2 := by
  have k :
      AtlasOrientation.derivativeEquiv (TangleCategory.plate_here x) = ContinuousLinearEquiv.refl ℝ
        (Skein.Euclidean 2) :=
    DFunLike.ext _ _ (fun v => DFunLike.congr_fun (TangleCategory.d_subtypeVal x) v)
  change (map (AtlasOrientation.derivativeEquiv (TangleCategory.plate_here x)) 2).symm
    (standardOrientation 2) = _
  rw [k, Equiv.symm_apply_eq]
  exact (map_id _).symm

def TangleCategory.planeEquiv : Skein.Euclidean 2 ≃L[ℝ] TransversePlane :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun := yz
    invFun := fun x => WithLp.toLp 2 ![x.1, x.2]
    left_inv := by
      intro x; ext i
      fin_cases i <;> rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }

lemma TangleCategory.planeEquiv_vertical : TangleCategory.planeEquiv vertical = (0, 1) := by
  change (vertical 0, vertical 1) = ((0, 1) : TransversePlane)
  simp [vertical]

lemma TangleCategory.planeEquiv_mem_openDisk {x : Skein.Euclidean 2} :
    TangleCategory.planeEquiv x ∈ openDisk ↔ x ∈ disk 2 := by
  change x 0 ^2 + x 1 ^2 < 1 ↔ dist x 0 < 1
  rw [dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt']
  simp [Fin.sum_univ_two]
  exact zero_lt_one

def TangleCategory.plateCoords (x : Manifold.Collars.DiskPoint) : TransversePlane :=
  TangleCategory.planeEquiv x.val

lemma TangleCategory.plateCoords_inDisk (x : Manifold.Collars.DiskPoint) :
    TangleCategory.plateCoords x ∈ openDisk :=
  TangleCategory.planeEquiv_mem_openDisk.mpr x.property

lemma TangleCategory.plateCoords_range : range TangleCategory.plateCoords = openDisk := by
  refine Subset.antisymm (range_subset_iff.mpr TangleCategory.plateCoords_inDisk) ?_
  intro x hx
  obtain ⟨y, rfl⟩ := TangleCategory.planeEquiv.surjective x
  exact ⟨⟨y, TangleCategory.planeEquiv_mem_openDisk.mp hx⟩, rfl⟩

lemma TangleCategory.plateCoords_open : Topology.IsOpenEmbedding plateCoords :=
  TangleCategory.planeEquiv.toHomeomorph.isOpenEmbedding.comp
    (show IsOpen (disk 2) from Metric.isOpen_ball).isOpenEmbedding_subtypeVal

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

def TangleCategory.transportConormal (d : E ≃L[ℝ] F) :
    (E →L[ℝ] Skein.Euclidean 2) ≃ₗ[ℝ] (F →L[ℝ] TransversePlane) where
  toFun w := TangleCategory.planeEquiv.toContinuousLinearMap.comp (w.comp d.symm.toContinuousLinearMap)
  invFun w := TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp (w.comp d.toContinuousLinearMap)
  map_add' := by intros; apply DFunLike.ext; intro; simp
  map_smul' := by intros; apply DFunLike.ext; intro; simp
  left_inv := by intro; apply DFunLike.ext; intro; simp
  right_inv := by intro; apply DFunLike.ext; intro; simp

lemma TangleCategory.transportConormal_eq (d : E ≃L[ℝ] F) (w) (v : E) :
    TangleCategory.transportConormal d w (d v) = TangleCategory.planeEquiv (w v) := by
  change TangleCategory.planeEquiv (w (d.symm (d v))) = _
  rw [d.symm_apply_apply]

def TangleCategory.extendEnds (p : Configuration Manifold.Collars.planeDisk) :
    ConormalField TransversePlane :=
  Function.extend TangleCategory.plateCoords (fun x => TangleCategory.transportConormal
      TangleCategory.planeEquiv (p.w x)) 0

lemma TangleCategory.extendEnds_plateCoords (p : Configuration Manifold.Collars.planeDisk)
    (x : Manifold.Collars.DiskPoint) :
    TangleCategory.extendEnds p (TangleCategory.plateCoords x) =
      TangleCategory.transportConormal TangleCategory.planeEquiv (p.w x) :=
      TangleCategory.plateCoords_open.injective.extend_apply _ _ _

lemma TangleCategory.extendEnds_dry (p : Configuration Manifold.Collars.planeDisk) {x}
    (h : x ∉ openDisk) :
    TangleCategory.extendEnds p x = 0 := by
  rw [← TangleCategory.plateCoords_range] at h
  exact Function.extend_apply' _ _ _ h

lemma TangleCategory.site_ne (u : Skein.Euclidean 2 ≃L[ℝ] Skein.Euclidean 2) :
    u.toContinuousLinearMap ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : Skein.Euclidean 2)
  exact hx (u.injective (by rw [map_zero]; exact DFunLike.congr_fun h x))

lemma TangleCategory.extendEnds_mark (p : Configuration Manifold.Collars.planeDisk)
    (x : Manifold.Collars.DiskPoint) :
    TangleCategory.plateCoords x ∈ MovieMap.support (TangleCategory.extendEnds p) ↔ x ∈
      p.sites := by
  change TangleCategory.extendEnds p (TangleCategory.plateCoords x) ≠ 0 ↔ _
  rw [TangleCategory.extendEnds_plateCoords, Ne, EmbeddingLike.map_eq_zero_iff, FramedPoints.w]
  split
  · exact iff_of_true (TangleCategory.site_ne _) (by assumption)
  exact iff_of_false (not_not.mpr rfl) (by assumption)

lemma TangleCategory.extendEnds_inDisk (p : Configuration Manifold.Collars.planeDisk) :
    MovieMap.support (TangleCategory.extendEnds p) ⊆ openDisk :=
  fun _ hx => by_contra fun h => hx (TangleCategory.extendEnds_dry p h)

lemma TangleCategory.extendEnds_det (p : Configuration Manifold.Collars.planeDisk) (x)
    (hx : x ∈ p.sites) :
    LinearMap.det (TangleCategory.extendEnds p (TangleCategory.plateCoords x)).toLinearMap =
      LinearMap.det (p.atSite x hx).toContinuousLinearMap.toLinearMap := by
  rw [TangleCategory.extendEnds_plateCoords, FramedPoints.w, dite_eq_left hx]
  exact LinearMap.det_conj (p.atSite x hx).toContinuousLinearMap.toLinearMap
    TangleCategory.planeEquiv.toLinearEquiv

lemma TangleCategory.extendEnds_sign (p : Configuration Manifold.Collars.planeDisk) (x)
    (hx : x ∈ p.sites) :
    positiveAt p x = true ↔
      0 < LinearMap.det (TangleCategory.extendEnds p
          (TangleCategory.plateCoords x)).toLinearMap := by
  rw [TangleCategory.extendEnds_det p x hx, positiveAt, decide_eq_true_eq,
      TangleCategory.d_plateCoords]
  have h := Orientation.map_eq_iff_det_pos (standardOrientation 2) (p.atSite x hx).toLinearEquiv
    (by simp [Skein.Euclidean])
  exact ⟨fun ⟨_, k⟩ => h.mp k, fun k => ⟨hx, h.mpr k⟩⟩

lemma TangleCategory.extendEnds_index (p : OrderedConfig) :
    MovieMap.support (TangleCategory.extendEnds p.config) = range (TangleCategory.plateCoords ∘
        p.ord.atIndex) := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ :=
      TangleCategory.plateCoords_range.symm ▸ TangleCategory.extendEnds_inDisk p.config hx
    obtain ⟨i, rfl⟩ := (p.ord.hits y).mp ((TangleCategory.extendEnds_mark _ _).mp hx)
    exact ⟨i, rfl⟩
  · rintro _ ⟨i, rfl⟩
    exact (TangleCategory.extendEnds_mark _ _).mpr ((p.ord.hits _).mpr ⟨i, rfl⟩)

lemma TangleCategory.extendEnds_root (p : OrderedConfig) :
    MovieMap.HasBoundary (TangleCategory.extendEnds p.config) p.signedBoundary := by
  refine ⟨TangleCategory.plateCoords ∘ p.ord.atIndex, TangleCategory.extendEnds_index _, p.ord.inc,
      fun i => ?_⟩
  have hx := (p.ord.hits _).mpr ⟨i, rfl⟩
  have k := TangleCategory.extendEnds_sign _ _ hx
  split
  · exact k.mp (by assumption)
  · rename_i n
    apply lt_of_le_of_ne (le_of_not_gt (n ∘ k.mpr))
    rw [TangleCategory.extendEnds_det _ _ hx]
    have h := (p.config.atSite _ hx).toLinearEquiv.det.ne_zero
    rw [LinearEquiv.coe_det] at h
    exact h

lemma TangleCategory.extendEnds_bb_iff (p : Configuration Manifold.Collars.planeDisk) (x)
    (h : x ∈ p.sites) :
    Blackboard (TangleCategory.extendEnds p (TangleCategory.plateCoords x)) ↔
      0 < p.atSite x h vertical 0 ∧ p.atSite x h vertical 1 = 0 := by

  rw [Blackboard, TangleCategory.extendEnds_plateCoords, ←TangleCategory.planeEquiv_vertical,
      TangleCategory.transportConormal_eq, FramedPoints.w, dite_eq_left h]
  exact .rfl

def OrderedConfig.orderedDiagram (p : OrderedConfig) : Boundary where
  boundary := p.signedBoundary
  ends := ⟨_, TangleCategory.extendEnds_root p⟩
  inDisk := TangleCategory.extendEnds_inDisk _
  hasBlackboardEnds := by
    intro v h
    obtain ⟨i, rfl⟩ := (TangleCategory.extendEnds_index p).subset h
    have hx := (p.ord.hits _).mpr ⟨i, rfl⟩
    exact (TangleCategory.extendEnds_bb_iff _ _ hx).mpr (p.ord.positiveFraming _ hx)

lemma TangleCategory.orderedDiagram_frame (p : OrderedConfig) (x : Manifold.Collars.DiskPoint) (v) :
    p.orderedDiagram.s (TangleCategory.plateCoords x) (TangleCategory.planeEquiv v) =
      TangleCategory.planeEquiv (p.config.w x v) := by
  change TangleCategory.extendEnds _ _ _ = _
  rw [TangleCategory.extendEnds_plateCoords, TangleCategory.transportConormal_eq]
  rfl

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk OAI.Geometry.Skein.TangleCategory Skein

lemma extendEnds_inj : Injective extendEnds := by
  intro p q h
  apply FramedFamily.spot_ext
  funext x
  exact (transportConormal TangleCategory.planeEquiv).injective
    ((extendEnds_plateCoords p x).symm.trans
    ((congrFun h (plateCoords x)).trans (extendEnds_plateCoords q x)))

private lemma ord_unique {p : Configuration Manifold.Collars.planeDisk} (a b : Ordered p) :
    a = b := by
  have h : a.n = b.n := by
    have s : (OrderedConfig.mk p a).orderedDiagram = (OrderedConfig.mk p b).orderedDiagram :=
      Boundary.ext rfl
    exact congrArg (fun t : Boundary => t.boundary.n) s
  obtain ⟨n, u, i, g, k⟩ := a
  obtain ⟨m, v, j, l, r⟩ := b
  change n = m at h
  subst m
  have rge : range u = range v := Set.ext fun x => ((i x).symm.trans (j x))
  have e := (g.range_inj_of_wellFoundedLT l).mp (by rw [range_comp, range_comp, rge])
  have : u = v := by
    funext x
    obtain ⟨y, hy⟩ := rge.subset (mem_range_self x)
    have : x = y := l.injective ((congrFun e x).symm.trans (congrArg yc hy.symm))
    subst y
    exact hy.symm
  subst v; rfl

lemma keys_ext {p q : OrderedConfig} (h : p.config = q.config) : p = q := by
  obtain ⟨p, u⟩ := p; obtain ⟨q, v⟩ := q
  change p = q at h
  subst q
  rw [ord_unique u v]

lemma orderedDiagram_injective : Injective OrderedConfig.orderedDiagram :=
  fun _ _ h => keys_ext (extendEnds_inj (congrArg Boundary.s h))

lemma ordered_of_extendEnds_eq {p : Configuration Manifold.Collars.planeDisk} {s : Boundary}
    (e : extendEnds p = s.s) :
    Nonempty (Ordered p) := by
  obtain ⟨u, i, j, -⟩ := s.ends.edge
  have h (k) : u k ∈ range plateCoords :=
    plateCoords_range.symm.subset (s.inDisk (i.symm.subset (mem_range_self k)))
  choose v hv using h
  refine ⟨⟨s.boundary.n, v, ?_, ?_, ?_⟩⟩
  · intro x
    rw [← extendEnds_mark, e, i]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, plateCoords_open.injective ((hv a).trans ha)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, (hv a).symm⟩
  · intro a b w
    change (plateCoords (v a)).1 < (plateCoords (v b)).1
    rw [hv, hv]
    exact j w
  · intro x hx
    apply (extendEnds_bb_iff _ _ hx).mp
    rw [e]
    exact s.hasBlackboardEnds _ ((congrArg MovieMap.support e).subset
        ((extendEnds_mark _ _).mpr hx))

lemma extendEnds_onto (s : Boundary) : ∃ p, extendEnds p = s.s := by
  obtain ⟨u, i, -⟩ := s.ends.edge
  let t := plateCoords ⁻¹' MovieMap.support s.s
  have fin : t.Finite :=
    (i.symm ▸ finite_range u : (MovieMap.support s.s).Finite).preimage plateCoords_open.injective.injOn
  let w (x : Manifold.Collars.DiskPoint) :=
    (transportConormal TangleCategory.planeEquiv).symm (s.s (plateCoords x))
  have rank (x : Manifold.Collars.DiskPoint) (hx : x ∈ fin.toFinset) :
      Bijective (w x) := by
    have onto : Surjective (w x) :=
      TangleCategory.planeEquiv.symm.surjective.comp ((s.ends.edge.rank (fin.mem_toFinset.mp hx)).comp TangleCategory.planeEquiv.surjective)

    exact ⟨(LinearMap.injective_iff_surjective (f := (w x).toLinearMap)).mpr onto, onto⟩
  let p : Configuration Manifold.Collars.planeDisk :=
    ⟨fin.toFinset, fun x h => (LinearEquiv.ofBijective (w x).toLinearMap
    (rank x h)).toContinuousLinearEquiv⟩
  refine ⟨p, ?_⟩
  funext y
  by_cases h : y ∈ openDisk
  · obtain ⟨x, rfl⟩ := plateCoords_range.symm.subset h
    rw [extendEnds_plateCoords, FramedPoints.w]
    split
    · exact (transportConormal TangleCategory.planeEquiv).apply_symm_apply _
    · rename_i n
      rw [map_zero]
      exact (not_not.mp (fun a => n (fin.mem_toFinset.mpr a))).symm
  rw [extendEnds_dry _ h]
  exact (not_not.mp (fun a => h (s.inDisk a))).symm

lemma orderedDiagram_surjective : Surjective OrderedConfig.orderedDiagram := by
  intro s
  obtain ⟨p, e⟩ := extendEnds_onto s
  exact ⟨⟨p, (ordered_of_extendEnds_eq e).some⟩, Boundary.ext e⟩

lemma orderedDiagram_nil : OrderedConfig.nil.orderedDiagram = Boundary.empty := by
  apply Boundary.ext
  funext y
  change extendEnds _ y = 0
  by_contra n
  obtain ⟨i, _⟩ := (extendEnds_index OrderedConfig.nil).subset n
  exact Fin.elim0 i

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory

namespace OAI.Geometry.Skein.SignedDisk.TangleCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

open Function Set Filter
open scoped Classical _root_.Topology ContDiff _root_.Manifold
open Projection
open OAI.Geometry.Skein.Lee.Diagram (OrientedBoundary)
open Manifold.Gluing Manifold.Cutting

open MovieMap SignedDisk OAI.Geometry.Skein.TangleCategory Skein

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open OAI.Geometry.Skein.FramedFamily hiding ModelSpace

def raw (s : ConormalField E) : TangleCategory.Frame (vec E) :=
  fun x => TangleCategory.planeEquiv.symm.toContinuousLinearMap.comp (s x)

lemma raw_eq (s : ConormalField E) (x v) :
    TangleCategory.planeEquiv (raw s x v) = s x v := TangleCategory.planeEquiv.apply_symm_apply _

lemma raw_mark (s : ConormalField E) : TangleCategory.support (raw s) = MovieMap.support s := by
  ext x
  change (transportConormal (.refl ℝ E)).symm (s x) ≠ 0 ↔ _
  exact not_congr EmbeddingLike.map_eq_zero_iff

private lemma regular_smooth (f : ℝ × E → Skein.Euclidean 2) z :
    SmoothAt (R.prod (vec E)) (TangleCategory.Euclidean 2) f z ↔ SmoothNear f z := by
  unfold SmoothAt SmoothNear
  apply iff_of_eq
  congr 1
  funext y
  change _ = ContDiffAt ℝ ∞ f (y : ℝ × E)
  rw [← contMDiffAt_iff_contDiffAt]
  conv_rhs =>
    rw [modelWithCornersSelf_prod, ←chartedSpaceSelf_prod]
  rfl

private lemma d_eq (f : E → Skein.Euclidean 2) x :
    FramedFamily.derivAt (vec E) (TangleCategory.Euclidean 2) f x = fderiv ℝ f x :=
  d_self rfl (show Module.finrank ℝ (Skein.Euclidean 2) = 2 by simp [Skein.Euclidean]) f x

lemma reg_family {s : ℝ → ConormalField E} :
    MovieMap.RegularFamily s ↔ FramedFamily.RegularFamily R (vec E) univ (fun t => raw (s t)) := by
  constructor

  · intro h z _
    by_cases hz : z.2 ∈ MovieMap.support (s z.1)
    · obtain ⟨g, i, k, l⟩ := (h _ _).form hz
      refine ⟨TangleCategory.planeEquiv.symm ∘ g,
        (regular_smooth _ _).mpr (i.mono fun _ d =>
          TangleCategory.planeEquiv.symm.contDiff.contDiffAt.comp _ d), ?_⟩
      filter_upwards [k, l] with y hy hdy _
      rw [comp_apply, EmbeddingLike.map_eq_zero_iff]
      have mr : raw (s y.1) y.2 ≠ 0 ↔ y.2 ∈ MovieMap.support (s y.1) :=
        Set.ext_iff.mp (raw_mark _) _
      refine ⟨(mr.trans hy).symm, fun n => ?_⟩
      have m := mr.mp n
      refine ⟨TangleCategory.planeEquiv.symm.surjective.comp ((h _ _).rank m), ?_⟩
      rw [d_eq]
      change fderiv ℝ (TangleCategory.planeEquiv.symm ∘ (fun x : E => g (y.1, x))) y.2 = _
      rw [TangleCategory.planeEquiv.symm.comp_fderiv]
      change _ ∘L fiberDeriv g y = _
      rw [hdy m]; rfl
    refine regularFamilyAt_zero.congr ?_
    simp only [fiberNhds, preimage_univ, nhdsWithin_univ]
    filter_upwards [(h _ _).away hz] with y hy
    have k : y.2 ∉ TangleCategory.support (raw (s y.1)) := by rw [raw_mark]; exact hy
    exact (not_not.mp k).symm
  · intro h a x
    have k := h (a, x) trivial
    refine ⟨fun n => ?_, fun m => ?_, fun m => ?_⟩
    · have u := k.off trivial (by rw [raw_mark]; exact n)
      simp only [raw_mark, fiberNhds, preimage_univ, nhdsWithin_univ] at u
      exact u
    · intro y
      obtain ⟨v, hv⟩ := k.surjective trivial (by rw [raw_mark]; exact m) (TangleCategory.planeEquiv.symm y)
      exact ⟨v, (raw_eq _ _ _).symm.trans ((congrArg TangleCategory.planeEquiv hv).trans
            (TangleCategory.planeEquiv.apply_symm_apply _))⟩

    · obtain ⟨g, i, j⟩ := k
      simp only [raw_mark, d_eq] at j
      refine ⟨TangleCategory.planeEquiv ∘ g,
        ((regular_smooth _ _).mp i).mono (fun _ d => TangleCategory.planeEquiv.contDiff.contDiffAt.comp _ d), ?_, ?_⟩
      · filter_upwards [j] with y hy
        rw [comp_apply, EmbeddingLike.map_eq_zero_iff]
        exact (hy trivial).1.symm
      · filter_upwards [j] with y hy my
        change fderiv ℝ (TangleCategory.planeEquiv ∘ (fun z : E => g (y.1, z))) y.2 = _
        rw [TangleCategory.planeEquiv.comp_fderiv]
        refine (congrArg (TangleCategory.planeEquiv.toContinuousLinearMap.comp)
            ((hy trivial).2 my).2).trans ?_
        exact DFunLike.ext _ _ (fun v => raw_eq _ _ v)

variable {n : ℕ} {M : OpenManifold n}

structure CoordinateChart (M : OpenManifold n) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] where
  map : M.X → E
  tangentEquiv : M.atlas.E ≃L[ℝ] E
  smooth (x) : SmoothAt M (vec E) map x
  jet (x) : FramedFamily.derivAt M (vec E) map x = tangentEquiv.toContinuousLinearMap
  inj : Injective map

namespace CoordinateChart
variable (p : CoordinateChart M E)

def crop (s : ConormalField E) : TangleCategory.Frame M :=
  pullFrame M p.map (raw s)

def extend (w : TangleCategory.Frame M) : ConormalField E :=
  Function.extend p.map (fun x => transportConormal p.tangentEquiv (w x)) 0

lemma crop_eq (s : ConormalField E) (x) :
    p.crop s x = (transportConormal p.tangentEquiv).symm (s (p.map x)) := by
  change (raw s _) ∘L derivAt M _ _ x = _
  rw [p.jet]
  rfl

lemma crop_planeEquiv (s : ConormalField E) (x v) :
    TangleCategory.planeEquiv (p.crop s x v) = s (p.map x) (p.tangentEquiv v) := by
  rw [crop_eq]
  exact TangleCategory.planeEquiv.apply_symm_apply _

lemma crop_mark (s : ConormalField E) (x) :
    x ∈ TangleCategory.support (p.crop s) ↔ p.map x ∈ MovieMap.support s := by
  change p.crop s x ≠ 0 ↔ _
  rw [crop_eq]
  exact not_congr EmbeddingLike.map_eq_zero_iff

lemma extend_eq (w : TangleCategory.Frame M) (x) :
    p.extend w (p.map x) = transportConormal p.tangentEquiv (w x) :=
  p.inj.extend_apply _ _ _

lemma extend_off (w : TangleCategory.Frame M) {y} (h : y ∉ range p.map) :
    p.extend w y = 0 := extend_apply' _ _ _ h

lemma crop_extend (w) : p.crop (p.extend w) = w := by

  funext x
  rw [crop_eq, extend_eq]
  exact (transportConormal p.tangentEquiv).symm_apply_apply _

lemma extend_crop {s : ConormalField E} (h : MovieMap.support s ⊆ range p.map) :
    p.extend (p.crop s) = s := by
  funext y
  by_cases m : y ∈ range p.map
  · obtain ⟨x, rfl⟩ := m
    rw [extend_eq, crop_eq]
    exact (transportConormal p.tangentEquiv).apply_symm_apply _
  rw [extend_off _ _ m]
  exact (not_not.mp (mt (h (a := y)) m)).symm

lemma extend_mark (w : TangleCategory.Frame M) :
    MovieMap.support (p.extend w) = p.map '' TangleCategory.support w := by
  have h x : p.map x ∈ MovieMap.support (p.extend w) ↔ x ∈ TangleCategory.support w := by
    rw [← p.crop_mark, crop_extend]
  apply Subset.antisymm
  · intro y m
    have hr : y ∈ range p.map := by_contra fun n => m (p.extend_off _ n)
    obtain ⟨x, rfl⟩ := hr
    exact ⟨x, (h x).mp m, rfl⟩
  · rintro _ ⟨x, m, rfl⟩
    exact (h x).mpr m

lemma here (x) : LocalDiffeoAt M (vec E) p.map x :=
  (p.smooth x).localDiffeoAt (by rw [p.jet]; exact p.tangentEquiv.bijective)

lemma fiber (z : R.X × M.X) : FiberwiseDiffeoAt R M (vec E) (p.map ∘ Prod.snd) univ z :=
  ⟨trivial, ((p.smooth z.2).comp smoothAt_snd).smoothGermWithin, p.here _⟩

lemma family {s : ℝ → ConormalField E} (h : MovieMap.RegularFamily s) :
    FramedFamily.RegularFamily R M univ (fun t => p.crop (s t)) :=
  fun z _ => (p.fiber z).pull (reg_family.mp h _ trivial)

lemma regular {s : ConormalField E} (h : RegularField s) (x) :
    RegularFrameAt M (p.crop s) x :=
  (p.family h ((0 : ℝ), x) trivial).slice trivial

lemma reg {w : ℝ → TangleCategory.Frame M} (h : FramedFamily.RegularFamily R M univ w)
    {D : Set E} (hc : IsClosed D) (hr : D ⊆ range p.map)
    (hs : ∀ t, MapsTo p.map (TangleCategory.support (w t)) D) :
    MovieMap.RegularFamily (fun t => p.extend (w t)) := by
  rw [reg_family]
  rintro ⟨t, y⟩ _
  by_cases m : y ∈ range p.map
  · obtain ⟨x, rfl⟩ := m
    apply (p.fiber (t, x)).regularFamily_of_pullback
    change RegularFamilyAt R M univ (fun t => p.crop (p.extend (w t))) _
    simp_rw [crop_extend]
    exact h _ trivial
  apply regularFamilyAt_zero.congr
  simp only [fiberNhds, preimage_univ, nhdsWithin_univ]
  filter_upwards [continuous_snd.continuousAt (x := (t, y))
    (hc.isOpen_compl.mem_nhds (mt (@hr _) m))]
    with z hz
  symm
  by_contra e
  have k : z.2 ∈ TangleCategory.support (raw (p.extend (w z.1))) := e
  rw [raw_mark, extend_mark] at k
  exact hz (image_subset_iff.mpr (hs z.1) k)

end CoordinateChart

end

end OAI.Geometry.Skein.SignedDisk.TangleCategory
