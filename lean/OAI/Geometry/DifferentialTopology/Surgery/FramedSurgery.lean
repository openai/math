import OAI.Geometry.DifferentialTopology.Surgery.CollaredCospans
import OAI.Geometry.DifferentialTopology.Surgery.HandleCollars

/-!
Framed surgery replaces one attaching face of each handle by the opposite face. Its trace is a
cospan between the two manifolds.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {I : Type} {A B U V : I → Type}
 [∀ i, TopologicalSpace (A i)]
 [∀ i, TopologicalSpace (B i)]
 [∀ i, TopologicalSpace (U i)]
 [∀ i, TopologicalSpace (V i)]

abbrev sigmaMap (f : ∀ i, A i → B i) : Sigma A → Sigma B :=
  Sigma.map id f

variable {f : ∀ i, A i → B i}

lemma ContinuousInjection.sigmaMap (p : ∀ i, ContinuousInjection (f i)) :
    ContinuousInjection (sigmaMap f) := by
  refine ⟨continuous_sigma fun i => continuous_sigmaMk.comp (p i).continuous, ?_⟩
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := congr_arg Sigma.fst h
  exact congr_arg _ ((p i).inj (sigma_mk_injective h))

lemma continuousInjection_sigma (A : I → Type) [∀ i, TopologicalSpace (A i)] (i : I) :
    ContinuousInjection (Sigma.mk i : A i → Sigma A) :=
  ⟨continuous_sigmaMk, sigma_mk_injective⟩

variable {g : ∀ i, A i → U i} {x : ∀ i, B i → V i} {y : ∀ i, U i → V i}

omit [∀ i, TopologicalSpace (A i)] in
lemma GluingDiagram.sigmaMap (p : ∀ i, GluingDiagram (f i) (g i) (x i) (y i)) :
    GluingDiagram (sigmaMap f) (sigmaMap g) (sigmaMap x) (sigmaMap y) := by
  refine ⟨ContinuousInjection.sigmaMap fun i => (p i).left_inj,
      ContinuousInjection.sigmaMap fun i => (p i).right_inj, ?_⟩
  rintro ⟨i, u⟩ ⟨j, v⟩
  constructor
  · intro e
    obtain rfl : i = j := congr_arg Sigma.fst e
    obtain ⟨a, rfl, rfl⟩ := ((p i).intersection _ _).mp (sigma_mk_injective e)
    exact ⟨⟨i, a⟩, rfl, rfl⟩
  rintro ⟨⟨k, t⟩, l, r⟩
  rw [← l, ← r]
  exact congr_arg (Sigma.mk k) ((p k).comm_apply t)

lemma PushoutDiagram.sigmaMap (p : ∀ i, PushoutDiagram (f i) (g i) (x i) (y i)) :
    PushoutDiagram (sigmaMap f) (sigmaMap g) (sigmaMap x) (sigmaMap y) := by
  refine ⟨GluingDiagram.sigmaMap fun i => (p i).toGluingDiagram,
    ContinuousInjection.sigmaMap fun i => (p i).overlap_left_inj,
    ContinuousInjection.sigmaMap fun i => (p i).overlap_right_inj, ?_⟩
  rintro ⟨i, t⟩
  rcases (p i).cover t with ⟨u,rfl⟩|⟨v,rfl⟩
  · exact .inl ⟨⟨i, u⟩, rfl⟩
  · exact .inr ⟨⟨i, v⟩, rfl⟩

def sigmaHomeomorph (e : ∀ i, A i ≃ₜ B i) : Sigma A ≃ₜ Sigma B where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

variable {J : Type} {D : J → Type}
 [∀ i, TopologicalSpace (D i)]

variable [∀ i, CompactSpace (A i)] [Finite I] [∀ j, T2Space (D j)]

def reindexHomeomorph (e : I ≃ J) (f : ∀ i, A i ≃ₜ D (e i)) : Sigma A ≃ₜ Sigma D :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.sigmaCongr e (fun i => (f i).toEquiv))
    (continuous_sigma fun i => continuous_sigmaMk.comp (f i).continuous)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y A : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {I : Type} {K L R Z V T : I → Type}
 [∀ i, TopologicalSpace (K i)]
 [∀ i, TopologicalSpace (L i)]
 [∀ i, TopologicalSpace (R i)]
 [∀ i, TopologicalSpace (Z i)]
 [∀ i, TopologicalSpace (V i)]
 [∀ i, TopologicalSpace (T i)]
variable [Finite I]
 [∀ i, CompactSpace (K i)] [∀ i, T2Space (K i)]
 [∀ i, CompactSpace (L i)] [∀ i, T2Space (L i)]
 [∀ i, CompactSpace (R i)] [∀ i, T2Space (R i)]
 [∀ i, CompactSpace (Z i)] [∀ i, T2Space (Z i)]
 [∀ i, CompactSpace (V i)] [∀ i, T2Space (V i)]
 [∀ i, CompactSpace (T i)] [∀ i, T2Space (T i)]

variable {l : Sigma L → X} {r : Sigma R → Y}
  {d : Sigma K → A} {i : A → X} {j : A → Y}
  {f : ∀ s, L s → Z s} {g : ∀ s, R s → Z s}
  {a : ∀ s, K s → L s} {b : ∀ s, K s → R s}
  {u : CospanClass X Y}

abbrev sigmaHomotopy {L Z : I → Type} (m : ∀ h, L h × Time → Z h) (x : Sigma L × Time) : Sigma Z :=
  ⟨x.1.1, m x.1.1 (x.1.2, x.2)⟩

omit [Finite I] [∀ (i : I), CompactSpace (L i)] [∀ (i : I), T2Space (L i)]
  [∀ (i : I), CompactSpace (Z i)] [∀ (i : I), T2Space (Z i)] [∀ (i : I), CompactSpace (V i)]
  [∀ (i : I), T2Space (V i)] in
lemma pushout_collarFamily {m : ∀ s, L s × Time → V s} {n : ∀ s, Z s → V s}
    (v : ∀ s, PushoutDiagram (cylinderInclusion (L s) 1) (f s) (m s) (n s)) :
    PushoutDiagram (cylinderInclusion (Sigma L) 1) (sigmaMap f) (sigmaHomotopy m) (sigmaMap n) :=
  (PushoutDiagram.sigmaMap v).transport Homeomorph.sigmaProdDistrib (.refl _) (.refl _)
    (a := cylinderInclusion (Sigma L) 1) (fun _ => rfl) (fun _ => rfl)

omit [T2Space A] [∀ (i : I), T2Space (K i)] in
omit [∀ (i : I), T2Space (L i)] [∀ (i : I), T2Space (R i)] [∀ (i : I), CompactSpace (T i)] in
lemma cylinderCommutes_of_collars
    {m : ∀ s, L s × Time → V s} {n : ∀ s, Z s → V s}
    {p : ∀ s, R s × Time → T s} {q : ∀ s, Z s → T s}
    (ax : PushoutDiagram (sigmaMap a) d l i) (bx : PushoutDiagram (sigmaMap b) d r j)
    (e : CommonGluing l r (sigmaMap f) (sigmaMap g) (IdentifiedAlong i j) u)
    (v : ∀ s, PushoutDiagram (cylinderInclusion (L s) 1) (f s) (m s) (n s))
    (w : ∀ s, PushoutDiagram (cylinderInclusion (R s) 1) (g s) (p s) (q s))
    (cv : ∀ s, InterpolatingCospan (a s) (b s) (m s ∘ cylinderInclusion _ 0)
      (n s ∘ g s) (m s ∘ Prod.map (a s) id))
    (cw : ∀ s, InterpolatingCospan (a s) (b s) (q s ∘ f s)
      (p s ∘ cylinderInclusion _ 0) (p s ∘ Prod.map (b s) unitInterval.symm)) :
    CylinderCommutes u := by
  have h1 := e.withCylinder ax (pushout_collarFamily v)
  have e' : CommonGluing r l (sigmaMap g) (sigmaMap f) (IdentifiedAlong j i) u.reverse :=
    e.swap.congr fun x y => exists_congr fun _ => and_comm
  have h2 := (e'.withCylinder bx (pushout_collarFamily w)).swap
  rw [CospanClass.withCylinder, rev_mul, CospanClass.reverse_reverse, rev_cyl] at h2
  choose t et eg eh using fun s => (cv s).compatible_homeomorph (cw s)
  exact h1.compare h2 ax.cover bx.cover (sigmaHomeomorph t)
    (fun x => congr_arg (Sigma.mk x.1) (et _ x.2))
    (fun y => congr_arg (Sigma.mk y.1) (eg _ y.2))
    (fun k => congr_arg (Sigma.mk k.1.1) (eh _ (k.1.2, k.2)))

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y A : Type}
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace A] [CompactSpace A] [T2Space A]

variable {I : Type}

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

@[simp] lemma euclidean_rank (n : ℕ) : Module.finrank ℝ (Euclidean n) = n := by simp [Euclidean]

abbrev AttachingFaces (k m : I → ℕ) := Σ i, AttachingFace (Euclidean (k i)) (Euclidean (m i))

abbrev Handles (k m : I → ℕ) := Σ i, Handle (Euclidean (k i)) (Euclidean (m i))

abbrev HandleCorners (k m : I → ℕ) := Σ i, HandleCorner (Euclidean (k i)) (Euclidean (m i))

abbrev attachingInclusion (k m : I → ℕ) : AttachingFaces k m → Handles k m :=
  sigmaMap (fun _ => face)

abbrev beltInclusion (k m : I → ℕ) : AttachingFaces m k → Handles k m :=
  sigmaMap (fun _ => wall)

abbrev cornerToAttaching (k m : I → ℕ) : HandleCorners k m → AttachingFaces k m :=
  sigmaMap (fun _ => edge)

abbrev cornerToBelt (k m : I → ℕ) : HandleCorners k m → AttachingFaces m k :=
  sigmaMap (fun _ => corner)

abbrev swapCorners (k m : I → ℕ) : HandleCorners k m ≃ₜ HandleCorners m k :=
  sigmaHomeomorph fun _ => Homeomorph.prodComm _ _

abbrev swapHandles (k m : I → ℕ) : Handles k m ≃ₜ Handles m k :=
  sigmaHomeomorph fun _ => Homeomorph.prodComm _ _

lemma continuousInjection_corners (k m : I → ℕ) : ContinuousInjection (cornerToAttaching k m) :=
  ContinuousInjection.sigmaMap fun _ => continuousInjection_edge

lemma gluingDiagram_handles (k m : I → ℕ) :
    GluingDiagram (cornerToAttaching k m) (cornerToBelt k m) (attachingInclusion k m)
      (beltInclusion k m) :=
  GluingDiagram.sigmaMap fun _ => gluingDiagram_handle

variable {k m : I → ℕ} [Finite I]
         {l : AttachingFaces k m → X} {r : AttachingFaces m k → Y} {i : A → X} {j : A → Y}
         {d : HandleCorners k m → A} {u : CospanClass X Y}

omit [T2Space A] in

/-- A cylinder can be attached to either end of the trace with the same result. -/
lemma cylinderCommutes_handles
    (ax : PushoutDiagram (cornerToAttaching k m) d l i) (bx : PushoutDiagram
        (cornerToBelt k m) d r j)
    (e : CommonGluing l r (attachingInclusion k m) (beltInclusion k m) (IdentifiedAlong i j) u) :
    CylinderCommutes u :=
  cylinderCommutes_of_collars ax bx e
    (fun _ => pushout_handle) (fun _ => pushoutDiagram_reverse)
    (fun _ => interpolatingCospan_handle) (fun _ => interpolatingCospan_reverse)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X : Type}
 [TopologicalSpace X]

open Metric

variable {I : Type} {n m : ℕ} {k h : I → ℕ}

abbrev Sphere (n : ℕ) := UnitSphere (Euclidean n)

abbrev AttachingModel (n m : ℕ) := Sphere n × Euclidean m

abbrev attachingRegion (n m : ℕ) := {p : AttachingModel n m | ‖p.2‖ ≤ 1}

abbrev AttachingMaps (k h : I → ℕ) (X : Type) := ∀ i, AttachingModel (k i) (h i) → X

abbrev toAttachingModel (z : AttachingFace (Euclidean n) (Euclidean m)) : AttachingModel n m :=
  (z.1, z.2.val)

abbrev toAttachingFace (z : AttachingModel n m) (w : ‖z.2‖ ≤ 1) :
    AttachingFace (Euclidean n) (Euclidean m) :=
  (z.1, ⟨z.2, mem_closedBall_zero_iff.mpr w⟩)

lemma toAttachingModel_attachingRegion (z : AttachingFace (Euclidean n) (Euclidean m)) :
    toAttachingModel z ∈ attachingRegion n m := z.2.le

lemma range_toAttachingModel (n m : ℕ) :
    range (toAttachingModel (n := n) (m := m)) = attachingRegion n m :=
  Subset.antisymm (range_subset_iff.mpr toAttachingModel_attachingRegion)
    (fun z w => ⟨toAttachingFace z w, rfl⟩)

lemma continuousInjection_toAttachingModel (n m : ℕ) :
    ContinuousInjection (toAttachingModel (n := n) (m := m)) :=
  (ContinuousInjection.id _).prod (.subtype _)

lemma compact_attachingRegion (n m : ℕ) : IsCompact (attachingRegion n m) :=
  range_toAttachingModel n m ▸ isCompact_range (continuousInjection_toAttachingModel n m).continuous

def attachingMap (f : AttachingMaps k h X) (z : AttachingFaces k h) := f z.1 (toAttachingModel z.2)

def indexedFace (_f : AttachingMaps k h X) (i : I) (z : AttachingModel (k i) (h i))
    (w : ‖z.2‖ ≤ 1) :
    AttachingFaces k h :=
  ⟨i, toAttachingFace z w⟩

omit [TopologicalSpace X] in lemma attachingMap_indexedFace (f : AttachingMaps k h X) (i : I) (z : AttachingModel (k i) (h i)) (w : ‖z.2‖ ≤ 1) :
    attachingMap f (indexedFace f i z w) = f i z := rfl

abbrev coreMap (f : AttachingMaps k h X) (i : I) := fun x : Sphere (k i) => f i (x, 0)

def cores (f : AttachingMaps k h X) := ⋃ i, range (coreMap f i)

-- The exterior covers the complement of the open attaching regions.
def closedExterior (f : AttachingMaps k h X) := (⋃ i, f i '' {z | ‖z.2‖ < 1})ᶜ

def coreExterior (f : AttachingMaps k h X) := (cores f)ᶜ

variable [SmoothRetract X]

structure FramedAttachment (f : AttachingMaps k h X) : Prop where
  regularAt : ∀ i, ∀ z : AttachingModel (k i) (h i), ‖z.2‖ ≤ 1 → RegularAt (f i) z
  inj : Injective (attachingMap f)

variable {f : AttachingMaps k h X}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma mem_attachingImage (f : AttachingMaps k h X) (i : I) (z : AttachingModel (k i) (h i))
    (w : ‖z.2‖ ≤ 1) :
    f i z ∈ range (attachingMap f) := ⟨indexedFace f i z w, rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma exterior_or_interior (f : AttachingMaps k h X) (x : X) :
    x ∈ closedExterior f ∨ ∃ i, ∃ z : AttachingModel (k i) (h i), ‖z.2‖ < 1 ∧ f i z = x := by
  by_cases w : x ∈ closedExterior f
  · exact .inl w
  exact .inr (mem_iUnion.mp (not_not.mp w))

omit [TopologicalSpace X] [SmoothRetract X] in
lemma mem_attachment_or_exterior (f : AttachingMaps k h X) (x : X) :
    x ∈ range (attachingMap f) ∨ x ∈ closedExterior f := by
  rcases exterior_or_interior f x with p|⟨i,z,w,rfl⟩
  · exact .inr p
  exact .inl (mem_attachingImage f i z w.le)

omit [TopologicalSpace X] [SmoothRetract X] in
lemma coreMap_mem (f : AttachingMaps k h X) (i : I) (x : Sphere (k i)) : f i (x, 0) ∈ cores f :=
  mem_iUnion.mpr ⟨i, x, rfl⟩

omit [TopologicalSpace X] [SmoothRetract X] in
lemma closedExterior_subset_coreExterior (f : AttachingMaps k h X) :
    closedExterior f ⊆ coreExterior f := by
  intro x w d
  obtain ⟨i, y, rfl⟩ := mem_iUnion.mp d
  exact w (mem_iUnion.mpr ⟨i, (y, 0), by simp, rfl⟩)

namespace FramedAttachment
variable (p : FramedAttachment f)
include p

lemma index_eq {i j : I}
    {z : AttachingModel (k i) (h i)} {w : AttachingModel (k j) (h j)}
    (u : ‖z.2‖ ≤ 1) (v : ‖w.2‖ ≤ 1)
    (e : f i z = f j w) : i = j :=
  congr_arg Sigma.fst (p.inj (a₁ := indexedFace f _ z u) (a₂ := indexedFace f _ w v) e)

lemma coords_eq {i : I} {z w : AttachingModel (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) (v : ‖w.2‖ ≤ 1)
    (e : f i z = f i w) : z = w := by
  have d := sigma_mk_injective (p.inj (a₁ := indexedFace f _ z u) (a₂ := indexedFace f _ w v) e)
  simpa only using congr_arg toAttachingModel d

lemma attachingRegion_injectiveRegularOn (i : I) :
    InjectiveRegularOn (f i) (attachingRegion (k i) (h i)) :=
  ⟨p.regularAt i, fun _ u _ v => p.coords_eq u v⟩

lemma continuousInjection : ContinuousInjection (attachingMap f) := ⟨continuous_sigma (fun i =>
  (p.attachingRegion_injectiveRegularOn i).cont.comp_continuous (continuousInjection_toAttachingModel _ _).continuous (fun z => toAttachingModel_attachingRegion z)), p.inj⟩

lemma mem_closedExterior_iff {i : I} {z : AttachingModel (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ closedExterior f ↔ ‖z.2‖ = 1 := by
  constructor
  · intro h
    exact u.eq_or_lt.resolve_right (fun q => h (mem_iUnion.mpr ⟨i, z, q, rfl⟩))
  intro q h
  obtain ⟨j, w, s, t⟩ := mem_iUnion.mp h
  obtain rfl := p.index_eq u s.le t.symm
  rw [p.coords_eq u s.le t.symm] at q
  exact s.ne q

lemma mem_cores_iff {i : I} {z : AttachingModel (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ cores f ↔ z.2 = 0 := by
  constructor
  · intro h
    obtain ⟨j, x, e⟩ := mem_iUnion.mp h
    change f j (x, 0) = _ at e
    obtain rfl := p.index_eq u (w := (x, 0)) (by simp) e.symm
    rw [p.coords_eq u (w := (x, 0)) (by simp) e.symm]
  intro d
  rcases z with ⟨x, v⟩
  obtain rfl : v = 0 := d
  exact coreMap_mem f i x

lemma mem_coreExterior_iff {i : I} {z : AttachingModel (k i) (h i)}
    (u : ‖z.2‖ ≤ 1) : f i z ∈ coreExterior f ↔ z.2 ≠ 0 :=
  (p.mem_cores_iff u).not

lemma attachingMap_mem_closedExterior_iff (v : AttachingFaces k h) :
    attachingMap f v ∈ closedExterior f ↔ v ∈ range (cornerToAttaching k h) := by
  constructor
  · intro w
    obtain ⟨i, x, y⟩ := v
    obtain ⟨z, rfl⟩ :=
      (unitCircleSet_boundaryInclusion y).mpr ((p.mem_closedExterior_iff (i := i)
            (z := toAttachingModel (x, y)) y.le).mp w)
    exact ⟨⟨i, x, z⟩, rfl⟩
  · rintro ⟨⟨i, x, y⟩, rfl⟩
    exact (p.mem_closedExterior_iff (z := (x, y.val)) y.unit.le).mpr y.unit

lemma isClosed_closedExterior : IsClosed (closedExterior f) := by
  apply (isOpen_iUnion _).isClosed_compl
  intro i
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, w, rfl⟩
  change ‖z.2‖ < 1 at w
  exact (p.regularAt _ _ w.le).image_mem_nhds ((isOpen_lt (continuous_norm.comp continuous_snd)
    continuous_const).mem_nhds w)

lemma isCompact_cores [Finite I] : IsCompact (cores f) := by
  apply isCompact_iUnion
  intro i
  apply isCompact_range
  have v : Continuous (fun x : Sphere (k i) => (x, (0 : Euclidean (h i)))) := by fun_prop
  exact (p.attachingRegion_injectiveRegularOn i).cont.comp_continuous v
    (fun x => by simp [attachingRegion])

lemma isOpen_coreExterior [Finite I] : IsOpen (coreExterior f) :=
  p.isCompact_cores.isClosed.isOpen_compl

def cornerEmbedding : HandleCorners k h → closedExterior f :=
  fun x => ⟨attachingMap f (cornerToAttaching k h x), (p.attachingMap_mem_closedExterior_iff _).mpr
      ⟨x, rfl⟩⟩

lemma attaching_pushout :
    PushoutDiagram (cornerToAttaching k h) p.cornerEmbedding (attachingMap f)
      (Subtype.val : closedExterior f → X) := by
  refine ⟨⟨p.continuousInjection, ContinuousInjection.subtype _, ?_⟩,
    continuousInjection_corners _ _, ((continuousInjection_corners _ _).join p.continuousInjection).codRestrict _, ?_⟩
  · intro z y
    constructor
    · intro d
      obtain ⟨q, rfl⟩ := (p.attachingMap_mem_closedExterior_iff z).mp (d.symm ▸ y.prop)
      exact ⟨q, rfl, Subtype.ext d⟩
    rintro ⟨q, rfl, rfl⟩; rfl
  · intro x
    exact (mem_attachment_or_exterior f x).imp id fun w => ⟨⟨x, w⟩, rfl⟩

end FramedAttachment

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Framed surgery with dual charts on the resulting manifold. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X]
 [TopologicalSpace Y]

variable [SmoothRetract X] [SmoothRetract Y]
variable {I : Type} {n m : ℕ} {k h : I → ℕ}

abbrev radialArc (x : Sphere n) (y : Sphere m) (r : ℝ) : AttachingModel n m := (x, r • y.val)

lemma radial_normal_norm (x : Sphere n) (y : Sphere m) {r : ℝ} (p : 0 ≤ r) :
    ‖(radialArc x y r).2‖ = r := norm_ofPolar (q := (y, r)) p

lemma radial_mem_attachingRegion (x : Sphere n) (y : Sphere m) {r} (d : r ∈ Ioc (0 : ℝ) 1) :
    ‖(radialArc x y r).2‖ ≤ 1 :=
  (radial_normal_norm x y d.1.le).le.trans d.2

structure FramedSurgery (f : AttachingMaps k h X) (g : AttachingMaps h k Y) (c : X → Y) : Prop where
  source : FramedAttachment f
  target : FramedAttachment g
  regular : InjectiveRegularOn c (coreExterior f)
  exterior_image : c '' coreExterior f = coreExterior g
  swaps_radii : ∀ (i : I) (x : Sphere (k i)) (y : Sphere (h i)) {r}, r ∈ Ioc (0 : ℝ) 1 →
    c (f i (radialArc x y r)) = g i (radialArc y x r)

variable {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

lemma FramedAttachment.radialArc_mem (a : FramedAttachment f)
    (i : I) (x : Sphere (k i)) (y : Sphere (h i)) {r} (d : r ∈ Ioc (0 : ℝ) 1) :
    f i (radialArc x y r) ∈ coreExterior f :=
  (a.mem_coreExterior_iff (radial_mem_attachingRegion x y d)).mpr (ofPolar_ne (q := (y, r)) d.1)

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

lemma maps : MapsTo c (coreExterior f) (coreExterior g) := a.exterior_image ▸ mapsTo_image _ _

lemma bij : BijOn c (coreExterior f) (coreExterior g) :=
  ⟨a.maps, a.regular.inj, a.exterior_image.symm.subset⟩

lemma maps_corner (p : HandleCorners k h) :
    c (attachingMap f (cornerToAttaching k h p)) = attachingMap g (cornerToBelt k h p) := by
  simpa [radialArc, attachingMap, cornerToAttaching, cornerToBelt, sigmaMap, Sigma.map,
      toAttachingModel, corner, edge, boundaryInclusion] using
    a.swaps_radii _ p.2.1 p.2.2 (right_mem_Ioc.mpr zero_lt_one)

omit a [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] in
lemma exists_radial_coords {z : AttachingModel n m} (w : z.2 ≠ 0) :
    ∃ y, z = radialArc z.1 y ‖z.2‖ :=
  ⟨unitDir w, Prod.ext rfl (show z.2 = ‖z.2‖ • (unitDir w).val from by simp [unitDir, w])⟩

lemma mem_closedExterior_iff {x : X} (w : x ∈ coreExterior f) :
    c x ∈ closedExterior g ↔ x ∈ closedExterior f := by
  constructor
  · intro d j
    obtain ⟨i, z, r, rfl⟩ := mem_iUnion.mp j
    change ‖z.2‖ < 1 at r
    obtain ⟨y, e⟩ := exists_radial_coords ((a.source.mem_coreExterior_iff r.le).mp w)
    rw [e, a.swaps_radii] at d
    · exact d (mem_iUnion.mpr ⟨i, _, by
        rw [mem_ofPred, radial_normal_norm]
        · exact r
        exact norm_nonneg _, rfl⟩)
    exact ⟨norm_pos_iff.mpr ((a.source.mem_coreExterior_iff r.le).mp w), r.le⟩
  intro d j
  obtain ⟨i, z, r, q⟩ := mem_iUnion.mp j
  change ‖z.2‖ < 1 at r
  have v := (a.target.mem_coreExterior_iff r.le).mp (q ▸ a.maps w)
  obtain ⟨y, e⟩ := exists_radial_coords v
  have s := And.intro (norm_pos_iff.mpr v) r.le
  rw [e, ← a.swaps_radii _ y _ s] at q
  have k := a.regular.inj (a.source.radialArc_mem _ _ _ s) w q
  exact d (mem_iUnion.mpr ⟨i, radialArc y z.1 ‖z.2‖, by rw [mem_ofPred, radial_normal_norm _ _ (norm_nonneg _)]; exact r, k⟩)

lemma bij_closedExterior : BijOn c (closedExterior f) (closedExterior g) := by
  refine ⟨fun _ w => (a.mem_closedExterior_iff (closedExterior_subset_coreExterior f w)).mpr w,
      a.regular.inj.mono (closedExterior_subset_coreExterior f), ?_⟩
  rintro y w
  obtain ⟨x, p, rfl⟩ := a.bij.surjOn (closedExterior_subset_coreExterior g w)
  exact ⟨x, (a.mem_closedExterior_iff p).mp w, rfl⟩

lemma exterior_homeomorph [CompactSpace X] :
    ∃ q : closedExterior f ≃ₜ closedExterior g, (∀ x, (q x).val = c x) := by
  have : CompactSpace (closedExterior f) :=
    isCompact_iff_compactSpace.mp a.source.isClosed_closedExterior.isCompact
  have pc :
      Continuous (fun x : closedExterior f => (⟨c x.val, a.bij_closedExterior.mapsTo x.prop⟩ :
            closedExterior g)) :=
    (a.regular.cont.comp_continuous continuous_subtype_val
      (fun x : closedExterior f => closedExterior_subset_coreExterior f x.prop)).subtype_mk _
  obtain ⟨q, q0⟩ := (show ContinuousInjection _ from ⟨pc, fun _ _ h =>
    Subtype.ext (a.bij_closedExterior.injOn (Subtype.prop _) (Subtype.prop _) (congr_arg Subtype.val h))⟩).exists_homeomorph (by
    rintro ⟨y, r⟩
    obtain ⟨x, w, rfl⟩ := a.bij_closedExterior.surjOn r
    exact ⟨⟨x, w⟩, rfl⟩)
  refine ⟨q, fun x => ?_⟩
  change (⇑q x).val = _
  rw [q0]

lemma exterior_pushout [CompactSpace X] :
    PushoutDiagram (cornerToBelt k h) a.source.cornerEmbedding (attachingMap g)
      (fun z : closedExterior f => c z.val) := by
  obtain ⟨e, q⟩ := a.exterior_homeomorph
  rw [show (fun z : closedExterior f => c z.val) = Subtype.val ∘ e from funext fun z => (q z).symm]
  refine a.target.attaching_pushout.transport (.refl _) e (swapCorners k h)
    (fun _ => rfl) (fun z => Subtype.ext ((q _).trans (a.maps_corner z)))

lemma of_leftInvOn {d : Y → X} (d0 : InjectiveRegularOn d (coreExterior g))
    (inv : LeftInvOn d c (coreExterior f)) :
    FramedSurgery g f d := by
  refine ⟨a.target, a.source, d0, ?_, ?_⟩
  · rw [← a.exterior_image, ← image_comp, image_congr (show EqOn (d ∘ c) id _ from inv), image_id]
  · intro i x y r p
    rw [← a.swaps_radii _ _ _ p]
    exact inv (a.source.radialArc_mem _ _ _ p)

lemma exists_partialHomeomorph [Nonempty X] [Finite I] :
    ∃ e : OpenPartialHomeomorph X Y, ⇑e = c ∧ e.source = coreExterior f ∧
      e.target = coreExterior g ∧ FramedSurgery g f (⇑e.symm) := by
  obtain ⟨e, s, rfl⟩ := a.regular.exists_partialHomeomorph a.source.isOpen_coreExterior
  have t : e.target = coreExterior g := by rw [← e.image_source_eq_target,s,a.exterior_image]
  refine ⟨e, rfl, s, t, a.of_leftInvOn ?_ ?_⟩
  · rw [← t]; exact InjectiveRegularOn.inverts (s.symm ▸ a.regular)
  rw [← s]; exact e.leftInvOn

lemma swap [Nonempty X] [Finite I] :
    ∃ d, FramedSurgery g f d ∧ LeftInvOn d c (coreExterior f) ∧ LeftInvOn c d (coreExterior g) := by
  obtain ⟨e, rfl, s, t, b⟩ := a.exists_partialHomeomorph
  exact ⟨_, b, s ▸ e.leftInvOn, t ▸ e.symm.leftInvOn⟩

end FramedSurgery

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

def crossingIndex (f : AttachingMaps k h X) (c : X → Y) (x : X) (y : Y) : Prop :=
  x ∈ closedExterior f ∧ c x = y

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y]
  [CompactSpace Y] [Finite I] in
lemma attaches_through_exterior :
    IdentifiedAlong (Subtype.val : closedExterior f → X) (fun z => c z.val) =
      crossingIndex f c := by
  funext x y
  exact propext
   ⟨by rintro ⟨z,rfl,d⟩; exact ⟨z.prop,d⟩,
    fun ⟨w, d⟩ => ⟨(⟨x, w⟩ : closedExterior f), rfl, d⟩⟩

namespace FramedSurgery
variable (a : FramedSurgery f g c)
include a

omit [CompactSpace Y] in
lemma exists_gluingTrace :
    ∃ u, CommonGluing (attachingMap f) (attachingMap g) (attachingInclusion k h) (beltInclusion k h)
      (crossingIndex f c) u := by
  have : CompactSpace (closedExterior f) :=
    isCompact_iff_compactSpace.mp a.source.isClosed_closedExterior.isCompact
  rw [← attaches_through_exterior]
  exact exists_commonGluing a.source.attaching_pushout a.exterior_pushout
    (gluingDiagram_handles k h)

def trace (a : FramedSurgery f g c) : CospanClass X Y := a.exists_gluingTrace.choose

omit [CompactSpace Y] in
lemma gluing_trace :
    CommonGluing (attachingMap f) (attachingMap g) (attachingInclusion k h) (beltInclusion k h)
      (crossingIndex f c) a.trace :=
  a.exists_gluingTrace.choose_spec

lemma cylinderCommutes : CylinderCommutes a.trace := by
  have : CompactSpace (closedExterior f) :=
    isCompact_iff_compactSpace.mp a.source.isClosed_closedExterior.isCompact
  exact cylinderCommutes_handles a.source.attaching_pushout a.exterior_pushout (by rw [attaches_through_exterior]; exact a.gluing_trace)

omit [CompactSpace Y] in
lemma trace_unique {u : CospanClass X Y} (w : CommonGluing (attachingMap f) (attachingMap g)
      (attachingInclusion k h) (beltInclusion k h) (crossingIndex f c) u) :
    a.trace = u :=
  a.gluing_trace.unique w

omit [CompactSpace X] [CompactSpace Y] [Finite I] in
lemma dual_relation {d : Y → X} (inv : LeftInvOn d c (coreExterior f)) :
    crossingIndex g d = fun y x => crossingIndex f c x y := by
  funext y x
  refine propext ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, r, rfl⟩ := a.bij_closedExterior.surjOn w
    rw [inv (closedExterior_subset_coreExterior f r)]
    exact ⟨r, rfl⟩
  rintro ⟨w, rfl⟩
  exact ⟨a.bij_closedExterior.mapsTo w, inv (closedExterior_subset_coreExterior f w)⟩

lemma dual {d : Y → X} (b : FramedSurgery g f d) (inv : LeftInvOn d c (coreExterior f)) :
    b.trace = a.trace.reverse := by
  apply b.trace_unique
  have h :
      CommonGluing (attachingMap g) (attachingMap f) (attachingInclusion h k) (beltInclusion h k) (crossingIndex g d)
        (graphClass (Homeomorph.refl Y) •• a.trace.reverse •• graphClass (Homeomorph.refl X).symm) := by
    rw [a.dual_relation inv]
    refine a.gluing_trace.swap.conjugate (.refl _) (.refl _) (swapHandles h k) (.refl _) (.refl _)
      ?_ ?_ ?_ ?_ ?_ <;> intros <;> rfl
  simpa using h

lemma rev [Nonempty X] :
    ∃ d, ∃ b : FramedSurgery g f d, b.trace = a.trace.reverse ∧
      LeftInvOn d c (coreExterior f) ∧ LeftInvOn c d (coreExterior g) := by
  obtain ⟨d, b, v, w⟩ := a.swap
  exact ⟨d, b, a.dual b v, v, w⟩

end FramedSurgery

end

end OAI.Geometry.DifferentialTopology.Surgery
