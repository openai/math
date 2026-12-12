import OAI.Geometry.DifferentialTopology.RadialDiffeomorphisms
import OAI.Geometry.DifferentialTopology.Surgery.RadialInterpolation

/-!
The disk collar and the two attaching faces of a product of disks give explicit pushout diagrams for
a handle.
-/

/-! Round disks, and collar expansion. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

open Metric
variable {E : Type} [NormedAddCommGroup E]

abbrev Disk (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0 : E) 1)

lemma Disk.le (x : Disk E) : ‖x.val‖ ≤ 1 :=
  mem_closedBall_zero_iff.mp x.prop

def boundaryInclusion (x : UnitSphere E) : Disk E := ⟨x.val, mem_closedBall_zero_iff.mpr x.unit.le⟩

instance : Zero (Disk E) := ⟨⟨0, mem_closedBall_zero_iff.mpr (by simp)⟩⟩

lemma continuousInjection_boundaryInclusion (E : Type) [NormedAddCommGroup E] :
    ContinuousInjection (boundaryInclusion : UnitSphere E → _) :=
  (ContinuousInjection.subtype _).codRestrict _

lemma unitCircleSet_boundaryInclusion (x : Disk E) : x ∈ range boundaryInclusion ↔ ‖x.val‖ = 1 := by
  constructor
  · rintro ⟨x, rfl⟩; exact x.unit
  intro h
  exact ⟨⟨x.val, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩

lemma not_mem_boundary_iff (x : Disk E) : x ∉ range boundaryInclusion ↔ ‖x.val‖ < 1 :=
  (unitCircleSet_boundaryInclusion x).not.trans x.le.lt_iff_ne.symm

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma RadialCoordinates.disk (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    RadialCoordinates (X := Disk E) (range boundaryInclusion) Subtype.val norm := by
  refine ⟨ContinuousInjection.subtype _, ?_, unitCircleSet_boundaryInclusion,
      (continuousInjection_boundaryInclusion E).isClosedEmbedding.isClosed_range,
      fun _ => norm_pos_iff.mpr, ?_⟩
  · intro v
    rw [Subtype.range_coe_subtype]; exact mem_closedBall_zero_iff
  · simp +contextual [norm_smul ]

def halve (x : Disk E) : Disk E := ⟨(2 : ℝ)⁻¹ • x.val, mem_closedBall_zero_iff.mpr (by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]; linarith [x.le])⟩

/-- Shrink the sphere radially to half its radius. -/
def diskCollar (z : UnitSphere E × Time) : Disk E :=
  ⟨(1-z.2.val/2) • z.1.val, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [z.2.prop.2]), z.1.unit]
    linarith [z.2.prop.1])⟩

omit [FiniteDimensional ℝ E] in
lemma norm_diskCollar (z : UnitSphere E × Time) : ‖(diskCollar z).val‖ = 1-z.2.val/2 :=
  norm_ofPolar (q := (_, 1-z.2.val/2)) (by dsimp; linarith [z.2.prop.2])

omit [FiniteDimensional ℝ E] in
lemma norm_halve (x : Disk E) : ‖(halve x).val‖ = (2 : ℝ)⁻¹*‖x.val‖ := by
  simp [halve, norm_smul]

omit [FiniteDimensional ℝ E] in
lemma halve_range (x : Disk E) : x ∈ range halve ↔ ‖x.val‖ ≤ 1/2 := by
  constructor
  · rintro ⟨z, rfl⟩; rw [norm_halve]; linarith [z.le]
  intro h
  refine ⟨⟨(2 : ℝ) • x.val,
    mem_closedBall_zero_iff.mpr (by rw [norm_smul,Real.norm_of_nonneg (by norm_num)]; linarith)⟩,
    Subtype.ext (by simp [halve])⟩

omit [FiniteDimensional ℝ E] in
lemma diskCollar_range (x : Disk E) : x ∈ range diskCollar ↔ 1/2 ≤ ‖x.val‖ := by
  constructor
  · rintro ⟨z, rfl⟩; rw [norm_diskCollar]; linarith [z.2.prop.2]
  intro h
  have : Nonempty (UnitSphere E) := ⟨unitDir (norm_pos_iff.mp (by linarith))⟩
  refine ⟨(direction x.val, ⟨(1-‖x.val‖)*2, by constructor <;> linarith [x.le]⟩), Subtype.ext ?_⟩
  simp [diskCollar]

omit [FiniteDimensional ℝ E] in
@[simp] lemma diskCollar_top (x : UnitSphere E) : diskCollar (x, 0) = boundaryInclusion x := by
  ext; simp [diskCollar, boundaryInclusion]

omit [FiniteDimensional ℝ E] in
@[simp] lemma diskCollar_bot (x : UnitSphere E) :
    diskCollar (x, 1) = halve (boundaryInclusion x) := by
  apply Subtype.ext
  dsimp [diskCollar, halve, boundaryInclusion]
  norm_num [show 1-(1 : ℝ)/2 = (2 : ℝ)⁻¹ by norm_num]

omit [FiniteDimensional ℝ E] in
lemma continuousInjection_halve : ContinuousInjection (halve (E := E)) :=
  ⟨by unfold halve; fun_prop, fun _ _ h => Subtype.ext
    (smul_right_injective E (r:= (2:ℝ)⁻¹) (by norm_num) (congr_arg Subtype.val h))⟩

omit [FiniteDimensional ℝ E] in
lemma continuousInjection_diskCollar : ContinuousInjection (diskCollar (E := E)) := by
  refine ⟨by unfold diskCollar; fun_prop, fun x y h => ?_⟩
  have q := norm_diskCollar x
  rw [h, norm_diskCollar] at q
  have e : x.2.val = y.2.val := by linarith
  refine Prod.ext ?_ (Subtype.ext e)
  replace h := congr_arg Subtype.val h
  simp only [diskCollar, e] at h
  exact Subtype.ext (smul_right_injective _ (by linarith [y.2.prop.2]) h)

lemma diskCollar_pushoutDiagram (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    PushoutDiagram (cylinderInclusion (UnitSphere E) 1) boundaryInclusion diskCollar halve := by
  refine ⟨⟨continuousInjection_diskCollar, continuousInjection_halve, ?_⟩,
      cylinderInclusion_continuousInjection _ _, continuousInjection_boundaryInclusion _, fun w =>
    Or.imp (diskCollar_range w).mpr (halve_range w).mpr (le_total _ _)⟩
  rintro ⟨x, t⟩ y
  constructor
  · intro h
    have e := norm_diskCollar (x, t)
    rw [h, norm_halve] at e
    dsimp at e
    have r : t = 1 := Icc.coe_eq_one.mp (by linarith [y.le, t.prop.2])
    subst t
    rw [diskCollar_bot] at h
    exact ⟨x, rfl, continuousInjection_halve.inj h⟩
  · rintro ⟨z, e, rfl⟩
    rw [← e]; exact diskCollar_bot z

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure CollaredDisk (t : Time) (k : Disk E → Disk E × Time) : Prop where
  continuousInjection : ContinuousInjection k
  range_iff : ∀ z, z ∈ range k ↔ z.1 ∈ range boundaryInclusion ∨ z.2 = unitInterval.symm t
  boundary_eq : ∀ x, k (boundaryInclusion x) = (boundaryInclusion x, t)
  height_iff : ∀ x, (k x).2 = t ↔ x ∈ range boundaryInclusion

lemma collaredDisk_top : ∃ k, CollaredDisk (E := E) 0 k := by
  have e :
      GluingDiagram (cylinderInclusion (UnitSphere E) 1) boundaryInclusion
        (Prod.map boundaryInclusion id) (cylinderInclusion (Disk E) 1) := by
    refine ⟨(continuousInjection_boundaryInclusion _).prod (.id _),
        cylinderInclusion_continuousInjection _ _, ?_⟩
    intro z y
    exact ⟨fun h => ⟨z.1, Prod.ext rfl (congr_arg Prod.snd h).symm,
      congr_arg Prod.fst h⟩,by rintro ⟨v,rfl,rfl⟩; rfl⟩
  obtain ⟨k, d, m, n⟩ := (diskCollar_pushoutDiagram E).into e
  refine ⟨k, d, ?_, ?_, ?_⟩
  · intro z
    rw [unitInterval.symm_zero]
    constructor
    · rintro ⟨u, rfl⟩
      rcases (diskCollar_pushoutDiagram E).cover u with ⟨w,rfl⟩|⟨w,rfl⟩
      · rw [m]; exact .inl ⟨w.1, rfl⟩
      · rw [n]; exact .inr rfl
    · rintro (⟨x,h⟩|h)
      · exact ⟨_, (m (x, z.2)).trans (Prod.ext h rfl)⟩
      · exact ⟨_, (n z.1).trans (Prod.ext rfl h.symm)⟩
  · intro x; rw [← diskCollar_top, m, diskCollar_top]; rfl
  intro x
  constructor
  · intro h
    rcases (diskCollar_pushoutDiagram E).cover x with ⟨⟨w,t⟩,rfl⟩|⟨w,rfl⟩
    · rw [m] at h
      simp at h
      exact ⟨w, by rw [h, diskCollar_top]⟩
    · rw [n] at h
      exact False.elim (one_ne_zero h)
  rintro ⟨w, rfl⟩
  rw [← diskCollar_top, m]; rfl

lemma collaredDisk_bottom : ∃ k, CollaredDisk (E := E) 1 k := by
  obtain ⟨d, h⟩ := collaredDisk_top (E := E)
  let t := (Homeomorph.refl (Disk E)).prodCongr unitInterval.symmHomeomorph
  refine ⟨t ∘ d, h.continuousInjection.join (.of_homeomorph _), fun z => ?_, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := t.surjective z
    rw [range_comp, t.injective.mem_set_image, h.range_iff]
    simp [t, Prod.map]
  · intro x; rw [comp_apply, h.boundary_eq]; simp [t]
  · intro x; rw [← h.height_iff]; simp [t, Prod.map]

abbrev DiskCylinder (E : Type) [NormedAddCommGroup E] := Disk E × Time

def IsEndpoint (t : Time) := t = 0 ∨ t = 1

lemma isEndpoint_flip {t} (d : IsEndpoint t) (s) :
    IsEndpoint s ↔ s = t ∨ s = unitInterval.symm t := by
  rcases d with rfl|rfl <;> simp [IsEndpoint]; tauto

lemma covered_cylinder_boundary {t k} (d : IsEndpoint t) (e : CollaredDisk (E := E) t k) :
    GluingDiagram boundaryInclusion boundaryInclusion (cylinderInclusion _ t) k ∧
      RadialBody (range (cylinderInclusion _ t) ∪ range k) ∧
    ∀ z, z ∈ range (cylinderInclusion _ t) ∪ range k ↔ z.1 ∈ range boundaryInclusion ∨
      IsEndpoint z.2 := by
  have r (z : DiskCylinder E) : z ∈ range (cylinderInclusion _ t) ↔ z.2 = t :=
    ⟨by rintro ⟨_, rfl⟩; rfl, fun h => ⟨z.1, Prod.ext rfl h.symm⟩⟩
  have f (z) :
      z ∈ range (cylinderInclusion _ t) ∪ range k ↔ z.1 ∈ range boundaryInclusion ∨
        IsEndpoint z.2 := by
    rw [mem_union, r, e.range_iff, isEndpoint_flip d]; tauto
  refine ⟨⟨cylinderInclusion_continuousInjection _ _, e.continuousInjection, ?_⟩, ?_, f⟩
  · intro z w
    constructor
    · intro h
      obtain ⟨x, rfl⟩ := (e.height_iff w).mp (congr_arg Prod.snd h.symm)
      rw [e.boundary_eq] at h
      exact ⟨x, congr_arg Prod.fst h.symm, rfl⟩
    · rintro ⟨x, rfl, rfl⟩; exact (e.boundary_eq x).symm
  convert ((RadialCoordinates.disk E).prod RadialCoordinates.time).radialBody using 1
  ext z; exact f z

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Handle D^n×D^m. -/
abbrev Handle (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] := Disk E × Disk F

abbrev AttachingFace (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
  UnitSphere E × Disk F

abbrev HandleCorner (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
  UnitSphere E × UnitSphere F

def edge (z : HandleCorner E F) : AttachingFace E F := (z.1, boundaryInclusion z.2)

abbrev corner (z : HandleCorner E F) := edge z.swap

def face (z : AttachingFace E F) : Handle E F := (boundaryInclusion z.1, z.2)

abbrev wall (z : AttachingFace F E) := (face z).swap

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
lemma continuousInjection_edge : ContinuousInjection (edge (E := E) (F := F)) :=
  (ContinuousInjection.id _).prod (continuousInjection_boundaryInclusion _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
lemma continuousInjection_face : ContinuousInjection (face (E := E) (F := F)) :=
  (continuousInjection_boundaryInclusion _).prod (ContinuousInjection.id _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
lemma continuousInjection_wall : ContinuousInjection (wall (E := E) (F := F)) :=
  continuousInjection_face.join (ContinuousInjection.of_homeomorph (Homeomorph.prodComm _ _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
lemma gluingDiagram_handle :
    GluingDiagram (edge (E := E) (F := F)) corner face wall := by
  refine ⟨continuousInjection_face, continuousInjection_wall, ?_⟩
  intro x y
  exact ⟨fun h => ⟨(x.1, y.1), Prod.ext rfl (congr_arg Prod.snd h).symm,
      Prod.ext rfl (congr_arg Prod.fst h)⟩,
    by rintro ⟨w,rfl,rfl⟩; rfl⟩

lemma radialBody_handle :
    RadialBody (range (face (E := E) (F := F)) ∪ range wall) := by
  convert ((RadialCoordinates.disk E).prod (RadialCoordinates.disk F)).radialBody using 1
  ext ⟨u, v⟩
  simp [mem_range, Prod.exists, face, wall]

def attachingCollar (z : AttachingFace E F × Time) : Handle E F :=
  (diskCollar (z.1.1, z.2), z.1.2)

def halfHandle (z : Handle E F) : Handle E F :=
  (halve z.1, z.2)

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma continuousInjection_slab : ContinuousInjection (attachingCollar (E := E) (F := F)) := by
  have c := (continuousInjection_diskCollar (E := E)).continuous
  refine ⟨by unfold attachingCollar; fun_prop, fun x y h => ?_⟩
  obtain ⟨h, k⟩ := Prod.mk.inj h
  obtain ⟨u, t⟩ := Prod.mk.inj (continuousInjection_diskCollar.inj h)
  exact Prod.ext (Prod.ext u k) t

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma continuousInjection_halfHandle : ContinuousInjection (halfHandle (E := E) (F := F)) :=
  continuousInjection_halve.prod (ContinuousInjection.id _)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma pushout_handle :
    PushoutDiagram (cylinderInclusion (AttachingFace E F) 1) face attachingCollar halfHandle := by
  refine ⟨⟨continuousInjection_slab, continuousInjection_halfHandle, ?_⟩,
      cylinderInclusion_continuousInjection _ _, continuousInjection_face, ?_⟩
  · rintro ⟨⟨x, y⟩, t⟩ ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      obtain ⟨z, k, rfl⟩ := ((diskCollar_pushoutDiagram E).intersection _ _).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      exact ⟨(z, y), rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, p, q⟩
      rw [← p, ← q]
      simp [attachingCollar, halfHandle, face]
  · rintro ⟨x, y⟩
    rcases (diskCollar_pushoutDiagram E).cover x with ⟨⟨z,t⟩,rfl⟩|⟨z,rfl⟩
    · exact .inl ⟨((z, y), t), rfl⟩
    · exact .inr ⟨(z, y), rfl⟩

lemma interpolatingCospan_handle :
    InterpolatingCospan (edge (E := E) (F := F)) corner
      (attachingCollar ∘ cylinderInclusion _ 0) (halfHandle ∘ wall)
      (attachingCollar ∘ Prod.map edge id) := by
  apply InterpolatingCospan.left gluingDiagram_handle continuousInjection_edge pushout_handle
  have d : attachingCollar ∘ cylinderInclusion (AttachingFace E F) 0 = face := by
    ext z <;> simp [attachingCollar, face]
  rw [d, union_assoc]
  suffices e :
      range (halfHandle ∘ wall) ∪ range (attachingCollar ∘ Prod.map edge id) =
        range (wall (E := E) (F := F)) by
    rw [e]; exact radialBody_handle
  ext b
  constructor
  · rintro (⟨⟨u,v⟩,rfl⟩|⟨⟨⟨u,v⟩,t⟩,rfl⟩)
    · exact ⟨(u, halve v), rfl⟩
    · exact ⟨(v, diskCollar (u, t)), rfl⟩
  rintro ⟨⟨u, v⟩, rfl⟩
  rcases (diskCollar_pushoutDiagram E).cover v with ⟨⟨w,t⟩,rfl⟩|⟨w,rfl⟩
  · exact .inr ⟨((w, u), t), rfl⟩
  · exact .inl ⟨(u, w), rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma pushoutDiagram_reverse :
    PushoutDiagram (cylinderInclusion (AttachingFace F E) 1) wall attachingCollar
      (halfHandle ∘ Prod.swap) :=
  (pushout_handle (E := F) (F := E)).transport (.refl _) (.prodComm _ _) (.refl _)
    (fun _ => rfl) (fun _ => rfl)

lemma interpolatingCospan_reverse :
    InterpolatingCospan (edge (E := E) (F := F)) corner
      (halfHandle ∘ Prod.swap ∘ face) (attachingCollar ∘ cylinderInclusion _ 0)
      (attachingCollar ∘ Prod.map corner unitInterval.symm) :=
  interpolatingCospan_handle.swap.reparametrize (.refl _) (.refl _) (.prodComm _ _) (a' := edge)
    (b' := corner)
    (fun _ => rfl) (fun _ => rfl)

end

end OAI.Geometry.DifferentialTopology.Surgery
