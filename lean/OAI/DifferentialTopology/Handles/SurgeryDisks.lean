module

public import OAI.DifferentialTopology.Handles.DiskCollars

namespace OAI

@[expose] public section

/-! Two-disk plugs for surgery. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {E F : Type}
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Handle D^n×D^m. -/
abbrev handleBlock (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
    unitDisk E × unitDisk F
/-- Attaching region S^{n-1}×D^m. -/
abbrev attachingRegion (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
    unitSphere E × unitDisk F
/-- commonBoundary S^{n-1}×S^{m-1}. -/
abbrev commonBoundary (E F : Type) [NormedAddCommGroup E] [NormedAddCommGroup F] :=
    unitSphere E × unitSphere F

def attachingEdge (z : commonBoundary E F) : attachingRegion E F := (z.1, sphereToDisk z.2)
abbrev beltEdge (z : commonBoundary E F) := attachingEdge z.swap

def attachingFace (z : attachingRegion E F) : handleBlock E F := (sphereToDisk z.1, z.2)
abbrev beltFace (z : attachingRegion F E) := (attachingFace z).swap

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ
    F] in
lemma continuousInjection_attachingEdge : ContinuousInjection
    (attachingEdge (E := E) (F := F)) :=
    (ContinuousInjection.identity _).prod (continuousInjection_sphereToDisk _)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ
    F] in
lemma continuousInjection_beltEdge : ContinuousInjection (beltEdge (E := E) (F := F)) :=
  (ContinuousInjection.of_homeomorph (Homeomorph.prodComm _ _)).join continuousInjection_attachingEdge
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ
    F] in
lemma continuousInjection_attachingFace : ContinuousInjection
    (attachingFace (E := E) (F := F)) :=
    (continuousInjection_sphereToDisk _).prod (ContinuousInjection.identity _)
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ
    F] in
lemma continuousInjection_beltFace : ContinuousInjection (beltFace (E := E) (F := F)) :=
  continuousInjection_attachingFace.join (ContinuousInjection.of_homeomorph (Homeomorph.prodComm _ _))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F] [FiniteDimensional ℝ
    F] in
lemma gluing_faces :
    GluedEmbeddings (attachingEdge (E := E) (F := F)) beltEdge attachingFace beltFace := by
  refine ⟨continuousInjection_attachingFace, continuousInjection_beltFace,?_⟩
  intro x y
  exact ⟨fun h => ⟨(x.1, y.1), Prod.ext rfl (congr_arg Prod.snd h).symm,
      Prod.ext rfl (congr_arg Prod.fst h)⟩,
    by rintro ⟨w, rfl, rfl⟩; rfl⟩

lemma compactRadialBody_block :
    CompactRadialBody (range (attachingFace (E := E) (F := F)) ∪ range beltFace) := by
  convert ((RadialBody.disk E).prod (RadialBody.disk F)).compactRadialBody using 1
  ext ⟨u, v⟩
  simp [mem_range, Prod.exists, attachingFace, beltFace]

/-- Put a collar on the first disk to enlarge the handle.
The enlarged handle is again the same disk product. -/
def faceCollar (z : attachingRegion E F × timeParameter) : handleBlock E F :=
  (radialCollar (z.1.1, z.2), z.1.2)

def halfBlock (z : handleBlock E F) : handleBlock E F :=
  (halveRadius z.1, z.2)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
lemma continuousInjection_slab : ContinuousInjection (faceCollar (E := E) (F := F)) := by
  have c := (continuousInjection_radialCollar (E := E)).continuous
  refine ⟨by unfold faceCollar; fun_prop, fun x y h => ?_⟩
  obtain ⟨h, k⟩ := Prod.mk.inj h
  obtain ⟨u, t⟩ := Prod.mk.inj (continuousInjection_radialCollar.injective h)
  exact Prod.ext (Prod.ext u k) t
omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] in
lemma continuousInjection_halfBlock : ContinuousInjection (halfBlock (E := E) (F := F)) :=
    continuousInjection_halveRadius.prod (ContinuousInjection.identity _)

omit [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] in
lemma compactPushout_plug :
    CompactPushout (cylinderSlice (attachingRegion E F) 1) attachingFace faceCollar halfBlock := by
  refine ⟨⟨continuousInjection_slab, continuousInjection_halfBlock,?_⟩, cylinderSlice_continuousInjection _ _, continuousInjection_attachingFace,?_⟩
  · rintro ⟨⟨x, y⟩, t⟩ ⟨a, b⟩
    constructor
    · intro h
      obtain ⟨h, rfl⟩ := Prod.mk.inj h
      obtain ⟨z, k, rfl⟩ := ((radialCollar_compactPushout E).intersection _ _).mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj k
      exact ⟨(z, y), rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, p, q⟩
      rw [← p,← q]
      simp [faceCollar, halfBlock, attachingFace]
  · rintro ⟨x, y⟩
    rcases (radialCollar_compactPushout E).cover x with ⟨⟨z, t⟩, rfl⟩|⟨z, rfl⟩
    · exact .inl ⟨((z, y), t), rfl⟩
    · exact .inr ⟨(z, y), rfl⟩

lemma boundaryGluing_blocks :
    BoundaryGluing (attachingEdge (E := E) (F := F)) beltEdge
      (faceCollar ∘ cylinderSlice _ 0) (halfBlock ∘ beltFace)
      (faceCollar ∘ Prod.map attachingEdge id) := by
  apply BoundaryGluing.left gluing_faces continuousInjection_attachingEdge compactPushout_plug
  have d : faceCollar ∘ cylinderSlice (attachingRegion E F) 0 = attachingFace := by
    ext z <;> simp [faceCollar, attachingFace]
  rw [d, union_assoc]
  suffices e :
      range (halfBlock ∘ beltFace) ∪ range (faceCollar ∘ Prod.map attachingEdge id) =
        range (beltFace (E := E) (F := F)) by
    rw [e]; exact compactRadialBody_block
  ext b
  constructor
  · rintro (⟨⟨u, v⟩, rfl⟩|⟨⟨⟨u, v⟩, t⟩, rfl⟩)
    · exact ⟨(u, halveRadius v), rfl⟩
    · exact ⟨(v, radialCollar (u, t)), rfl⟩
  rintro ⟨⟨u, v⟩, rfl⟩
  rcases (radialCollar_compactPushout E).cover v with ⟨⟨w, t⟩, rfl⟩|⟨w, rfl⟩
  · exact .inr ⟨((w, u), t), rfl⟩
  · exact .inl ⟨(u, w), rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compactPushout_reverse :
    CompactPushout (cylinderSlice (attachingRegion F E) 1) beltFace faceCollar (halfBlock ∘ Prod.swap) :=
  (compactPushout_plug (E := F) (F := E)).iso (.refl _) (.prodComm _ _) (.refl _)
    (fun _ => rfl) (fun _ => rfl)

lemma boundaryGluing_reverse :
    BoundaryGluing (attachingEdge (E := E) (F := F)) beltEdge
      (halfBlock ∘ Prod.swap ∘ attachingFace) (faceCollar ∘ cylinderSlice _ 0)
      (faceCollar ∘ Prod.map beltEdge unitInterval.symm) :=
  boundaryGluing_blocks.swap.iso (.refl _) (.refl _) (.prodComm _ _) (a' := attachingEdge) (b' := beltEdge)
    (fun _ => rfl) (fun _ => rfl)
end DifferentialTopology.Handles

end

end

end OAI
