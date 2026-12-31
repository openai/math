module

public import OAI.NumberTheory.Langlands.AG.Studio
public import OAI.NumberTheory.Langlands.AG.SceneAffine
public import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
public import OAI.NumberTheory.Langlands.AG.SmoothDefs

import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.AG.FiniteType
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.QuasiCompact
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-! # Pure dimensions of towers -/

public section
noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}
variable {d e : ℕ}

structure StageHeight (X : Space k) (d : ℕ) : Prop where
  studio : Studio X
  pure : PureDim X d
  alive : Nonempty X.Pt

namespace StageHeight

lemma scene (h : StageHeight X d) : Scene X := h.studio.scene

lemma dimension (h : StageHeight X d) : dim X = d := by
  have := h.scene
  apply le_antisymm
  · rw [dim_le_iff]
    intro x
    obtain ⟨y,m,l⟩ := pt_exists_isMin_scheme x
    exact WithBot.coe_le_coe.mpr ((dimCl_le l).trans_eq (h.pure y m))
  · obtain ⟨y,m,_⟩ := pt_exists_isMin_scheme h.alive.some
    simpa [h.pure y m] using dimCl_le_dim y

lemma point (k : Type) [Field k] : StageHeight (pt k) 0 := by
  refine ⟨.point _,?_,⟨ratPt ()⟩⟩
  rw [← fibersPureDim_toPt_iff (Studio.point k).expansion]
  exact (OpenImm.of_isIso (𝟙 _)).etale.fibersPureDim

lemma over {f : Y ⟶ X} (h : StageHeight X d) (hf : Smooth f) (hq : QuasiCompact f)
    (he : FibersPureDim f e) (ne : Nonempty Y.Pt) :
    StageHeight Y (d+e) := by
  have ht := hf.locallyFinitePresentation.locallyFiniteType
  have s := h.studio.finiteType ⟨ht,hq⟩
  refine ⟨s,?_,ne⟩
  rw [add_comm, ← fibersPureDim_toPt_iff s.expansion]
  exact he.comp ((fibersPureDim_toPt_iff h.studio.expansion _).mpr h.pure)
    ht.locallyFiniteExpansion h.studio.expansion hf.flat

lemma of_open (h : StageHeight X d) {f : Y ⟶ X} (hf : OpenImm f) (ne : Nonempty Y.Pt) :
    StageHeight Y d := by
  have s := h.studio.of_open hf
  exact ⟨s,(fibersPureDim_toPt_iff s.expansion _).mp
    (((fibersPureDim_toPt_iff h.studio.expansion _).mpr h.pure).etale h.studio.expansion hf.etale),ne⟩

lemma iso (h : StageHeight X d) (e : X ≅ Y) :
    StageHeight Y d :=
  h.of_open (OpenImm.of_isIso e.inv) ⟨ptMap e.hom h.alive.some⟩

lemma cover [Zariski X] {ι : Type*} [Finite ι] {U : ι → Space k} {f : ∀ i, U i ⟶ X}
    (o : ∀ i, OpenImm (f i)) (c : ∀ x : X.Pt, ∃ i, x ∈ Set.range (ptMap (f i)))
    (h : ∀ i, StageHeight (U i) d) (ne : Nonempty ι) :
    StageHeight X d := by
  have s := Studio.cover o c (fun i => (h i).studio)
  refine ⟨s,(fibersPureDim_toPt_iff s.expansion _).mp (.of_etale_cover s.expansion fun x => ?_),
    ⟨ptMap (f _) (h ne.some).alive.some⟩⟩
  obtain ⟨i,hi⟩ := c x
  exact ⟨_,_,(o i).etale,(fibersPureDim_toPt_iff (h i).studio.expansion _).mpr (h i).pure,hi⟩

lemma affine (h : StageHeight X d) (ι : Type) [Finite ι] :
    StageHeight (AffSpace X ι) (d + Nat.card ι) :=
  h.over (AffSpace.smooth_π ..) (AffSpace.affine_π X ι).quasiCompact
    (AffSpace.fibersPureDim_π ..) (by
      let zero : X ⟶ AffSpace X ι :=
        ⟨fun x => (x,fun _ => 0), fun φ _ => Prod.ext rfl (funext fun _ => (map_zero φ.hom).symm)⟩
      exact ⟨ptMap zero h.alive.some⟩)

variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma perfection (h : StageHeight X d) : StageHeight (X.perfection p) d := by
  let e := (PerfectEquiv.proj p X).isHomeomorph.homeomorph.symm
  exact ⟨h.studio.perfection p,h.pure.of_homeo e,⟨e h.alive.some⟩⟩

lemma pad_height (ι : Type) [Finite ι] :
    StageHeight (pad p k ι) (Nat.card ι) := by
  have h := ((point k).iso (ptIso k)).affine ι
  rw [zero_add] at h
  exact (h.iso (asIso (AffSpace.ofSpec _ _)).symm).perfection p

lemma padDimAPI : PadDimAPI p k :=
  ⟨fun _ _ => (pad_height p _).scene,fun _ _ => (pad_height p _).dimension⟩

end StageHeight
end OAI.NumberTheory.Langlands.AG
