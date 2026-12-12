import OAI.Geometry.ExoticSphere.Decomposition.SeamOrientations
import OAI.Geometry.Manifold.Collars.OrientedCuts

/-!
Removing a vertex restricts the cut of the separator. Extended cylinder charts identify the
remaining vertices, slots and boundary tori.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Sum (inl inr)

def split :
    Manifold.Collars.OrientedCut heightSplitting.Y.neg
      heightSplitting.seamPiece.toCollaredPiece.cell
      heightSplitting.slotPiece.toCollaredPiece.cell where
  toCollarGluing := HeightCuts.separatorCut.gluing
  smoothCut := HeightCuts.separatorCut.smooth
  left := ⟨_, HeightCuts.vertexEmbedding_positive _, HeightCuts.separatorCut.gluing.pushout.closed_left.injective.comp
    heightSplitting.seamPiece.body.inner.open_emb.injective⟩
  right := ⟨_, HeightCuts.slotEmbedding_positive _, HeightCuts.separatorCut.gluing.pushout.closed_right.injective.comp
    heightSplitting.slotPiece.body.inner.open_emb.injective⟩
  viaLeft := rfl
  viaRight := rfl

abbrev vertexInclusion (i) := vertexPieces.item i

def vertexInteriorEmbedding (i) :
    Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside
      heightSplitting.seamPiece.toCollaredPiece.inside :=
  ⟨_, vertex_inside i, (vertexPieces.inside_embedding i).injective⟩

def vertexInSeparator (i) : (vertex i).X → heightSplitting.Y.X :=
  heightSplitting.seamInclusion ∘ (vertexInclusion i).point

def vertexInteriorInSeparator (i) :
    Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside heightSplitting.Y.neg :=
  (vertexInteriorEmbedding i).comp split.left

lemma vertexInteriorInSeparator_f i x :
    (vertexInteriorInSeparator i).f x = vertexInSeparator i ((vertex i).body.inner.f x) :=
  congrArg heightSplitting.seamInclusion ((vertexInclusion i).formula x)

lemma vertexInSeparator_emb i : IsClosedEmbedding (vertexInSeparator i) :=
  split.pushout.closed_left.comp (vertexPieces.embedding i)

lemma vertexInSeparator_mem i k x :
    vertexInSeparator i x ∈ range (vertexInSeparator k) ↔ i = k := by
  constructor
  · rintro ⟨y, e⟩
    exact congrArg Sigma.fst (vertexPieces.union.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨k, y⟩)
      (split.pushout.closed_left.injective e.symm))
  rintro rfl; exact mem_range_self _

lemma vertexInSeparator_collar i x t :
    vertexInSeparator i ((vertex i).body.collar.map (x, t)) =
      split.tube ((vertexInclusion i).edge x, Band.neg t) := by
  rw [split.tube_neg]
  exact congrArg heightSplitting.seamInclusion ((vertexInclusion i).collar x t)

lemma run_vertexInSeparator i k x t :
    split.tube ((vertexInclusion i).edge x, t) ∈ range (vertexInSeparator k) ↔ i = k ∧ t.val ≤
      0 := by
  by_cases h : t.val ≤ 0
  · let u : Half := ⟨_, neg_nonneg.mpr h, neg_lt.mp t.prop.1⟩
    rw [and_iff_left h, show t = Band.neg u from Subtype.ext (neg_neg _).symm,
      ← vertexInSeparator_collar, vertexInSeparator_mem]
  refine iff_of_false ?_ (fun q => h q.2)
  rintro ⟨y, e⟩
  exact h ((split.run_i _ _).mp ⟨_, e⟩)

def slots : Manifold.Collars.BodyDecomposition Incidence.Slot heightSplitting.slotPiece.body where
  part _ := Manifold.Collars.bodyWithBoundary (Cylinder.manifold smoothTorus)
  item := slot
  union := decomposition.slot.bodyDecomposition.union

attribute [local instance] angles_secondCountable

abbrev slotVertexInterior : Manifold.Collars.OrientedManifold 3 where
  toOpenManifold := smoothTorus.prod openBand
  orientation := Manifold.Orientation.withBand Manifold.Orientation.torusOrientation
  hausdorff := inferInstanceAs (T2Space (Angles × Band))
  secondCountable := inferInstanceAs (SecondCountableTopology (Angles × Band))

def slotInteriorEmbedding (s : Incidence.Slot) :
    Manifold.Collars.OrientedEmbedding slotVertexInterior
      heightSplitting.slotPiece.toCollaredPiece.inside :=
  ⟨_, positive_slot s, (Seams.slots.inside_embedding s).injective⟩

def slotInteriorInSeparator (s : Incidence.Slot) :
    Manifold.Collars.OrientedEmbedding slotVertexInterior heightSplitting.Y.neg :=
  (slotInteriorEmbedding s).comp split.right

lemma slotInterior_disjoint_vertex (i) x : split.right.f x ∉ range (vertexInSeparator i) := by
  have h : split.right.f x ∈ (range split.i)ᶜ := split.right_range ▸ mem_range_self x
  rintro ⟨y, e⟩
  exact h ⟨_, e⟩

/-! ## Compact omitted region -/

def excision (i) : Manifold.Collars.Bicollar (vertex i).bd heightSplitting.Y :=
  .ofCompact
    (split.reverse.tube ∘ Prod.map (vertexInclusion i).edge id)
    (((vertexInclusion i).localDiffeo.prod bandAtlas.id_local).comp
        split.reverse.smoothCut.tube_local)
    (split.reverse.isOpenEmbedding_tube.injective.comp
        ((vertexPieces.edge_embedding i).injective.prodMap injective_id))

def removed (i) : (excision i).PositiveBody where
  cell := (vertex i).toCollaredPiece.cell.neg
  j := vertexInSeparator i
  embedding := vertexInSeparator_emb i
  pos := by
    erw [← show (vertexInteriorInSeparator i).f = vertexInSeparator i ∘
        _ from funext (vertexInteriorInSeparator_f i)]
    exact (vertexInteriorInSeparator i).preservesOrientation.negL
  collar x t := by
    erw [vertexInSeparator_collar]
    exact (split.tube_swap ((vertexInclusion i).edge x) (Band.pos t)).symm
  avoid x t ht := by
    change split.swap.tube ((vertexInclusion i).edge x, t) ∉ _
    rw [split.tube_swap, run_vertexInSeparator]
    exact fun h => not_le.mpr (neg_pos.mpr ht) h.2

def vertexComplement (i : Seam) : Manifold.Collars.CollaredPiece 2 := (removed i).left.collaredPiece

lemma vertexComplement_compact (i) : CompactSpace (vertexComplement i).X :=
  letI : CompactSpace heightSplitting.Y.X := heightSplitting.closed
  (removed i).left.embedding.compactSpace

def westComplement : WestComplement decomposition where
  west := (vertexComplement 3).cell
  compact := vertexComplement_compact 3
  split := (removed 3).split
  removed_eq := rfl

lemma westComplement_range : range westComplement.inclusion.f = (range (vertexInSeparator 3))ᶜ :=
  westComplement.split.left_range

inductive Restriction
| full
| omitVertex (i : Seam)

namespace Restriction
variable (v : Restriction)

def retains (i : Seam) : Prop :=
  match v with
  | full => True
  | omitVertex k => i ≠ k

instance (i) : Decidable (v.retains i) := by cases v <;> unfold retains <;> infer_instance

def ambient : Restriction → Manifold.Collars.OrientedManifold 3
  | full => heightSplitting.Y
  | omitVertex i => (vertexComplement i).inside

def inclusion : (v : Restriction) → Manifold.Collars.OrientedEmbedding v.ambient heightSplitting.Y
  | full => .refl _
  | omitVertex i => (removed i).split.left

lemma inclusion_vertexInSeparator (i x) :
    vertexInSeparator i x ∈ range v.inclusion.f ↔ v.retains i := by
  cases v with
  | full => exact iff_of_true ⟨vertexInSeparator i x,rfl⟩ trivial
  | omitVertex k =>
    erw [(removed k).split.left_range]
    exact not_congr (vertexInSeparator_mem ..)

lemma inclusion_right (x) : split.right.f x ∈ range v.inclusion.f := by
  cases v with
  | full => exact ⟨split.right.f x,rfl⟩
  | omitVertex k =>
    erw [(removed k).split.left_range]
    exact slotInterior_disjoint_vertex k x

abbrev jointBoundary := heightSplitting.seamPiece.bd

def retained (k : Seam) : TopologicalSpace.Opens jointBoundary.X :=
  ⟨_, (vertexPieces.edge_embedding k).isClosed_range.isOpen_compl⟩

lemma retained_compact (k) : CompactSpace (retained k) := by
  apply isCompact_iff_compactSpace.mp
  exact ((vertexInclusion k).localDiffeo.isOpenMap.isOpen_range.isClosed_compl).isCompact

def surface : Restriction → OpenManifold 2
  | full => jointBoundary
  | omitVertex k => jointBoundary.restrict (retained k)

def includeBoundary : (v : Restriction) → v.surface.X → jointBoundary.X
  | full => id
  | omitVertex _ => Subtype.val

lemma includeBoundary_mem i x :
    (vertexInclusion i).edge x ∈ range v.includeBoundary ↔ v.retains i := by
  cases v with
  | full => exact iff_of_true ⟨(vertexInclusion i).edge x,rfl⟩ trivial
  | omitVertex k =>
    erw [Subtype.range_coe]
    exact not_congr (show (vertexInclusion i).edge x ∈ range (vertexInclusion k).edge ↔ i = k from
      ⟨fun ⟨y, e⟩ => congrArg Sigma.fst (vertexPieces.edge_union.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨k, y⟩) e.symm),
       fun e => e ▸ mem_range_self _⟩)

lemma inclusion_run x t :
    split.tube (x, t) ∈ range v.inclusion.f ↔ x ∈ range v.includeBoundary ∨ 0 < t.val := by
  obtain ⟨⟨i, y⟩, rfl⟩ := vertexPieces.edge_union.2 x
  erw [v.includeBoundary_mem]
  cases v with
  | full => exact iff_of_true ⟨split.tube (_, _),rfl⟩ (.inl trivial)
  | omitVertex k =>
    erw [(removed k).split.left_range]
    erw [mem_compl_iff, run_vertexInSeparator]
    exact not_and_or.trans (or_congr Iff.rfl not_le)

def restrictedCut :
    (v : Restriction) → split.Restriction v.inclusion.neg (A := v.surface) v.includeBoundary
  | full => split.restrictionId
  | omitVertex k =>
    letI : CompactSpace (omitVertex k).surface.X := retained_compact k
    split.restrict _ _ (SmoothStructure.localDiffeoAt_inclusion _) Subtype.val_injective
      (fun x _ => ((omitVertex k).inclusion_run _ _).mpr (.inl ⟨x, rfl⟩))
      (fun y h => (((omitVertex k).inclusion_run y 0).mp h).resolve_right (lt_irrefl (0 : ℝ)))

def vertexRegion : Manifold.Collars.CollaredPiece 2 := ⟨_, v.restrictedCut.L⟩

def slotRegion : Manifold.Collars.CollaredPiece 2 := ⟨_, v.restrictedCut.R⟩

lemma rightInclusion_onto : Surjective v.restrictedCut.viaR.f :=
  fun x => (v.restrictedCut.viaR_iff x).mpr (v.inclusion_right x)

lemma leftInclusion_mem i x :
    (vertexInteriorEmbedding i).f x ∈ range v.restrictedCut.viaL.f ↔ v.retains i := by
  rw [v.restrictedCut.viaL_iff]
  change (vertexInteriorInSeparator i).f x ∈ range v.inclusion.f ↔ _
  rw [vertexInteriorInSeparator_f, v.inclusion_vertexInSeparator]

def boundaryEmbedding {i} (h : v.retains i) :
    Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.orientedBoundary
      v.vertexRegion.orientedBoundary :=
  v.restrictedCut.ledge.factorIn
    ⟨_, vertex_boundary_positive i, (vertexPieces.edge_embedding i).injective⟩ (by
      rintro x ⟨x, rfl⟩; exact (v.includeBoundary_mem i x).mpr h)

def vertexEmbedding {i} (h : v.retains i) :
    Manifold.Collars.OrientedEmbedding (vertex i).toCollaredPiece.inside v.vertexRegion.inside :=
  v.restrictedCut.viaL.factorIn (vertexInteriorEmbedding i) (by
    rintro x ⟨x, rfl⟩; exact (v.leftInclusion_mem i x).mpr h)

def slotEmbedding (s : Incidence.Slot) :
    Manifold.Collars.OrientedEmbedding slotVertexInterior v.slotRegion.inside :=
  v.restrictedCut.viaR.factorIn (slotInteriorEmbedding s) (fun _ _ => v.rightInclusion_onto _)

lemma includeBoundary_boundaryEmbedding {i} (h : v.retains i) x :
    v.includeBoundary ((v.boundaryEmbedding h).f x) = (vertexInclusion i).edge x := by
  apply v.restrictedCut.ledge.factorIn_f

lemma leftInclusion_vertexEmbedding {i} (h : v.retains i) x :
    v.restrictedCut.viaL.f ((v.vertexEmbedding h).f x) = (vertexInteriorEmbedding i).f x :=
  v.restrictedCut.viaL.factorIn_f ..

lemma rightInclusion_slotEmbedding s x :
    v.restrictedCut.viaR.f ((v.slotEmbedding s).f x) = (slotInteriorEmbedding s).f x :=
  v.restrictedCut.viaR.factorIn_f ..

private lemma restrictSigma {I A B : Type} {C : I → Type} {p : I → Prop}
    (g : A → B) (ig : Injective g)
    (f : ∀ i, C i → B) (bij : Bijective (fun x : Sigma C => f x.1 x.2))
    {e : ∀ {i}, p i → C i → A}
    (via : ∀ {i} (h : p i) x, g (e h x) = f i x)
    (mem : ∀ i x, f i x ∈ range g ↔ p i) :
    Bijective (fun x : Σ i : Subtype p, C i => e x.1.prop x.2) := by
  constructor
  · rintro ⟨⟨i, hi⟩, x⟩ ⟨⟨j, hj⟩, y⟩ h
    have k := bij.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩)
      ((via hi x).symm.trans ((congrArg g h).trans (via hj y)))
    cases k; rfl
  intro x
  obtain ⟨⟨i, y⟩, h⟩ := bij.2 (g x)
  have hi := (mem i y).mp ⟨x, h.symm⟩
  exact ⟨⟨⟨i, hi⟩, y⟩, ig ((via hi y).trans h)⟩

abbrev RetainedVertex := {i : Seam // v.retains i}

lemma boundaryEmbedding_union :
    Bijective (fun x : Σ i : v.RetainedVertex, (vertex i).bd.X => (v.boundaryEmbedding x.1.prop).f
        x.2) :=
  restrictSigma v.includeBoundary v.restrictedCut.ledge.inj (fun i => (vertexInclusion i).edge)
    vertexPieces.edge_union
    v.includeBoundary_boundaryEmbedding v.includeBoundary_mem

lemma vertexEmbedding_union :
    Bijective (fun x : Σ i : v.RetainedVertex,
        (vertex i).toCollaredPiece.inside.X => (v.vertexEmbedding x.1.prop).f x.2) :=
  restrictSigma _ v.restrictedCut.viaL.inj (fun i => (vertexInteriorEmbedding i).f)
    vertexPieces.inside_union
    v.leftInclusion_vertexEmbedding v.leftInclusion_mem

lemma slotEmbedding_union :
    Bijective (fun x : Σ _ : Incidence.Slot, slotVertexInterior.X => (v.slotEmbedding x.1).f
        x.2) := by
  have c :
      Bijective (fun x : Σ _ : Incidence.Slot, slotVertexInterior.X => v.restrictedCut.viaR.f
          ((v.slotEmbedding x.1).f x.2)) := by
    simp only [rightInclusion_slotEmbedding]
    exact Seams.slots.inside_union
  exact ⟨fun _ _ e => c.1 (congrArg _ e),
    fun x => by obtain ⟨y,e⟩ := c.2 (v.restrictedCut.viaR.f x); exact ⟨y,v.restrictedCut.viaR.inj e⟩⟩

def boundaryChart (p : Decomposition.Port) (h : v.retains p.1) : Angles → v.surface.X :=
  (v.boundaryEmbedding h).f ∘ (boundaryCharts p.1).chart p.2

lemma includeBoundary_boundaryChart (p : Decomposition.Port) (h : v.retains p.1) x :
    v.includeBoundary (v.boundaryChart p h x) = jointCharts.chart p x :=
  (v.includeBoundary_boundaryEmbedding h _).trans (boundaryChart_compatibility ..)

lemma vertexEmbedding_inclusion {i} (h : v.retains i) x :
    v.inclusion.f (v.restrictedCut.split.left.f ((v.vertexEmbedding h).f x)) =
      (vertexInteriorInSeparator i).f x :=
  (v.restrictedCut.viaL_f _).symm.trans (congrArg split.left.f
      (v.leftInclusion_vertexEmbedding h x))

lemma slotEmbedding_inclusion s x :
    v.inclusion.f (v.restrictedCut.split.right.f ((v.slotEmbedding s).f x)) =
      (slotInteriorInSeparator s).f x :=
  (v.restrictedCut.viaR_f _).symm.trans (congrArg split.right.f
      (v.rightInclusion_slotEmbedding s x))

lemma slotEmbedding_full s : full.slotEmbedding s = slotInteriorEmbedding s := by
  apply Manifold.Collars.OrientedEmbedding.ext_fun; funext x
  exact split.right.inj (full.slotEmbedding_inclusion s x)

end Restriction
end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Decomposition.Seams
open Decomposition
open Manifold.Gluing Manifold.Cutting
open Set Function Filter _root_.Topology

open Incidence _root_.OAI.Geometry.ExoticSphere.Lattice Manifold.TorusGluing
open Lattice.AttachingRegions
open Manifold.Surface Manifold.TangentOrientation

open Sum (inl inr)

def slotInSeparator (s : Incidence.Slot) (x : Angles) (t : ClosedBand) : heightSplitting.Y.X :=
  heightSplitting.slotInclusion ((slot s).point (x, t))

def lowerEnd (s : Incidence.Slot) (x : Angles) := jointCharts.chart (low s) x

def upperEnd (s : Incidence.Slot) (x : Angles) := jointCharts.chart (high s) ((flipSlot s).act x)

/-- Tube (-2,2), low coords, extending the slot through both cuffs. -/
def extendedSlot (s : Incidence.Slot) (x : Angles) (w : ℝ) :=
  if l : 1 + w ∈ Band then split.tube (lowerEnd s x, ⟨_, l⟩)
  else if r : 1 - w ∈ Band then split.tube (upperEnd s x, ⟨_, r⟩)
  else slotInSeparator s x ⟨0, by constructor <;> norm_num⟩

lemma extendedSlot_L s x (t : Band) :
    extendedSlot s x (-1 + t.val) = split.tube (lowerEnd s x, t) := by
  have e : 1 + (-1 + t.val) = t.val := by ring
  rw [extendedSlot, dite_eq_left (by rw [e]; exact t.prop)]
  exact congrArg split.tube (Prod.ext rfl (Subtype.ext e))

lemma extendedSlot_R s x (t : Band) :
    extendedSlot s x (1 - t.val) = split.tube (upperEnd s x, t) := by
  have e : 1 - (1 - t.val) = t.val := by ring
  rw [extendedSlot, dite_eq_right (fun h => by linarith [h.2, t.prop.2]),
    dite_eq_left (by rw [e]; exact t.prop)]
  exact congrArg split.tube (Prod.ext rfl (Subtype.ext e))

lemma extendedSlot_slot s x (t : ClosedBand) : extendedSlot s x t.val = slotInSeparator s x t := by
  rcases lt_trichotomy t.val 0 with h|h|h
  · let d : Half := ⟨1+t.val, by constructor <;> linarith [t.prop.1]⟩
    refine (congrArg (extendedSlot s x) (show t.val = -1 + (Band.pos d).val from
      (show t.val = -1 + (1+t.val) by ring))).trans ?_
    rw [extendedSlot_L, split.tube_pos, lowerEnd, ← slot_foot]
    refine congrArg heightSplitting.slotInclusion (((slot s).collar (inl x) d).symm.trans
      (congrArg _ (Prod.ext rfl (Subtype.ext ?_))))
    change 1+t.val - 1 = t.val; ring
  · rw [extendedSlot, dite_eq_right (by rw [h]; simp [Band]), dite_eq_right (by rw [h]; simp [Band])]
    exact congrArg _ (Subtype.ext h.symm)
  · let d : Half := ⟨1-t.val, by constructor <;> linarith [t.prop.2]⟩
    refine (congrArg (extendedSlot s x) (show t.val = 1 - (Band.pos d).val from
      (show t.val = 1 - (1-t.val) by ring))).trans ?_
    rw [extendedSlot_R, split.tube_pos, upperEnd, ← slot_head]
    refine congrArg heightSplitting.slotInclusion (((slot s).collar (inr x) d).symm.trans
      (congrArg _ (Prod.ext rfl (Subtype.ext ?_))))
    change -(1-t.val - 1) = t.val; ring

lemma extendedSlot_band s x (t : Band) :
    extendedSlot s x t.val = (slotInteriorInSeparator s).f (x, t) :=
  (extendedSlot_slot s x (ClosedBand.into t)).trans (congrArg heightSplitting.slotInclusion
      ((slot s).formula (x, t)).symm)

lemma extendedSlot_lo s x (d : Half) :
    extendedSlot s x (-1-d.val) = vertexInSeparator (lo s)
      ((vertex (lo s)).body.collar.map ((boundaryCharts _).chart (low s).2 x, d)) :=
  (extendedSlot_L s x (Band.neg d)).trans (by rw [vertexInSeparator_collar, vertexInclusion, boundaryChart_compatibility]; rfl)

lemma extendedSlot_hi s x (d : Half) :
    extendedSlot s x (1+d.val) = vertexInSeparator (hi s)
      ((vertex (hi s)).body.collar.map
        ((boundaryCharts _).chart (high s).2 ((flipSlot s).act x),d)) := by
  rw [show 1+d.val = 1-(Band.neg d).val from (show 1+d.val = 1 - -d.val by ring),
    extendedSlot_R, vertexInSeparator_collar, vertexInclusion, boundaryChart_compatibility]; rfl

lemma extendedSlot_cases {w : ℝ} (h : w ∈ Ioo (-2) 2) :
    (∃ t : Band, w = t.val) ∨ (∃ d : Half, w = -1 - d.val) ∨ (∃ d : Half, w = 1+d.val) := by
  rcases le_or_gt w (-1) with l|l
  · exact .inr (.inl ⟨⟨-1-w, by constructor <;> linarith [h.1]⟩, by dsimp; ring⟩)
  rcases le_or_gt 1 w with r|r
  · exact .inr (.inr ⟨⟨w-1, by constructor <;> linarith [h.2]⟩, by dsimp; ring⟩)
  exact .inl ⟨⟨w, l, r⟩, rfl⟩

lemma extendedSlot_vertexInSeparator {w : ℝ} (h : w ∈ Ioo (-2) 2) s x i :
    extendedSlot s x w ∈ range (vertexInSeparator i) ↔
      (lo s = i ∧ w ≤ -1) ∨ (hi s = i ∧ 1 ≤ w) := by
  rcases extendedSlot_cases h with ⟨t,rfl⟩|⟨d,rfl⟩|⟨d,rfl⟩
  · rw [extendedSlot_band]
    exact iff_of_false (slotInterior_disjoint_vertex _ _)
      (by simp [not_le.mpr t.prop.1, not_le.mpr t.prop.2])
  · rw [extendedSlot_lo, vertexInSeparator_mem]
    have : -1-d.val ≤ -1 := by linarith [d.prop.1]
    simp [this, show ¬ (1 ≤ -1-d.val) by linarith]
  · rw [extendedSlot_hi, vertexInSeparator_mem]
    have : 1 ≤ 1+d.val := by linarith [d.prop.1]
    simp [this, show ¬ (1+d.val ≤ -1) by linarith]

lemma seam_gap p :
    heightSplitting.seamInclusion p = BoundaryGluing.projection West.attachment
      (gluing.pushIn body p) := rfl

lemma ungappedVertex_shift i x d :
    ungappedVertex i ((vertex i).body.collar.map (x, CollarShift.shift d)) =
      vertexInSeparator i ((vertex i).body.collar.map (x, d)) := by
  unfold ungappedVertex vertexInSeparator
  erw [comp_apply, comp_apply, (vertexInclusion i).collar, (vertexInclusion i).collar, seam_gap]
  obtain ⟨p, e⟩ := (PairedCylinder.boundaryDiffeo gluing).surjective ((vertexInclusion i).edge x)
  erw [← e, gluing.pushIn_paired]
  rfl

lemma ungappedVertex_out i p (h : p ∉ range (vertex i).body.collar.map) :
    ungappedVertex i p = vertexInSeparator i p := by
  have a : (vertexInclusion i).point p ∉ range (gluing.pairedCollar body).map := by
    rintro ⟨⟨x, d⟩, e⟩
    obtain ⟨⟨k, y⟩, hy⟩ := vertexPieces.edge_union.2 (gluing.paired x)
    change (vertexInclusion k).edge y = _ at hy
    have :
        (vertexInclusion k).point ((vertex k).body.collar.map (y, d)) =
          (vertexInclusion i).point p := by
      erw [(vertexInclusion k).collar, hy]
      exact e
    have eq := vertexPieces.union.1 (a₁ := ⟨k, (vertex k).body.collar.map (y, d)⟩)
      (a₂ := ⟨i, p⟩) this
    cases eq
    exact h (mem_range_self _)
  rw [vertexInSeparator, comp_apply, seam_gap]
  exact congrArg (BoundaryGluing.projection West.attachment)
    ((gluing.pairedCollar body).reparam_off a CollarShift.shift).symm

private lemma ungapped_source x (d : Half) (t : ClosedBand) (h : t.val = -8*d.val) :
    heightSplitting.slotInclusion (x, t) =
      BoundaryGluing.projection West.attachment (body.collar.map (gluing.left x, d)) := by
  have e : CollarShift.rescale t = Band.neg d := Subtype.ext (by
    change (1/8 : ℝ)*t.val = -d.val
    rw [h]; ring)
  change (gluing.collars body).tube (f := BoundaryGluing.projection West.attachment)
    (x, CollarShift.rescale t) = _
  rw [e]
  exact (gluing.collars body).neg (x, d)

private lemma ungapped_target x (d : Half) (t : ClosedBand) (h : t.val = 8*d.val) :
    heightSplitting.slotInclusion (x, t) =
      BoundaryGluing.projection West.attachment (body.collar.map (gluing.right x, d)) := by
  have e : CollarShift.rescale t = Band.pos d := Subtype.ext (by
    change (1/8 : ℝ)*t.val = d.val
    rw [h]; ring)
  change (gluing.collars body).tube (f := BoundaryGluing.projection West.attachment)
    (x, CollarShift.rescale t) = _
  rw [e]
  exact (gluing.collars body).pos (BoundaryGluing.quotient West.attachment).model (x, d)

lemma ungappedVertex_lo s x (d : Half) (t : ClosedBand) (h : t.val = -8*d.val) :
    ungappedVertex (lo s) ((vertex _).body.collar.map ((boundaryCharts _).chart (low s).2 x, d)) =
      slotInSeparator s x t := by
  unfold slotInSeparator ungappedVertex
  erw [comp_apply, (vertexInclusion (lo s)).collar, boundaryChart_compatibility, slot_point]
  unfold slotBasisChange
  cases r : slotReversed s with
  | false => rw [Bool.cond_false,TorusMatrix.one_act,ungapped_source _ d ((Manifold.Collars.Cylinder.reverseInterval false) t) h,source_chart,r]; rfl
  | true =>
    rw [Bool.cond_true, ungapped_target _ d _ (by change -t.val = _; rw [h]; ring),
      target_chart, r, ← TorusMatrix.mul_act, flip_sq, TorusMatrix.one_act]; rfl

lemma ungappedVertex_hi s x (d : Half) (t : ClosedBand) (h : t.val = 8*d.val) :
    ungappedVertex (hi s) ((vertex _).body.collar.map
        ((boundaryCharts _).chart (high s).2 ((flipSlot s).act x), d)) =
      slotInSeparator s x t := by
  unfold slotInSeparator ungappedVertex
  erw [comp_apply, (vertexInclusion (hi s)).collar, boundaryChart_compatibility, slot_point]
  unfold slotBasisChange
  cases r : slotReversed s with
  | false => rw [Bool.cond_false,TorusMatrix.one_act,ungapped_target _ d ((Manifold.Collars.Cylinder.reverseInterval false) t) h,target_chart,r]; rfl
  | true =>
    rw [Bool.cond_true, ungapped_source _ d _ (by change -t.val = _; rw [h]; ring), source_chart, r]; rfl

lemma range_ungappedVertex (i) : range (ungappedVertex i) = decomposition.reach i := by
  apply Subset.antisymm
  · rintro y ⟨p, rfl⟩
    by_cases h : p ∈ range (vertex i).body.collar.map
    case neg => exact Or.inl ⟨_,(ungappedVertex_out i p h).symm⟩
    obtain ⟨⟨e, d⟩, rfl⟩ := h
    rcases le_total CollarShift.minHeight d with hd|hd
    · obtain ⟨d, rfl⟩ := CollarShift.mem_range_shift d hd
      exact Or.inl ⟨_, (ungappedVertex_shift i e d).symm⟩
    change d.val ≤ 1/8 at hd
    obtain ⟨⟨j, x⟩, rfl⟩ := (boundaryCharts i).equiv.surjective e
    obtain ⟨s, h⟩ := j
    right
    refine mem_iUnion.mpr ⟨s, ?_⟩
    rcases h with h|h
    · subst i
      let t : ClosedBand := ⟨-8*d.val, by constructor <;> linarith [d.prop.1]⟩
      exact ⟨(x, t), Or.inl ⟨rfl, show -8*d.val ≤ 0 by linarith [d.prop.1]⟩,
        (ungappedVertex_lo s x d t rfl).symm⟩
    · subst i
      let t : ClosedBand := ⟨8*d.val, by constructor <;> linarith [d.prop.1]⟩
      obtain ⟨x, rfl⟩ := (flipSlot s).diffeomorph.surjective x
      exact ⟨(x, t), Or.inr ⟨rfl, show 0 ≤ 8*d.val by linarith [d.prop.1]⟩,
        (ungappedVertex_hi s x d t rfl).symm⟩
  · rintro y (⟨p,rfl⟩ | h)
    · by_cases h : p ∈ range (vertex i).body.collar.map
      · obtain ⟨⟨e, d⟩, rfl⟩ := h
        exact ⟨_, ungappedVertex_shift i e d⟩
      exact ⟨_, ungappedVertex_out i p h⟩
    obtain ⟨s, ⟨x, t⟩, hh, rfl⟩ := mem_iUnion.mp h
    change (_ ∧ t.val ≤ 0) ∨ (_ ∧ 0 ≤ t.val) at hh
    rcases hh with ⟨rfl,h⟩|⟨rfl,h⟩
    · let d : Half := ⟨-t.val/8, by constructor <;> linarith [t.prop.1]⟩
      exact ⟨_, ungappedVertex_lo s x d t (by dsimp [d]; ring)⟩
    · let d : Half := ⟨t.val/8, by constructor <;> linarith [t.prop.2]⟩
      exact ⟨_, ungappedVertex_hi s x d t (by dsimp [d]; ring)⟩

end Decomposition.Seams

end

end OAI.Geometry.ExoticSphere
