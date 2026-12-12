import OAI.Geometry.ExoticSphere.CollarSlots.PlacementSquares
import OAI.Geometry.ExoticSphere.CollarSlots.SlotWindows
import OAI.Geometry.ExoticSphere.SlotAction.BandInsertion

/-!
A composite word of slot operations has the same placement as the composite of its geometric
representatives.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {R : HeightSplitting} {p : SeamDecomposition R} {O : WestComplement p}

open Skein.Collar OAI.CategoryTheory.DG Skein.EnhancedSewing _root_.CategoryTheory

abbrev manifoldFamily (O : WestComplement p) (x : Inputs Color) : ManifoldFamily :=
  ⟨x.ι, fun i => chamberSpace O (x.color i)⟩

namespace SlotAtlas

variable (W : SlotAtlas O)
variable {x y z : Inputs Color}

open SlotAction.LinearGrammar

abbrev PlacementChoices (O : WestComplement p) (f : x ⟶ y) :=
  ∀ j, SlotPlacements O (f.term j)

def Represents (f : x ⟶ y) (F : manifoldFamily O x ⟶ manifoldFamily O y) : Prop :=
  Inputs.Total f ∧ ∃ e : PlacementChoices O f,
    (∀ j, W.OrderedPlacements (f.term j) (e j)) ∧
    (∀ j i h, F.Component i j (e j i h))

lemma Represents.of (f : x ⟶ y) (F : manifoldFamily O x ⟶ manifoldFamily O y)
    (claims : ∀ i, i ∈ used (f.term (F.next i)))
    (k : ∀ j (e : SlotPlacements O (f.term j)),
      (∀ i h, F.Component i j (e i h)) → W.OrderedPlacements (f.term j) e) :
    W.Represents f F := by

  have ex j i (h : i ∈ used (f.term j)) : ∃ e, F.Component i j e := by
    cases f.disjointInputs h (claims i)
    exact ⟨_, F.component i⟩
  choose e he using ex
  exact ⟨fun i => ⟨_, claims i⟩, e, fun j => k j _ (he j), he⟩

lemma Represents.pick (s : y.ι → x.ι) (hs : Injective s)
    (hc : ∀ j, x.color (s j) = y.color j)
    (F : manifoldFamily O x ⟶ manifoldFamily O y) (hit : Surjective s)
    (via : ∀ j, F.Component (s j) j (same (congrArg (chamberSpace O) (hc j)))) :
    W.Represents (x.pick y s hs hc) F := by
  refine Represents.of W _ _ (fun i => ?_) (fun j e he => ?_)
  · obtain ⟨j, rfl⟩ := hit i
    rw [← (via j).dest, Inputs.term_pick, used_ascribe, used_var]
    rfl
  · exact singleton_ordered (hc j) e (fun h => (he _ h).uniq (via j))
where
  singleton_ordered {c} {i} (g : x.color i = c)
      (e : SlotPlacements O (ascribe (var x i) c g))
      (h : ∀ m, e i m = same (congrArg (chamberSpace O) g)) :
      W.OrderedPlacements _ e := by
    subst g
    exact W.orderedPlacements_var x.color i h

variable {W}

namespace Represents
variable {f : x ⟶ y} {F : manifoldFamily O x ⟶ manifoldFamily O y}

lemma total (r : W.Represents f F) : Inputs.Total f := r.1

lemma used_next (r : W.Represents f F) (i) :
    i ∈ used (f.term (F.next i)) := by

  obtain ⟨j, h⟩ := r.total i
  obtain ⟨_, _, v⟩ := r.2
  cases (v j i h).dest
  exact h

lemma comp {g : y ⟶ z} {G : manifoldFamily O y ⟶ manifoldFamily O z}
    (r : W.Represents f F) (s : W.Represents g G) :
    W.Represents (f ≫ g) (F ≫ G) := by
  refine of W _ _ (fun i => via_used (hg := f.disjointInputs) (s.used_next _) (r.used_next i)) ?_
  obtain ⟨_, r, v⟩ := r.2
  obtain ⟨_, s, w⟩ := s.2
  exact fun k _ u => (s k).sub (hg := f.disjointInputs) r fun hg hf =>
    (u _ (via_used (hg := f.disjointInputs) hg hf)).uniq ((v _ _ hf).comp (w k _ hg))

end Represents

namespace Represents

variable {a b : TermContext Color}
  {f : inputs a ⟶ inputs b}
  {F : manifoldFamily O (inputs a) ⟶ manifoldFamily O (inputs b)}
  (r : W.Represents f F) (h : PhaseMode)

def ambientCylinder : PlacementFamily (a.post (W.collarInput h)) (b.post (W.collarInput h)) :=
  ⟨fun j => (r.2.choose_spec.1 j).insertion h, f.disjointInputs⟩

lemma ambientCylinder_inducedMap :
    (r.ambientCylinder h).inducedMap = (W.rename h).raw.map (asHom f) :=
  TermContext.hom_ext fun j => (r.2.choose_spec.1 j).erase_insertion h

lemma ambientCylinder_maps : (r.ambientCylinder h).Maps F :=
  fun i =>
    let u := r.used_next i
    ⟨u, (r.2.choose_spec.2 _ i u).uniq (F.component i)⟩

end Represents

abbrev normalizedInput (W : SlotAtlas O) (h : PhaseMode) (X : ContextPresentation Color) :=
  (X.ctx.post (W.collarInput h)).normalize

section
variable (X Y : ContextPresentation Color)

variable {f : X.toInputs ⟶ Y.toInputs} {F : manifoldFamily O X.toInputs ⟶
    manifoldFamily O Y.toInputs}

def indexIso (O : WestComplement p) :
    manifoldFamily O X.toInputs ≅ manifoldFamily O (inputs X.ctx) :=
  FamilyMap.reindexIso _ _ X.key (fun i => congrArg (chamberSpace O) (X.spell i))

lemma inputIndex (W : SlotAtlas O) (h : PhaseMode) (i) :
    (W.normalizedInput h X).color (X.key i) = W.collarInput h (X.color i) :=
  ((X.ctx.post (W.collarInput h)).normalize_color (X.key i)).trans
    (congrArg (W.collarInput h) (X.spell i))

lemma indexMap (W : SlotAtlas O) (h : PhaseMode) (i) :
    (space (W.normalizedInput h X)).chamberSpace (X.key i) = chamberSpace O (X.color i) :=
  congrArg (fun c => c.region.chamber.inside) (inputIndex X W h i)

def inputIso (W : SlotAtlas O) (h : PhaseMode) :
    manifoldFamily O X.toInputs ≅ space (W.normalizedInput h X) :=
  indexIso X O ≪≫ PlacementFamily.normalizeIso (X.ctx.post (W.collarInput h))

lemma inputIso_forward (W : SlotAtlas O) (h : PhaseMode) (i) :
    (inputIso X W h).hom.Component i (X.key i) (same (indexMap X W h i).symm) := by

  dsimp only [inputIso, indexIso, PlacementFamily.normalizeIso, FamilyMap.reindexIso, Iso.trans]
  rw [FamilyMap.reindex_comp]
  rfl

lemma inputIso_backward (W : SlotAtlas O) (h : PhaseMode) (i) :
    (inputIso X W h).inv.Component (X.key i) i (same (indexMap X W h i)) := by
  dsimp only [inputIso, indexIso, PlacementFamily.normalizeIso, FamilyMap.reindexIso, Iso.trans]
  rw [FamilyMap.reindex_comp]
  apply FamilyMap.component_reindex
  exact X.key.symm_apply_apply _

lemma represents_onPage (W : SlotAtlas O) :
    W.Represents X.fromContext (indexIso X O).inv :=
  Represents.pick W _ _ _ _ X.key.surjective
    (fun i => by dsimp only [indexIso, FamilyMap.reindexIso]; apply FamilyMap.component_reindex; exact X.key.symm_apply_apply i)

lemma represents_offPage (W : SlotAtlas O) :
    W.Represents X.toContext (indexIso X O).hom :=
  Represents.pick W _ _ _ _ X.key.symm.surjective
    (fun j => by dsimp only [indexIso, FamilyMap.reindexIso]; apply FamilyMap.component_reindex; exact X.key.apply_symm_apply j)

namespace Represents

variable (r : W.Represents f F) (h : PhaseMode)

include r

lemma written :
    W.Represents (asInputs (ContextPresentation.contextMap X Y f))
      ((indexIso X O).inv ≫ F ≫ (indexIso Y O).hom) :=
  (represents_onPage X W).comp (r.comp (represents_offPage Y W))

def placementFamily : PlacementFamily (W.normalizedInput h X) (W.normalizedInput h Y) :=
  ((r.written X Y).ambientCylinder h).normalize

lemma inducesMap :
    (r.placementFamily X Y h).inducedMap = (W.rename h).functor.map
      (ContextPresentation.contextMap X Y f) := by
  unfold placementFamily
  rw [PlacementFamily.format_inducedMap, ambientCylinder_inducedMap]; rfl

lemma maps :
    (r.placementFamily X Y h).Maps ((inputIso X W h).inv ≫ F ≫ (inputIso Y W h).hom) :=
  ((r.written X Y).ambientCylinder_maps h).format

lemma has {i j e} (v : F.Component i j e) :
    (r.placementFamily X Y h).HasComponent (X.key i) (Y.key j)
      ((same (indexMap X W h i)).comp (e.comp (same (indexMap Y W h j).symm))) :=
  (r.maps X Y h).has ((inputIso_backward ..).comp (v.comp (inputIso_forward ..)))

end Represents
end

variable (X : ContextPresentation Color) (c : Color)

abbrev Placements (O : WestComplement p) :=
  (i : X.ι) → Manifold.Collars.OrientedEmbedding (chamberSpace O (X.color i)) (chamberSpace O c)

def Realized (W : SlotAtlas O)
    (f : X.toInputs ⟶ (ContextPresentation.atom c).toInputs)
    (e : Placements X c O) :=
  W.OrderedPlacements (f.term ()) (fun i _ => e i)

def placementsFamilyMap (e : Placements X c O) :
    manifoldFamily O X.toInputs ⟶ manifoldFamily O (ContextPresentation.atom c).toInputs :=
      ⟨fun _ => (), e⟩

namespace Realized

variable {X c}
variable {f : X.toInputs ⟶ (ContextPresentation.atom c).toInputs} {e : Placements X c O}
variable (r : Realized X c W f e) (hf : Inputs.Total f) (h : PhaseMode)

include r hf

lemma represents : W.Represents f (placementsFamilyMap X c e) :=
  ⟨hf, (fun _ i _ => e i), (fun _ => r), fun _ i _ => (placementsFamilyMap X c e).component i⟩

abbrev placementFamily :
    PlacementFamily (W.normalizedInput h X) ctx⟦W.collarInput h c⟧ :=
  (r.represents hf).placementFamily X (ContextPresentation.atom c) h

lemma inducesMap :
    (r.placementFamily hf h).inducedMap = (W.rename h).functor.map (ContextPresentation.contextMap X
        (ContextPresentation.atom c) f) :=
  (r.represents hf).inducesMap X (ContextPresentation.atom c) h

lemma has (i) :
    (r.placementFamily hf h).HasComponent (X.key i) (0 : Fin 1) ((same (indexMap X W h i)).comp
        (e i)) :=
  (r.represents hf).has X (ContextPresentation.atom c) h ((placementsFamilyMap X c e).component i)

lemma used (j) : ((r.placementFamily hf h).term j).used = univ := by
  obtain rfl : j = (0 : Fin 1) := Fin.eq_zero _
  refine eq_univ_of_forall fun k => ?_
  obtain ⟨i, rfl⟩ := X.key.surjective k
  exact (r.has hf h i).choose

lemma leg (i) (u : X.key i ∈ ((r.placementFamily hf h).term (0 : Fin 1)).used) :
    (((r.placementFamily hf h).term (0 : Fin 1)).leg u).ambient =
      (same (indexMap X W h i)).comp (e i) :=
  (r.has hf h i).choose_spec

end Realized
end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere

/-! ## Exact positive `GeometricSquare` of the `SlotAction` -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {R : HeightSplitting} {p : SeamDecomposition R} {O : WestComplement p}

open SlotAction.GluingSquare Skein.EnhancedSewing OAI.CategoryTheory.DG _root_.CategoryTheory

namespace SlotAtlas

abbrev vacuumContext (W : SlotAtlas O) (h : PhaseMode) (X : ContextPresentation Color) :
    VacuumContext h := {
  ctx := W.normalizedInput h X
  keys_zero i := by
    obtain ⟨j, rfl⟩ := X.key.surjective i
    rw [inputIndex]
    rfl
}

lemma vacuum (W : SlotAtlas O) (h : PhaseMode) (X : ContextPresentation Color)
    (f : ctx⟦⟧ ⟶ X.ctx) :
    (W.vacuumContext h X).vacuum = (W.rename h).functor.map f := by
  let b := (ctx⟦⟧ : TermContext Color)
  let F : manifoldFamily O (inputs b) ⟶ manifoldFamily O (inputs X.ctx) :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have r : W.Represents (asInputs f) F := by
    refine Represents.of W _ _ (fun i => Fin.elim0 i) ?_
    intro j e _
    obtain ⟨d, hd⟩ := W.exists_orderedPlacements ((asInputs f).term j)
    rw [show e = d from funext fun i => Fin.elim0 i]
    exact hd

  rw [VacuumContext.vacuum, PlacementFamily.nil_ext (W.vacuumContext h X).emptyPlacements
      (r.ambientCylinder h).normalize,
     PlacementFamily.format_inducedMap, r.ambientCylinder_inducedMap]
  rfl

namespace Represents
variable {W : SlotAtlas O} (X Y : ContextPresentation Color)
variable {f : X.toInputs ⟶ Y.toInputs} {F : manifoldFamily O X.toInputs ⟶
    manifoldFamily O Y.toInputs}
variable (r : W.Represents f F) (h : PhaseMode)

include r

def realizedMap : RealizedMap (W.vacuumContext h X) (W.vacuumContext h Y) :=
  ⟨_, _, r.maps X Y h⟩

lemma reindex :
    (inputIso X W h).hom ≫ (r.realizedMap X Y h).familyMap = F ≫ (inputIso Y W h).hom :=
  Iso.hom_inv_id_assoc ..

lemma inducedMap :
    (r.realizedMap X Y h).inducedMap = (W.rename h).functor.map
      (ContextPresentation.contextMap X Y f) :=
  r.inducesMap X Y h

end Represents

variable (W : SlotAtlas O) (h : PhaseMode) (b : Bool)

def armToSlot : manifoldFamily O (Incidences' b).toInputs ⟶ manifoldFamily O Bands'.toInputs :=
  ⟨fun a => a.s, W.upper⟩

def armToVertex :
    manifoldFamily O (Incidences' b).toInputs ⟶ manifoldFamily O (Vertices' b).toInputs :=
  ⟨fun a => a.i, fun a => W.halfCollarEmbedding ⟨a.s, a.touch⟩⟩

def insertSlots : manifoldFamily O Bands'.toInputs ⟶ manifoldFamily O (Ambient b).toInputs :=
  ⟨fun _ => (), W.wide b⟩

def insertVertices :
    manifoldFamily O (Vertices' b).toInputs ⟶ manifoldFamily O (Ambient b).toInputs :=
  ⟨fun _ => (), fun i => W.vertexEmb b i i.prop⟩

lemma familyMapSquare : W.armToSlot b ≫ W.insertSlots b = W.armToVertex b ≫ W.insertVertices b := by

  apply FamilyMap.ext_left
  intro a
  change FamilyMap.Component (W.armToVertex b ≫ W.insertVertices b) a ()
    ((W.upper a).comp (W.wide b a.s))
  rw [← W.square]
  rfl

lemma represents_armToSlot : W.Represents (GluingSquare.incidenceToSlots b) (W.armToSlot b) := by
  refine ⟨total_incidenceToSlots b, _, W.orderedPlacements_tensorCompatible b, ?_⟩
  intro s a h
  change a ∈ (tensorCompatible b s).includeColors.used at h
  rw [VertexOperation.used_includeColors, used_tensorCompatible] at h
  subst s; rfl

lemma represents_armToVertex : W.Represents (GluingSquare.left b) (W.armToVertex b) := by
  refine ⟨total_left b, _, W.ordered_incident_arms b, ?_⟩
  intro i a h
  cases (SlotSquare.mem_incident_arms b i a).mp h
  rfl

lemma represents_insertSlots : W.Represents (GluingSquare.stack b) (W.insertSlots b) :=
  ⟨total_stack b, _, fun _ => W.orderedPlacements_display b, fun _ _ _ => rfl⟩

lemma represents_insertVertices : W.Represents (glueVertices b) (W.insertVertices b) :=
  ⟨total_glueVertices b, _, fun _ => W.orderedPlacements_cloth b, fun _ _ _ => rfl⟩

def geometricSquare : GeometricSquare h where
  arms := W.vacuumContext h (Incidences' b)
  vertices := W.vacuumContext h (Vertices' b)
  slots := W.vacuumContext h Bands'
  whole := W.vacuumContext h (Ambient b)
  north := (W.represents_armToSlot b).realizedMap (Incidences' b) Bands' h
  east := (W.represents_insertSlots b).realizedMap Bands' (Ambient b) h
  west := (W.represents_armToVertex b).realizedMap (Incidences' b) (Vertices' b) h
  south := (W.represents_insertVertices b).realizedMap (Vertices' b) (Ambient b) h
  comm := by

    simp only [Represents.realizedMap, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc (W.armToSlot b), W.familyMapSquare, Category.assoc]

lemma reindex_north :
    (inputIso (Incidences' b) W h).hom ≫ (W.geometricSquare h b).north.familyMap =
      W.armToSlot b ≫ (inputIso Bands' W h).hom :=
  (W.represents_armToSlot b).reindex (Incidences' b) Bands' h

lemma inducedMap_north :
    (W.geometricSquare h b).north.inducedMap =
      (W.rename h).functor.map (ContextPresentation.contextMap (Incidences' b) Bands'
          (GluingSquare.incidenceToSlots b)) :=
  (W.represents_armToSlot b).inducedMap (Incidences' b) Bands' h

lemma reindex_east :
    (inputIso Bands' W h).hom ≫ (W.geometricSquare h b).east.familyMap =
      W.insertSlots b ≫ (inputIso (Ambient b) W h).hom :=
  (W.represents_insertSlots b).reindex Bands' (Ambient b) h

lemma inducedMap_east :
    (W.geometricSquare h b).east.inducedMap =
      (W.rename h).functor.map (ContextPresentation.contextMap Bands' (Ambient b)
          (GluingSquare.stack b)) :=
  (W.represents_insertSlots b).inducedMap Bands' (Ambient b) h

lemma reindex_west :
    (inputIso (Incidences' b) W h).hom ≫ (W.geometricSquare h b).west.familyMap =
      W.armToVertex b ≫ (inputIso (Vertices' b) W h).hom :=
  (W.represents_armToVertex b).reindex (Incidences' b) (Vertices' b) h

lemma inducedMap_west :
    (W.geometricSquare h b).west.inducedMap =
      (W.rename h).functor.map (ContextPresentation.contextMap (Incidences' b) (Vertices' b)
          (GluingSquare.left b)) :=
  (W.represents_armToVertex b).inducedMap (Incidences' b) (Vertices' b) h

lemma reindex_south :
    (inputIso (Vertices' b) W h).hom ≫ (W.geometricSquare h b).south.familyMap =
      W.insertVertices b ≫ (inputIso (Ambient b) W h).hom :=
  (W.represents_insertVertices b).reindex (Vertices' b) (Ambient b) h

lemma inducedMap_south :
    (W.geometricSquare h b).south.inducedMap =
      (W.rename h).functor.map (ContextPresentation.contextMap (Vertices' b) (Ambient b)
          (glueVertices b)) :=
  (W.represents_insertVertices b).inducedMap (Vertices' b) (Ambient b) h

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere

/-! ## Placement registrations for `SignedColor` actions -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

namespace Action

open SlotAction.VertexActions

abbrev inOne (a : SignedColor) := (ContextPresentation.atom a).post VertexColor.color

abbrev inTwo (a b : SignedColor) :=
  ((ContextPresentation.atom a).sum (ContextPresentation.atom b)).post VertexColor.color

abbrev pairOperation (O : WestComplement p) (a b : SignedColor) (c : Color)
    (l : Manifold.Collars.OrientedEmbedding (chamberSpace O a.color) (chamberSpace O c))
    (r : Manifold.Collars.OrientedEmbedding (chamberSpace O b.color) (chamberSpace O c)) :
    SlotAtlas.Placements (inTwo a b) c O
  | .inl _ => l
  | .inr _ => r

abbrev fullReindexing := changeOfColorsIncludeColors true Set.univ

abbrev sendTorusCylinder (a : SignedColor) (s : a.slots) (t) :=
  ((send a s t).term ()).includeColors

abbrev mixTorusCylinder (a : SignedColor) (s : a.slots) :=
  ((merge a s).term ()).includeColors

lemma slotWord_sendBand (t) :
    (sendTorusCylinder .band bandSlot t).slotWord 0 = [((), t)] := by
  rw [sendTorusCylinder, VertexOperation.slotWord_includeColors_P _ rfl, bandWord_send]; rfl

lemma slotWord_mixBand :
    (mixTorusCylinder .band bandSlot).slotWord 0 = [(Sum.inl (), 1), (Sum.inr (), 1)] := by
  rw [mixTorusCylinder, VertexOperation.slotWord_includeColors_P _ rfl, merge, bandWord_attachBand]
  rw [ite_eq_right (not_not.mpr rfl), ite_eq_right (not_not.mpr rfl)]
  rfl

variable {i : Seam}

lemma slotWord_sendVertex (d : IncidentSlots i) {s : Slot} (hs : Incident i s) :
    (sendTorusCylinder (SlotAction.vertex i) d 1).slotWord s =
      if s = d then [((), Leg.flip i s)] else [] := by
  rw [sendTorusCylinder, VertexOperation.slotWord_includeColors _ _ hs, bandWord_send,
      VertexOperation.branchWord, vertexInput_send]
  split <;> simp [wrap, VertexColor.slotTurn, bridge, mirror, Leg.flip, flipSlot]

lemma slotWord_mixVertex_of_ne (d : IncidentSlots i) {s : Slot} (hs : Incident i s)
    (ne : s ≠ d) :
    (mixTorusCylinder (SlotAction.vertex i) d).slotWord s = [(Sum.inl (), 1)] := by
  rw [mixTorusCylinder, VertexOperation.slotWord_includeColors _ _ hs, merge, bandWord_attachBand,
      ite_eq_left ne,
    wrap_empty,VertexOperation.branchWord,vertexInput_attachBand,ite_eq_right (by nofun)]
  rfl

lemma slotWord_mixVertex_self (d : IncidentSlots i) :
    (mixTorusCylinder (SlotAction.vertex i) d).slotWord d =
      if lo d = i then [(Sum.inl (), 1), (Sum.inr (), Leg.flip i d)]
      else [(Sum.inr (), Leg.flip i d), (Sum.inl (), 1)] := by
  rw [mixTorusCylinder, VertexOperation.slotWord_includeColors _ _ d.prop, merge,
      bandWord_attachBand, ite_eq_right (not_not.mpr rfl),
    ite_eq_left (by nofun), VertexOperation.branchWord,vertexInput_attachBand,ite_eq_right (by nofun)]
  change wrap (bridge i d) [(Sum.inl (), 1)] [(Sum.inr (), 1)] = _
  change _ = if lo d = i then [(Sum.inl (), 1), (Sum.inr (), bridge i d)]
    else [(Sum.inr (), bridge i d), (Sum.inl (), 1)]
  unfold bridge
  split <;> simp [wrap]

lemma txL_fit : Admissible .band .band 0 0 1 (fun w => (w-1)/2) :=
  .torusCylinder rfl ⟨by fun_prop, fun x => by norm_num [det_unit]⟩
    (fun x hx => (Skein.TangleCategory.leftHalf ⟨x, hx⟩).prop)

lemma txR_fit : Admissible .band .band 0 0 1 (fun w => (w+1)/2) :=
  .torusCylinder rfl ⟨by fun_prop, fun x => by norm_num [det_unit]⟩
    (fun x hx => (Skein.TangleCategory.rightHalf ⟨x, hx⟩).prop)

lemma turn_fit (t : TorusMatrix) : Admissible .band .band 0 0 t (fun w => t.det * w) := by
  refine .torusCylinder rfl (.turn _) ?_
  change MapsTo _ Band Band
  rintro x ⟨l, u⟩
  rcases det_sign t with h|h <;> rw [h] <;> constructor <;> norm_num <;> linarith

end Action

namespace SlotAtlas

open Action SlotAction.VertexActions

variable (W : SlotAtlas O)

lemma realized_step (t : TorusMatrix) (e : Manifold.Collars.OrientedEmbedding torusCylinder.inside
      torusCylinder.inside)
    (chart : ∀ (z : Angles) (w : Band),
      (e.f (z, w)).1 = t.act z ∧ (e.f (z, w)).2.val = t.det * w) :
    W.Realized (inOne .band) .band (Action.fullReindexing.arrow (step t)) (fun _ => e) := by
  change W.OrderedPlacements (sendTorusCylinder .band bandSlot t) _
  refine ⟨fun _ _ w => t.det * w, ?_, ?_⟩
  · intro _ s u h
    obtain rfl : s = 0 := (sendTorusCylinder .band bandSlot t).dest h
    rw [slotWord_sendBand] at h
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp h)).2

    refine W.realizesSlot_torusCylinder (turn_fit _) ?_
    intro z w
    exact (W.torusCylinder_name (e.f (z, w)).1 (e.f (z, w)).2).trans
      (by rw [(chart z w).1, (chart z w).2])
  intro s
  by_cases k : s = 0
  · rw [k, slotWord_sendBand]; simp
  rw [SlotOperation.out _ k]; simp

lemma realized_halves (l r : Manifold.Collars.OrientedEmbedding torusCylinder.inside
      torusCylinder.inside)
    (halves : l.f = Prod.map id Skein.TangleCategory.leftHalf ∧ r.f =
        Prod.map id Skein.TangleCategory.rightHalf) :
    W.Realized (inTwo .band .band) .band (Action.fullReindexing.arrow stack)
      (pairOperation O .band .band .band l r) := by
  change W.OrderedPlacements (mixTorusCylinder .band bandSlot) _
  refine ⟨Sum.elim (fun _ _ w => (w-1)/2) (fun _ _ w => (w+1)/2), ?_, ?_⟩
  · intro j s t h
    obtain rfl : s = 0 := (mixTorusCylinder .band bandSlot).dest h
    have k := h
    rw [slotWord_mixBand, List.mem_cons, List.mem_singleton] at k
    rcases k with h|h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine W.realizesSlot_torusCylinder txL_fit ?_
      intro z w; rw [halves.1, TorusMatrix.one_act]; exact W.torusCylinder_name z (Skein.TangleCategory.leftHalf w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine W.realizesSlot_torusCylinder txR_fit ?_
      intro z w; rw [halves.2, TorusMatrix.one_act]; exact W.torusCylinder_name z (Skein.TangleCategory.rightHalf w)
  intro s
  by_cases k : s = 0
  · rw [k, slotWord_mixBand, List.pairwise_cons]
    refine ⟨?_, by simp⟩
    intro j h
    obtain rfl := List.mem_singleton.mp h

    intro v hv w hw
    change (v-1)/2 < (w+1)/2
    linarith [show v < 1 from hv.2, show -1 < w from hw.1]
  rw [SlotOperation.out _ k]; simp

variable {i : Seam}

lemma realized_touch (d : IncidentSlots i) :
    W.Realized (inOne .band) (.vertex i)
      (Action.fullReindexing.arrow (insertIdentity (SlotAction.vertex i) d))
        (fun _ => W.halfCollarEmbedding d) := by
  change W.OrderedPlacements (sendTorusCylinder (SlotAction.vertex i) d 1) _
  refine ⟨fun _ => Leg.halfTorusCylinder i, ?_, ?_⟩
  · intro _ s t h
    have k := h
    rw [slotWord_sendVertex d ((sendTorusCylinder _ _ _).dest h)] at k
    split at k
    · obtain rfl : s = d := by assumption
      obtain rfl := (Prod.mk.inj (List.mem_singleton.mp k)).2
      exact W.reparametrizeTube_realizesSlot (Leg.half_admissible d)
    · cases k
  intro s
  by_cases k : Incident i s
  · rw [slotWord_sendVertex d k]; split <;> simp
  rw [SlotOperation.out _ k]; simp

lemma realized_merge (d : IncidentSlots i) :
    W.Realized (inTwo (SlotAction.vertex i) .band) (.vertex i)
      (Action.fullReindexing.arrow (merge (SlotAction.vertex i) d))
      (pairOperation O (SlotAction.vertex i) .band (.vertex i) (W.armInclusion d)
          (W.halfCollarEmbedding d)) := by
  change W.OrderedPlacements (mixTorusCylinder (SlotAction.vertex i) d) _
  refine ⟨Sum.elim (fun _ => (Leg.clasp d).heightMap) (fun _ => Leg.halfTorusCylinder i), ?_, ?_⟩
  · intro j s t h
    have hs := (mixTorusCylinder (SlotAction.vertex i) d).dest h
    have k := h
    by_cases eq : s = d

    · subst s
      rw [slotWord_mixVertex_self] at k
      split at k <;>
        rw [List.mem_cons, List.mem_singleton] at k <;>
        rcases k with k|k <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      · exact W.stretch_realizesSlot (Leg.clasp d) hs
      · exact W.reparametrizeTube_realizesSlot (Leg.half_admissible d)
      · exact W.reparametrizeTube_realizesSlot (Leg.half_admissible d)
      · exact W.stretch_realizesSlot (Leg.clasp d) hs
    · rw [slotWord_mixVertex_of_ne d hs eq] at k
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp k)
      exact W.stretch_realizesSlot (Leg.clasp d) hs
  intro s
  by_cases eq : s = d
  · subst s; rw [slotWord_mixVertex_self]; split
    · next e =>
      rw [List.pairwise_cons]
      refine ⟨?_, by simp⟩
      intro j k; obtain rfl := List.mem_singleton.mp k
      intro _ hv _ hw
      have lt := Leg.clasp_lt d hv hw
      rw [ite_eq_left e] at lt
      exact lt
    · next e =>
      rw [List.pairwise_cons]
      refine ⟨?_, by simp⟩
      intro j k; obtain rfl := List.mem_singleton.mp k
      intro _ hv _ hw
      have lt := Leg.clasp_lt d hw hv
      rw [ite_eq_right e] at lt
      exact lt
  by_cases k : Incident i s
  · rw [slotWord_mixVertex_of_ne d k eq]; simp
  rw [SlotOperation.out _ k]; simp

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
