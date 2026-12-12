import OAI.Geometry.ExoticSphere.HorizontalDescent.HandleFactorization
import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceBars
import OAI.Geometry.ExoticSphere.HorizontalDescent.SlotPartition

/-!
Partial and full bar composites recover the prescribed restoration targets and their leg maps.
-/

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG hiding Slot live Seam
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.SimplicialTotal OAI.CategoryTheory.HorizontalBar.Realization
  OAI.CategoryTheory.HorizontalBar.BimoduleClass

local notation "ice" => Functor.const CategoryTheory.HorizontalBar.SimplexOp
local notation "O" => CategoryTheory.HorizontalBar.simplex 0

open OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.ExoticSphere.BigradedTrace
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram
  OAI.Geometry.ExoticSphere.HorizontalDescent.SlotPartition
open OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceBars
  (vertexBar vertexBar_map vertexRealization vertexMap includeZero tileContext
    restoreVertexBar restoreTot restore fromDegreeZero fromZero admissible vertexTile vertexTileMap)
open OAI.Geometry.ExoticSphere.SlotAction (SignedColor vertex live)

lemma CategoryTheory.HorizontalBar.nonempty_realizationIso :
    ∃ e : functor ≅ realizeAlg,
      ∀ A, e.hom.app ((ice).obj A) ≫ constantAugAlg.app A = constantOut.app A := by
  change ∃ e : data.realize ≅ realizeAlg, ∀ A,
    e.hom.app ((ice).obj A) ≫ constantAugAlg.app A = data.ladder.base.app A
  rw [data_eq]
  exact ⟨Iso.refl _, fun A => id_comp _⟩
attribute [local irreducible] functor

def CategoryTheory.HorizontalBar.realizationIso : functor ≅ realizeAlg :=
  CategoryTheory.HorizontalBar.nonempty_realizationIso.choose

lemma CategoryTheory.HorizontalBar.realizationIso_includeZero (x : SimplicialAlgebra) :
    CategoryTheory.HorizontalBar.Realization.includeZero x ≫
      CategoryTheory.HorizontalBar.realizationIso.hom.app x =
      Geometry.ExoticSphere.HorizontalDescent.IncidenceBars.includeZero x := by
  have k := CategoryTheory.HorizontalBar.nonempty_realizationIso.choose_spec
  change ∀ A, CategoryTheory.HorizontalBar.realizationIso.hom.app _ ≫ _ = _ at k
  have h (A) :
      constantIn A ≫ CategoryTheory.HorizontalBar.realizationIso.hom.app _ =
        inv (constantAugAlg.app A) := by
    rw [←cancel_mono (constantAugAlg.app A), assoc, k, constantIn_base, IsIso.inv_hom_id]

  have l : zeroMap x = fromDegreeZero x := by
    ext i : 1
    exact congrArg x.map (eq_degeneracy (fromZero i)).symm
  rw [CategoryTheory.HorizontalBar.Realization.includeZero, assoc,
      CategoryTheory.HorizontalBar.realizationIso.hom.naturality, ←assoc, h, l]
  rfl

section
variable {x y x' y' : SimplicialAlgebra}

/-- Mark the realization by an isomorphic row. -/
def CategoryTheory.HorizontalBar.realizationMarking (p : x ⟶ y) [IsIso p] :
    CategoryTheory.HorizontalBar.Marking (functor.obj x) (realizeAlg.obj y) :=
  (WeakEq.iso (functor.map p ≫ CategoryTheory.HorizontalBar.realizationIso.hom.app y)).isoHo

lemma CategoryTheory.HorizontalBar.realizationMarking_includeZero (p : x ⟶ y) [IsIso p] :
    ho (CategoryTheory.HorizontalBar.Realization.includeZero x) ≫
      (CategoryTheory.HorizontalBar.realizationMarking p).hom =
      ho (p.app O ≫ Geometry.ExoticSphere.HorizontalDescent.IncidenceBars.includeZero y) := by
  rw [CategoryTheory.HorizontalBar.realizationMarking, WeakEq.isoHo_hom, ←ho_comp, ←assoc,
      includeZero_map, assoc, CategoryTheory.HorizontalBar.realizationIso_includeZero]

lemma CategoryTheory.HorizontalBar.realizationMarking_map (p : x ⟶ y) [IsIso p] (p' : x' ⟶ y')
    [IsIso p']
    (u : x ⟶ x') (v : y ⟶ y')
    (h : u ≫ p' = p ≫ v) :
    ho (functor.map u) ≫ (CategoryTheory.HorizontalBar.realizationMarking p').hom =
      (CategoryTheory.HorizontalBar.realizationMarking p).hom ≫ ho (realizeAlg.map v) := by

  rw [CategoryTheory.HorizontalBar.realizationMarking,
      CategoryTheory.HorizontalBar.realizationMarking, WeakEq.isoHo_hom, WeakEq.isoHo_hom, ←ho_comp,
      ←ho_comp,
    ←assoc, ←functor.map_comp, h, functor.map_comp, assoc, assoc, CategoryTheory.HorizontalBar.realizationIso.hom.naturality]

end

namespace Geometry.ExoticSphere.HorizontalDescent.RestorationBars

variable {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (J : LabeledDiagram A)

def evaluation : TotalEvaluation :=
  ⟨IncidenceBars.evaluation J, admissible J⟩

abbrev bandAlgebra (D : Band) := TileDiagram.bandAlgebra J .identity D

abbrev tileAlgebra (x : Tile) :=
  (RestorationBars.evaluation J).evaluation.panelValue x
    ((RestorationBars.evaluation J).admissible x)

def vertexMap {x : Tile} (i : Seam) (h : i ∈ x.vertices) :
    DerivedHom (A (vertex i)) (tileAlgebra J x) :=
  inv (J.label _) ≫ ho ((RestorationBars.evaluation J).evaluation.vertexInclusion
      ((RestorationBars.evaluation J).admissible x) h)

lemma vertexMap_move {x y : Tile} (i) (h : i ∈ x.vertices) (c : TileMap x y) :
    RestorationBars.vertexMap J i h ≫ ho ((RestorationBars.evaluation J).evaluation.run c
        ((RestorationBars.evaluation J).admissible y)) =
      RestorationBars.vertexMap J i (c.vertices_mono h) := by
  rw [RestorationBars.vertexMap, RestorationBars.vertexMap, assoc, ←ho_comp,
      Evaluation.vertexInclusion_run]

lemma vertexMap_place (q : Bool) (i : Seam) (h : i ∈ SlotAction.live q) :
    RestorationBars.vertexMap J i (x := vertexTile q 0) h ≫
      ho (IncidenceBars.includeZero (vertexBar J q)) =
      IncidenceBars.vertexMap J q ⟨i, h⟩ := by
  rw [RestorationBars.vertexMap, assoc, ←ho_comp]; rfl

abbrev evaluateIncidence (q n) :=
  (RestorationBars.evaluation J).evaluation.run (toVertexTile q n)
    ((RestorationBars.evaluation J).admissible _)

lemma iso_evaluateIncidence (q n) : IsIso (evaluateIncidence J q n) :=
  ⟨(RestorationBars.evaluation J).evaluation.run (fromVertexTile q n)
      ((RestorationBars.evaluation J).admissible _),
    by rw [evaluateIncidence,Evaluation.run_seq,toVertexTile_inverse,Evaluation.run_id],
    by rw [evaluateIncidence,Evaluation.run_seq,inverse_toVertexTile,Evaluation.run_id]⟩

lemma evaluateIncidence_natural (q) {i j} (f : CategoryTheory.HorizontalBar.SimplexMap i j) :
    (RestorationBars.evaluation J).evaluation.run (simplicialMap q f)
      ((RestorationBars.evaluation J).admissible _) ≫ evaluateIncidence J q j =
      evaluateIncidence J q i ≫ (vertexBar J q).map f.toHom := by
  rw [vertexBar_map]
  change _ = _ ≫ (RestorationBars.evaluation J).evaluation.run (vertexTileMap q f) _
  rw [evaluateIncidence, evaluateIncidence, Evaluation.run_seq, Evaluation.run_seq,
      toVertexTile_stroke]

lemma vertexMap_incidenceMap (q n) {x} (c : TileMap x (diagonalTile q n))
    (i) (h : i ∈ x.vertices) :
    RestorationBars.vertexMap J i h ≫
      ho ((RestorationBars.evaluation J).evaluation.run c
          ((RestorationBars.evaluation J).admissible _) ≫ evaluateIncidence J q n) =
      RestorationBars.vertexMap J i ((toVertexTile q n).vertices_mono (c.vertices_mono h)) := by
  rw [ho_comp, ←assoc, vertexMap_move]
  exact vertexMap_move J i _ _

abbrev partialBar := (RestorationBars.evaluation J).diagonalBar partialComposition.toDoubleBarLayout

abbrev fullBar := (RestorationBars.evaluation J).diagonalBar fullComposition.toDoubleBarLayout

def partialIncidenceMap :
    CategoryTheory.HorizontalBar.Realization.row (partialBar J) 0 0 ⟶ vertexBar J false :=
  CategoryTheory.HorizontalBar.simplicialMap (evaluateIncidence J false) (fun f => by
    change ((partialBar J).map f.toHom).app 0 0 ≫ _ = _
    rw [TotalEvaluation.diagonalBar_map]
    exact evaluateIncidence_natural J false f)

local instance : IsIso (partialIncidenceMap J) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => iso_evaluateIncidence J false _)

def partialMarking :
    CategoryTheory.HorizontalBar.Marking (realizeBimodule (partialBar J)).vertex
      (vertexRealization J false) :=
  CategoryTheory.HorizontalBar.realizationMarking (partialIncidenceMap J)

def fullIncidenceMap :
    CategoryTheory.HorizontalBar.Realization.row (fullBar J) 0 0 ⟶ vertexBar J true :=
  CategoryTheory.HorizontalBar.simplicialMap (evaluateIncidence J true) (fun f => by
    change ((fullBar J).map f.toHom).app 0 0 ≫ _ = _
    rw [TotalEvaluation.diagonalBar_map]
    exact evaluateIncidence_natural J true f)

local instance : IsIso (fullIncidenceMap J) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun _ => iso_evaluateIncidence J true _)

def fullMarking :
    CategoryTheory.HorizontalBar.Marking (realizeBimodule (fullBar J)).vertex
      (vertexRealization J true) :=
  CategoryTheory.HorizontalBar.realizationMarking (fullIncidenceMap J)

def partialBarMaps : (RestorationBars.evaluation J).BarMaps partialBarLayout :=
  (RestorationBars.evaluation J).diagonal partialComposition.toDoubleBarLayout partialBarLayout rfl
    rfl union_eq_noncentralSlots

def restoreDiagonal :
    CategoryTheory.HorizontalBar.Realization.row (partialBar J) 0 0 ⟶
      CategoryTheory.HorizontalBar.Realization.row (fullBar J) 0 0 :=
  (RestorationBars.evaluation J).viaRight fullComposition (partialBarMaps J)

lemma bridge_square :
    restoreDiagonal J ≫ fullIncidenceMap J = partialIncidenceMap J ≫ restoreVertexBar J := by
  ext i : 1
  change ((RestorationBars.evaluation J).viaRight fullComposition (partialBarMaps J)).app
    (CategoryTheory.HorizontalBar.simplex i.unop.len) ≫
      evaluateIncidence J true _ = evaluateIncidence J false _ ≫
      (RestorationBars.evaluation J).evaluation.run (restore _) _
  rw [TotalEvaluation.viaRight_app]
  change (RestorationBars.evaluation J).evaluation.run (restoreTileMap _ _) _ ≫ _ = _
  rw [evaluateIncidence, evaluateIncidence, Evaluation.run_seq, Evaluation.run_seq,
      restoreTileMap_restore]

lemma bridge_realizationMarking :
    ho (functor.map (restoreDiagonal J)) ≫ (fullMarking J).hom =
      (partialMarking J).hom ≫ ho (restoreTot J) :=
  CategoryTheory.HorizontalBar.realizationMarking_map _ _ _ _ (RestorationBars.bridge_square J)

abbrev lowerBimodule := (RestorationBars.evaluation J).bimodule lowerBimoduleLayout

abbrev upperBimoduleBarMaps := (RestorationBars.evaluation J).barMaps upperBarLayout

abbrev upperBimodule := realizeBimodule (upperBimoduleBarMaps J).act

def partialClass :
    CategoryTheory.HorizontalBar.BimoduleClass (RestorationBars.bandAlgebra J centralBand.flip)
      (RestorationBars.bandAlgebra J emptyBand) (vertexRealization J false) :=
  (ofBimodule (realizeBimodule (partialBar J))).rename (partialMarking J)

def fullClass :
    CategoryTheory.HorizontalBar.BimoduleClass (RestorationBars.bandAlgebra J emptyBand)
      (RestorationBars.bandAlgebra J emptyBand) (vertexRealization J true) :=
  (ofBimodule (realizeBimodule (fullBar J))).rename (fullMarking J)

def lowerVertexMap (i) (h : i ∈ lowerVertices) :
    DerivedHom (A (vertex i)) (lowerBimodule J).vertex :=
  RestorationBars.vertexMap J (x := lowerTile 0 0) i h

def upperVertexMap (i) (h : i ∈ upperVertices) :
    DerivedHom (A (vertex i)) (upperBimodule J).vertex :=
  RestorationBars.vertexMap J (x := upperTile 0 0 0) i h ≫
    ho (CategoryTheory.HorizontalBar.Realization.includeZero
      (CategoryTheory.HorizontalBar.Realization.row (upperBimoduleBarMaps J).act 0 0))

def includeLower : DerivedHom (lowerBimodule J).vertex (vertexRealization J false) :=
  ho ((RestorationBars.evaluation J).evaluation.run (partialComposition.split 0).includeLeft
      ((RestorationBars.evaluation J).admissible _) ≫
    CategoryTheory.HorizontalBar.Realization.includeZero (CategoryTheory.HorizontalBar.Realization.row (partialBar J) 0 0)) ≫ (partialMarking J).hom

def includeUpper : DerivedHom (upperBimodule J).vertex (vertexRealization J false) :=
  ho (functor.map ((RestorationBars.evaluation J).viaRight partialComposition
        (upperBimoduleBarMaps J))) ≫ (partialMarking J).hom

lemma partial_isComposite [CategoryTheory.HorizontalBar.HasUniversalBars] :
    CategoryTheory.HorizontalBar.IsComposite (ofBimodule (lowerBimodule J))
      (ofBimodule (upperBimodule J)) (partialClass J) (includeLower J) (includeUpper J) :=
  ((RestorationBars.evaluation J).isComposite partialComposition (upperBimoduleBarMaps J)).post _

lemma partial_vertexMap {x} (c : TileMap x (partialTile 0 0 0 0)) (i) (h : i ∈ x.vertices) :
    RestorationBars.vertexMap J i h ≫ ho ((RestorationBars.evaluation J).evaluation.run c
        ((RestorationBars.evaluation J).admissible _) ≫
      CategoryTheory.HorizontalBar.Realization.includeZero (CategoryTheory.HorizontalBar.Realization.row (partialBar J) 0 0)) ≫ (partialMarking J).hom =
        IncidenceBars.vertexMap J false ⟨i, c.vertices_mono h⟩ := by
  rw [ho_comp, assoc, partialMarking, CategoryTheory.HorizontalBar.realizationMarking_includeZero,
      ho_comp]
  change _ ≫ _ ≫ ho (evaluateIncidence J false 0) ≫ _ = _
  rw [←assoc (ho _), ←ho_comp, ←assoc]
  erw [vertexMap_incidenceMap J false 0, vertexMap_place]

lemma lower_vertexMap (i) (h : i ∈ lowerVertices) :
    lowerVertexMap J i h ≫ includeLower J = IncidenceBars.vertexMap J false
      ⟨i, lowerVertices_sub i h⟩ :=
  partial_vertexMap J (partialComposition.split 0).includeLeft i h

lemma upper_vertexMap (i) (h : i ∈ upperVertices) :
    upperVertexMap J i h ≫ includeUpper J = IncidenceBars.vertexMap J false
      ⟨i, upperVertices_sub i h⟩ := by
  rw [upperVertexMap, includeUpper, assoc, ←assoc (ho _), ←ho_comp, includeZero_map,
      TotalEvaluation.viaRight_zero]
  exact partial_vertexMap J (partialComposition.split 0).includeRight i h

lemma full_vertexMap {x} (c : TileMap x (fullTile 0 0 0 0)) (i) (h : i ∈ x.vertices) :
    RestorationBars.vertexMap J i h ≫ ho ((RestorationBars.evaluation J).evaluation.run c
        ((RestorationBars.evaluation J).admissible _) ≫
      CategoryTheory.HorizontalBar.Realization.includeZero (CategoryTheory.HorizontalBar.Realization.row (fullBar J) 0 0)) ≫ (fullMarking J).hom =
        IncidenceBars.vertexMap J true ⟨i, trivial⟩ := by
  rw [ho_comp, assoc, fullMarking, CategoryTheory.HorizontalBar.realizationMarking_includeZero,
      ho_comp]
  change _ ≫ _ ≫ ho (evaluateIncidence J true 0) ≫ _ = _
  rw [←assoc (ho _), ←ho_comp, ←assoc]
  erw [vertexMap_incidenceMap J true 0, vertexMap_place]

lemma allowed (i : Seam) : i ∈ SlotTurns.identity.allows true Set.univ :=
  ⟨trivial, by intro h; cases h⟩

variable {D F : Band} {i : Seam}

abbrev vertexClass (d : VertexPartition i D F) := d.vertexClass J (allowed i)

def vertexMarking (d : VertexPartition i D F) :
    CategoryTheory.HorizontalBar.Marking ((RestorationBars.evaluation J).bimodule
        d.bimoduleLayout).vertex (A (vertex i)) :=
  (d.vertexInclusion_weakEq _ (allowed i)).isoHo.symm ≪≫ asIso (J.label _)

lemma as_vertexClass (d : VertexPartition i D F) :
    vertexClass J d = (ofBimodule ((RestorationBars.evaluation J).bimodule d.bimoduleLayout)).rename
      (vertexMarking J d) :=
  rename_rename ..

lemma vertexMarking_inv (d : VertexPartition i D F) :
    (vertexMarking J d).inv = RestorationBars.vertexMap J (x := d.tile 0 0) i rfl :=
  rfl

lemma full_isComposite [CategoryTheory.HorizontalBar.HasUniversalBars] :
    CategoryTheory.HorizontalBar.IsComposite (vertexClass J centralPartition) (partialClass J)
      (fullClass J)
      (IncidenceBars.vertexMap J true ⟨3, trivial⟩) (ho (restoreTot J)) := by
  rw [as_vertexClass]
  refine ((RestorationBars.evaluation J).isComposite fullComposition (partialBarMaps J)).change
    _ (partialMarking J) (fullMarking J) ?_ (bridge_realizationMarking J)
  rw [←cancel_epi (vertexMarking J centralPartition).inv, Iso.inv_hom_id_assoc, vertexMarking_inv]
  exact full_vertexMap J (fullComposition.split 0).includeLeft 3 rfl

end Geometry.ExoticSphere.HorizontalDescent.RestorationBars

end

end OAI

namespace OAI

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category MonoidalCategory
open OAI.CategoryTheory.DG hiding Slot live Seam
open scoped OAI.CategoryTheory.HorizontalBar.Whiskering OAI.CategoryTheory.DG.Ho
open OAI.CategoryTheory.DG.SimplicialTotal OAI.CategoryTheory.HorizontalBar.Realization
  OAI.CategoryTheory.HorizontalBar.BimoduleClass

attribute [local irreducible] functor

local notation "O" => CategoryTheory.HorizontalBar.simplex 0

namespace CategoryTheory.HorizontalBar.Realization

open DG.SimplicialTotal.Decalage DG.SimplicialTotal.Interchange

lemma includeZero_span (X : SimplicialAlgebra) (i) (f : i ⟶ O) :
    ho ((augmentedResolution.backward X).app i) ≫ ho (X.map f ≫ includeZero X) =
      ho ((forward functor X).app i) := by
  have at_zero :
      ho ((augmentedResolution.backward X).app O) ≫ ho (includeZero X) =
        ho ((forward functor X).app O) := by
    let z : X.obj O ⟶ _ :=
      X.map (degeneracy (simplex 1)) ≫ includeZero ((decalage X).obj O)
    have left : z ≫ (augmentedResolution.backward X).app O = 𝟙 _ := by
      change (_ ≫ _) ≫ functor.map ((firstProjection X).app O) ≫ constantOut.app (X.obj O) = _
      erw [assoc, includeZero_inducedMap (X := X.obj O) ((firstProjection X).app O)]
      exact degeneracy_face X (OrdinalSum.l _ _).op
    have right : z ≫ (forward functor X).app O = includeZero X := by
      change (_ ≫ _) ≫ functor.map ((secondProjection X).app O) ≫ 𝟙 _ = _
      rw [comp_id, assoc, includeZero_map, ←assoc]
      change (X.map _ ≫ X.map _) ≫ _ = _
      rw [degeneracy_face, id_comp]
      rfl
    have iso := (calibrated.weakEq_backward X O).isIso
    have r : ho ((augmentedResolution.backward X).app O) ≫ ho z = 𝟙 _ := by
      rw [←cancel_mono (ho ((augmentedResolution.backward X).app O)),
        assoc, ←ho_comp, left, ho_id, comp_id, id_comp]
    rw [←right, ho_comp, ←assoc, r, id_comp]
  have e := (forward functor X).naturality f
  change _ = _ ≫ 𝟙 _ at e
  rw [comp_id] at e
  rw [←e, ←ho_comp, ←(augmentedResolution.backward X).naturality_assoc,
    ho_comp, ho_comp, ho_comp, at_zero]

lemma includeZero_faces (X : SimplicialAlgebra) (i) (f g : i ⟶ O) :
    ho (X.map f ≫ includeZero X) = ho (X.map g ≫ includeZero X) := by
  have := (calibrated.weakEq_backward X i).isIso
  rw [←cancel_epi (ho ((augmentedResolution.backward X).app i)), includeZero_span, includeZero_span]

end CategoryTheory.HorizontalBar.Realization

open OAI.Geometry.ExoticSphere.Incidence OAI.Geometry.ExoticSphere.BigradedTrace
  OAI.Geometry.ExoticSphere.HorizontalDescent.TileDiagram OAI.Geometry.Manifold.TorusGluing
  OAI.Geometry.ExoticSphere.SlotAction

namespace Geometry.ExoticSphere.HorizontalDescent.TileDiagram
variable {σ : Bool} {v : Set Seam} {A : VertexColor σ v →
    CategoryTheory.BigradedDG.Morita.DGAlgebra}

lemma onBand {s} {D : Band} (h : s ∈ D.slots) :
    0 < (D.only 1).width s := by rw [D.only_onBand _ h]; decide

/-- Place a single slot in a band frame. -/
def slotInclusion (J : LabeledDiagram A) (χ : SlotTurns) {D : Band} (s) (h : s ∈ D.slots) :
    DerivedHom (A .band) ((bandAlgebra J χ D).obj 1) :=
  inv (J.label _) ≫ ho ((evaluation J χ).rowInclusion _ s 0 (onBand h))

end Geometry.ExoticSphere.HorizontalDescent.TileDiagram

namespace Geometry.ExoticSphere.HorizontalDescent.RestorationBars
open SlotPartition
variable {A : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (J : LabeledDiagram A)

def turnedLeg (i : Seam) (s) (k : Incident i s) :
    DerivedHom (A .band) (A (vertex i)) :=
  J.turn (bridge i s * SlotTurns.identity.turn s) ≫ J.leg i trivial ⟨s, k⟩

def slotMap (x : Tile) (s) (k : 0 < x.width s) : DerivedHom (A .band) (tileAlgebra J x) :=
  inv (J.label _) ≫ ho ((RestorationBars.evaluation J).evaluation.rowInclusion
      ((RestorationBars.evaluation J).admissible x) s 0 k)

lemma slotMap_take {x y} (f : TileMap x y) (i) (h : i ∈ y.vertices)
    (s) (k : 0 < x.width s) (w : f.MapsToEndpoint i s 0) :
    slotMap J x s k ≫ ho ((RestorationBars.evaluation J).evaluation.run f
        ((RestorationBars.evaluation J).admissible _)) =
      turnedLeg J i s w.inc ≫ vertexMap J i h := by
  rw [turnedLeg, LabeledDiagram.turn, LabeledDiagram.leg, LabeledDiagram.run, LabeledDiagram.run,
    vertexMap]
  simp only [assoc]
  erw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
  rw [slotMap, assoc, ←ho_comp, (RestorationBars.evaluation
        J).evaluation.map_rowInclusion_at_endpoint f ((RestorationBars.evaluation J).admissible y) h
      k w, ho_comp, ho_comp]
  rfl

lemma crossSlot_take (s) (k : s ∈ crossSlots) :
    slotInclusion J .identity (D := crossBand.flip) s k ≫ (ofBimodule (upperBimodule J)).left =
      turnedLeg J (hi s) s (Or.inr rfl) ≫ upperVertexMap J (hi s) (crossSlot_hi _ k) := by
  have n := (includeBimoduleZero (upperBimoduleBarMaps J).act).legL
  change _ = ho (𝟙 _) ≫ _ at n
  rw [ho_id, id_comp] at n
  rw [left_ofBimodule, ←n, ←assoc]
  let u := (upperBarLayout.bimoduleLayout 0).left 0
  have pass := slotMap_take J (u.contractBand 1) (hi s) (crossSlot_hi _ k) s (onBand k)
    (u.side 1 k 0 (by decide))
  have e : ((upperBimoduleBarMaps J).act.obj O).legL =
      ho ((RestorationBars.evaluation J).evaluation.run (u.contractBand 1) ((RestorationBars.evaluation J).admissible _)) :=
    (RestorationBars.evaluation J).evaluation.leg u (fun _ => (RestorationBars.evaluation J).admissible _)
  rw [e, upperVertexMap, ←assoc (turnedLeg ..)]
  exact congrArg (· ≫ ho (includeZero (CategoryTheory.HorizontalBar.Realization.row
          (upperBimoduleBarMaps J).act 0 0))) pass

abbrev upperBimoduleRow :=
  CategoryTheory.HorizontalBar.Realization.row (upperBimoduleBarMaps J).act 0 0

lemma upperSlot_take (f : CategoryTheory.HorizontalBar.SimplexMap 1 0) (i) (h : i ∈ upperVertices)
    (s : Slot) (k : 0 < (upperTile 1 0 0).width s)
    (w : ((upperBarLayout.along 0 0).move f).MapsToEndpoint i s 0) :
    slotMap J _ s k ≫ ho ((upperBimoduleRow J).map f.toHom ≫ includeZero (upperBimoduleRow J)) =
      turnedLeg J i s w.inc ≫ upperVertexMap J i h := by
  rw [ho_comp, ←assoc, upperVertexMap, ←assoc (turnedLeg ..)]
  have u : (upperBimoduleRow J).map f.toHom =
      (RestorationBars.evaluation J).evaluation.run ((upperBarLayout.along 0 0).move f) ((RestorationBars.evaluation J).admissible _) :=
    (upperBimoduleBarMaps J).run_map f _ _
  erw [u, slotMap_take J _ i h s k w]

lemma upperSlot_balance (s) (k : s ∈ upperSlots) :
    turnedLeg J (lo s) s (Or.inl rfl) ≫ upperVertexMap J _ (upperSlot_lo _ k) =
      turnedLeg J (hi s) s (Or.inr rfl) ≫ upperVertexMap J _ (upperSlot_hi _ k) := by
  let u := upperBarLayout.along 0 0
  let f := (CategoryTheory.HorizontalBar.LastPreserving.contract 1).toSimplexMap
  let g : CategoryTheory.HorizontalBar.SimplexMap 1 0 := ⟨fun _ => 0, monotone_const,
    fun _ => Nat.zero_le _, fun _ _ => rfl⟩
  have l : (u.move f).MapsToEndpoint (lo s) s 0 := by
    refine Or.inl ⟨rfl, ?_⟩
    rw [(u.inducesRowMap f).onBand k]; exact Nat.zero_lt_one
  have r : (u.move g).MapsToEndpoint (hi s) s 0 := by
    refine Or.inr ⟨rfl, ?_⟩
    rw [(u.inducesRowMap g).onBand k]; exact Nat.le_refl 0

  have m : 0 < (upperTile 1 0 0).width s := by
    rw [u.onBand 1 k]; decide
  rw [←upperSlot_take J f _ _ s m l, ←upperSlot_take J g _ _ s m r, includeZero_faces _ _ _ g.toHom]

end Geometry.ExoticSphere.HorizontalDescent.RestorationBars

end

end OAI
