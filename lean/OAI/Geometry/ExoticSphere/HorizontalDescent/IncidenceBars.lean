import OAI.CategoryTheory.DG.SimplicialTotal.AlgebraRealization
import OAI.Geometry.ExoticSphere.BigradedTrace.LabeledDiagram
import OAI.Geometry.ExoticSphere.HorizontalDescent.CellInclusions
import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceTiles

/-!
The full and omitted incidence diagrams have compatible simplicial algebra maps and splitting maps.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.IncidenceBars
open _root_.CategoryTheory Category TileDiagram BigradedTrace SlotAction Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open OAI.CategoryTheory.BigradedDG.Morita (DGAlgebra)
open OAI.CategoryTheory.DG.SimplicialTotal

set_option backward.isDefEq.respectTransparency false

/-! ## The zero-simplex inclusion and its basic calculus -/

local notation "simpA" => SimplexOp ⥤ CategoryTheory.BigradedDG.Morita.DGAlgebra
local notation "K" => Functor.const SimplexOp

/-- Degeneracy inclusion. -/
noncomputable def fromZero (i : SimplexOp) : CategoryTheory.HorizontalBar.simplex 0 ⟶ i :=
  Quiver.Hom.op (SimplexCategory.const _ _ 0)

lemma fromZero_eq {i : SimplexOp} (f : CategoryTheory.HorizontalBar.simplex 0 ⟶ i) :
    fromZero i = f := by
  apply Quiver.Hom.unop_inj
  ext j
  have h : (f.unop.toOrderHom j).val < 1 := (f.unop.toOrderHom j).isLt
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)).symm

noncomputable def fromDegreeZero (X : simpA) :
    (K).obj (X.obj (CategoryTheory.HorizontalBar.simplex 0)) ⟶ X where
  app i := X.map (fromZero i)
  naturality i j f := by
    change 𝟙 _ ≫ _ = _
    rw [id_comp, ← X.map_comp, ← fromZero_eq (fromZero i ≫ f)]

lemma fromDegreeZero_natural {X Y : simpA} (f : X ⟶ Y) :
    fromDegreeZero X ≫ f = (K).map (f.app (CategoryTheory.HorizontalBar.simplex 0)) ≫
      fromDegreeZero Y := by
  ext i : 1
  exact f.naturality (fromZero i)

lemma fromDegreeZero_desc {X : simpA} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (K).obj A) :
    fromDegreeZero X ≫ f = (K).map (f.app (CategoryTheory.HorizontalBar.simplex 0)) := by
  ext i : 1
  exact (f.naturality (fromZero i)).trans (comp_id _)

lemma aug_ext {X : simpA} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra} {f g : X ⟶ (K).obj A}
    (h : f.app (CategoryTheory.HorizontalBar.simplex 0) =
        g.app (CategoryTheory.HorizontalBar.simplex 0)) : f = g := by
  ext i : 1
  let p : i ⟶ CategoryTheory.HorizontalBar.simplex 0 := Quiver.Hom.op (SimplexCategory.const _ _ 0)
  rw [← comp_id (f.app _), ← comp_id (g.app _)]
  change _ ≫ ((K).obj A).map p = _ ≫ ((K).obj A).map p
  rw [← f.naturality, ← g.naturality, h]

/-- Tip inclusion. -/
noncomputable def includeZero (X : simpA) :
    X.obj (CategoryTheory.HorizontalBar.simplex 0) ⟶ realizeAlg.obj X :=
  inv (constantAugAlg.app (X.obj (CategoryTheory.HorizontalBar.simplex 0))) ≫
    realizeAlg.map (fromDegreeZero X)

noncomputable def realizeAugmentation {X : simpA} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (K).obj A) :
    realizeAlg.obj X ⟶ A :=
  realizeAlg.map f ≫ constantAugAlg.app _

lemma constant_natural {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra} (f : A ⟶ B) :
    realizeAlg.map ((K).map f) ≫ constantAugAlg.app B =
      constantAugAlg.app A ≫ f :=
  constantAugAlg.naturality f

lemma includeZero_natural {X Y : simpA} (f : X ⟶ Y) :
    includeZero X ≫ realizeAlg.map f = f.app (CategoryTheory.HorizontalBar.simplex 0) ≫
      includeZero Y := by
  rw [includeZero, assoc, ← realizeAlg.map_comp, fromDegreeZero_natural, realizeAlg.map_comp,
      includeZero]
  rw [← cancel_epi (constantAugAlg.app _)]
  rw [IsIso.hom_inv_id_assoc, ← assoc (constantAugAlg.app _) (f.app _),
    ← constant_natural, assoc, IsIso.hom_inv_id_assoc]

lemma includeZero_realizeAugmentation {X : simpA} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (K).obj A) :
    includeZero X ≫ realizeAugmentation f = f.app (CategoryTheory.HorizontalBar.simplex 0) := by
  rw [includeZero, assoc, realizeAugmentation, ← assoc (realizeAlg.map (fromDegreeZero _)),
      ← realizeAlg.map_comp, fromDegreeZero_desc]
  erw [constant_natural (B := A) (f.app (CategoryTheory.HorizontalBar.simplex 0)),
      IsIso.inv_hom_id_assoc]

lemma realizeAugmentation_square {X Y : simpA} (p : X ⟶ Y)
    {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (K).obj A) (g : Y ⟶ (K).obj B) (q : A ⟶ B)
    (e : p.app (CategoryTheory.HorizontalBar.simplex 0) ≫
        g.app (CategoryTheory.HorizontalBar.simplex 0) =
        f.app (CategoryTheory.HorizontalBar.simplex 0) ≫ q) :
    realizeAlg.map p ≫ realizeAugmentation g = realizeAugmentation f ≫ q := by
  have h : p ≫ g = f ≫ (K).map q := aug_ext e
  rw [realizeAugmentation, ← assoc, ← realizeAlg.map_comp, h, realizeAlg.map_comp, assoc,
      constant_natural, realizeAugmentation, assoc]

lemma realizeAugmentation_weakEq {X : simpA} {A : CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ (K).obj A) (h : DeformationRetract f) :
    OAI.CategoryTheory.DG.WeakEq (realizeAugmentation f) :=
  (weakEq_realizeAlg_of_deformationRetract h).comp (WeakEq.iso _)

variable {A B : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra}
variable (J : LabeledDiagram A) {x y z : Tile} {m n : ℕ}

noncomputable abbrev evaluation : Evaluation where
  sign := true
  vertices := Set.univ
  slotTurns := .identity
  diagram := J.diagram
  segal := J.segal

noncomputable abbrev admissible (x : Tile) : (evaluation J).Admissible x :=
  admissible_signed _ _

noncomputable abbrev tileContext (x : Tile) : ContextPresentation SignedColor :=
  x.context true (Set.subset_univ _)

noncomputable abbrev evalOn (x : Tile) : DGAlgebra :=
  (evaluation J).panelValue x (admissible J x)

noncomputable abbrev act (f : TileMap x y) : evalOn J x ⟶ evalOn J y :=
  (evaluation J).run f (admissible J _)

lemma act_id (x : Tile) :
    act J (.id x) = 𝟙 _ :=
  (evaluation J).run_id _

lemma act_seq (f : TileMap x y) (g : TileMap y z) :
    act J f ≫ act J g = act J (f.seq g) :=
  (evaluation J).run_seq ..

variable (b : Bool)

noncomputable def vertexBar : SimplexOp ⥤ DGAlgebra :=
  CategoryTheory.HorizontalBar.simplicialObj (fun n => evalOn J (vertexTile b n))
    (fun f => act J (vertexTileMap b f))
    (fun n => by rw [vertexTileMap_id, act_id])
    (fun f g => by rw [act_seq, vertexTileMap_seq])

lemma vertexBar_map (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (vertexBar J b).map f.toHom = act J (vertexTileMap b f) :=
  CategoryTheory.HorizontalBar.simplicialObj_map_toHom ..

noncomputable def restoreVertexBar : vertexBar J false ⟶ vertexBar J true :=
  CategoryTheory.HorizontalBar.simplicialMap
  (X := vertexBar J false) (Y := vertexBar J true)
  (fun n => act J (restore n)) (fun f => by
    rw [vertexBar_map, vertexBar_map, act_seq, act_seq, vertexTileMap_restore])

noncomputable def vertexEntry (i : SlotAction.live b) (n : ℕ) :
    J.diagram.obj ctx⟦vertex i.val⟧ ⟶ evalOn J (vertexTile b n) :=
  (evaluation J).vertexInclusion (admissible J (vertexTile b n)) i.property

lemma vertexEntry_map (i : SlotAction.live b) {u v : SimplexOp} (f : u ⟶ v) :
    vertexEntry J b i u.unop.len ≫ (vertexBar J b).map f =
      vertexEntry J b i v.unop.len :=
  (evaluation J).vertexInclusion_run (vertexTileMap b
      (CategoryTheory.HorizontalBar.SimplexMap.ofToHom f)) (admissible J _) i.property

noncomputable abbrev vertexRealization := realizeAlg.obj (vertexBar J b)

noncomputable def restoreTot : vertexRealization J false ⟶ vertexRealization J true :=
  realizeAlg.map (restoreVertexBar J)

/-- Place a vertex via its label. -/
noncomputable def vertexMap (i : SlotAction.live b) :
    OAI.CategoryTheory.DG.DerivedHom (A (vertex i)) (vertexRealization J b) :=
  inv (J.label (vertex i)) ≫ ho (vertexEntry J b i 0 ≫ includeZero (vertexBar J b))

noncomputable def boundaryBar : SimplexOp ⥤ DGAlgebra :=
  CategoryTheory.HorizontalBar.simplicialObj (fun n => evalOn J (boundaryTile b n))
    (fun f => act J (boundaryTileMap b (adjoinEndpoints f)))
    (fun n => by rw [adjoinEndpoints_id, boundaryTileMap_id, act_id])
    (fun f g => by rw [act_seq, boundaryTileMap_seq, adjoinEndpoints_seq])

lemma boundaryBar_map (f : CategoryTheory.HorizontalBar.SimplexMap n m) :
    (boundaryBar J b).map f.toHom = act J (boundaryTileMap b (adjoinEndpoints f)) :=
  CategoryTheory.HorizontalBar.simplicialObj_map_toHom ..

noncomputable def incidenceMap : boundaryBar J b ⟶ vertexBar J b :=
  CategoryTheory.HorizontalBar.simplicialMap (X := boundaryBar J b) (Y := vertexBar J b)
    (fun n => act J (incidenceTileMap b n)) (fun f => by
    rw [vertexBar_map, boundaryBar_map, act_seq, act_seq, incidenceTileMap_seq])

/-- Resolution square. -/
lemma includeZero_incidenceMap :
    includeZero (boundaryBar J b) ≫ realizeAlg.map (incidenceMap J b) =
      act J (incidenceTileMap b 0) ≫ includeZero (vertexBar J b) :=
  includeZero_natural (incidenceMap J b)

noncomputable def augmentation : boundaryBar J b ⟶ (K).obj (evalOn J slotTile) :=
  CategoryTheory.HorizontalBar.simplicialMap (X := boundaryBar J b)
    (Y := (K).obj (evalOn J slotTile))
    (fun n => act J (mergeBoundary b n)) (fun f => by
      rw [boundaryBar_map, act_seq]
      exact (congrArg (act J) (slotTile_unique ..)).trans (comp_id _).symm)

noncomputable def sectionMap : (K).obj (evalOn J slotTile) ⟶ boundaryBar J b :=
  CategoryTheory.HorizontalBar.simplicialMap (X := (K).obj (evalOn J slotTile))
    (Y := boundaryBar J b)
    (fun n => act J (includeSlot b n)) (fun f => by
      rw [boundaryBar_map, act_seq, includeSlot_seq]
      exact id_comp _)

lemma sectionMap_augmentation : sectionMap J b ≫ augmentation J b = 𝟙 _ := by
  ext i : 1
  change act J (includeSlot b _) ≫ act J (mergeBoundary _ _) = 𝟙 _
  rw [act_seq]
  exact (congrArg (act J) (slotTile_unique _ (.id _))).trans (act_id J slotTile)

noncomputable def contraction : IntervalHomotopy (boundaryBar J b) (boundaryBar J b) where
  atTime t := act J (homotopyMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom t.op))
  nat g t := by
    change act J (homotopyMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom t.op)) ≫
      act J (boundaryTileMap b (adjoinEndpoints (CategoryTheory.HorizontalBar.SimplexMap.ofToHom
            g.op))) =
      act J (boundaryTileMap b (adjoinEndpoints (CategoryTheory.HorizontalBar.SimplexMap.ofToHom g.op))) ≫
        act J (homotopyMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (g ≫ t).op))
    rw [op_comp, CategoryTheory.HorizontalBar.SimplexMap.of_comp, act_seq, act_seq, homotopyMap_seq]

lemma augmentation_fold : DeformationRetract (augmentation J b) := by
  refine ⟨sectionMap J b, sectionMap_augmentation .., contraction J b, 1, 0, ?_, ?_⟩
  · ext i : 1
    change act J (homotopyMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom
          (constantEndpoint i.unop 1).op)) =
      act J (mergeBoundary b i.unop.len) ≫ act J (includeSlot b i.unop.len)
    rw [homotopyMap_one _ _ (fun _ => rfl), act_seq]
  · ext i : 1
    change act J (homotopyMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom
          (constantEndpoint i.unop 0).op)) = 𝟙 _
    rw [homotopyMap_zero _ _ (fun _ => rfl), act_id]

noncomputable abbrev realizedAugmentation : realizeAlg.obj (boundaryBar J b) ⟶ evalOn J slotTile :=
  realizeAugmentation (augmentation J b)

lemma realizedAugmentation_weakEq : OAI.CategoryTheory.DG.WeakEq (realizedAugmentation J b) :=
  realizeAugmentation_weakEq _ (augmentation_fold ..)

lemma realizedAugmentation_includeZero :
    includeZero (boundaryBar J b) ≫ realizedAugmentation J b = act J (mergeBoundary b 0) :=
  includeZero_realizeAugmentation (augmentation J b)

variable {J} {J' : LabeledDiagram B} (k : DiagramMap J J')

noncomputable abbrev shift (x : Tile) : evalOn J x ⟶ evalOn J' x :=
  k.f.app (tileContext x).ctx

lemma shift_act (f : TileMap x y) :
    act J f ≫ shift k y =
      shift k x ≫ act J' f :=
  k.f.natural _

lemma shift_vertexEntry (i : SlotAction.live b) (n) :
    vertexEntry J b i n ≫ shift k (vertexTile b n) =
      k.f.app _ ≫ vertexEntry J' b i n :=
  k.f.natural _

noncomputable def shiftVertexBar : vertexBar J b ⟶ vertexBar J' b where
  app i := shift k (vertexTile b i.unop.len)
  naturality _ _ f := shift_act k (vertexTileMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom f))

noncomputable def shiftBoundaryBar : boundaryBar J b ⟶ boundaryBar J' b where
  app i := shift k (boundaryTile b i.unop.len)
  naturality _ _ f := shift_act k (boundaryTileMap b (adjoinEndpoints (CategoryTheory.HorizontalBar.SimplexMap.ofToHom f)))

lemma shift_incidenceMap :
    incidenceMap J b ≫ shiftVertexBar b k =
      shiftBoundaryBar b k ≫ incidenceMap J' b := by
  ext i : 1
  exact shift_act k (incidenceTileMap b i.unop.len)

lemma shift_restoreVertexBar :
    restoreVertexBar J ≫ shiftVertexBar true k =
      shiftVertexBar false k ≫ restoreVertexBar J' := by
  ext i : 1
  exact shift_act k (restore i.unop.len)

lemma shift_realizedAugmentation :
    realizedAugmentation J b ≫ shift k slotTile =
      realizeAlg.map (shiftBoundaryBar b k) ≫ realizedAugmentation J' b :=
  (realizeAugmentation_square _ (augmentation J b) (augmentation J' b) _
    (shift_act k (mergeBoundary b 0)).symm).symm

noncomputable def shiftTot : vertexRealization J b ⟶ vertexRealization J' b :=
  realizeAlg.map (shiftVertexBar b k)

lemma shift_restoreTot :
    restoreTot J ≫ shiftTot true k =
      shiftTot false k ≫ restoreTot J' := by
  unfold restoreTot shiftTot
  rw [← Functor.map_comp, ← Functor.map_comp, shift_restoreVertexBar]

lemma shift_vertexMap (i : SlotAction.live b) :
    vertexMap J b i ≫ ho (shiftTot b k) =
      k.run (vertex i) ≫ vertexMap J' b i := by
  rw [vertexMap, assoc, ← ho_comp, assoc, shiftTot, includeZero_natural,
      ← assoc (vertexEntry J _ _ _)]
  rw [show (shiftVertexBar b k).app (CategoryTheory.HorizontalBar.simplex 0) =
      shift k (vertexTile b 0) from rfl,
      shift_vertexEntry, assoc, ho_comp, DiagramMap.run, vertexMap, assoc, assoc,
      IsIso.hom_inv_id_assoc]

noncomputable abbrev contextMap (f : TileMap x y) :
    (tileContext x).toInputs ⟶ (tileContext y).toInputs :=
  f.contextMap (.same (admissible_signed .identity y))

lemma contextMap_seq (f : TileMap x y) (g : TileMap y z) :
    contextMap f ≫ contextMap g = contextMap (f.seq g) :=
  f.contextMap_seq _ g _

lemma right_chop (n) :
    TileSplit false (vertexTile b n) (vertexTile b 0) (middleTile b n) where
  vertices := Set.union_empty _
  disj := disjoint_bot_right
  width s := by rw [vertexTile_zero, zero_add]; rfl

noncomputable def splitVertexBar (n) :
    CategoryTheory.HorizontalBar.ContextPartition (tileContext (vertexTile b n))
      (tileContext (vertexTile b 0)) (tileContext (middleTile b n)) :=
  (right_chop b n).contextPartition true _

lemma splitVertexBar_left (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) :
    contextMap (vertexTileMap b f) = (splitVertexBar b n).left.insert := by
  rw [TileMap.unique (vertexTile_zero b) (vertexTileMap b f) (right_chop b n).includeLeft]
  exact (right_chop b n).contextMap_includeLeft (admissible_signed .identity _)

lemma splitVertexBar_right (n) :
    contextMap (middleTileRight b n) = (splitVertexBar b n).right.insert := by
  have : middleTileRight b n = (right_chop b n).includeRight := by
    apply TileMap.ext; intro s
    simp only [middleTileRight, TileSplit.includeRight, TileSplit.includeLeft, vertexTile_zero,
        offset_zero, RowMap.restrictInterval_zero]
  rw [this]
  exact (right_chop b n).contextMap_includeRight (admissible_signed .identity _)

noncomputable def middleEmbedding (n) : TileEmbedding (middleTile b n) (boundaryTile b n) where
  start _ := 1
  contained := le_rfl
  fitsWidth s := middleWidth_lt_boundaryWidth b n s

noncomputable def ends (n) : Cell (boundaryTile b 0) → Cell (boundaryTile b n)
  | .row s j hj => .row s (slide n j) (slide_lt n hj)
  | .site _ h => False.elim h

noncomputable def splitBoundaryBar (n) :
    CategoryTheory.HorizontalBar.ContextPartition (tileContext (boundaryTile b n))
      (tileContext (boundaryTile b 0)) (tileContext (middleTile b n)) where
  left := {
    atCell := IncidenceBars.ends b n
    injective := by
      intro i j
      cases i with
      | site _ h => cases h
      | row _ v _ =>
        cases j with
        | site _ h => cases h
        | row _ w _ =>
          intro e
          obtain ⟨rfl, h⟩ := Cell.row.inj e
          cases slide_inj n h
          rfl
    preservesColor := by
      intro i
      cases i with
      | site _ h => cases h
      | row => rfl
  }
  right := (middleEmbedding b n).contextEmbedding true _
  covers := by
    change Set.range (middleEmbedding b n).cell = (Set.range (IncidenceBars.ends b n))ᶜ
    ext i
    cases i with
    | site _ h => cases h
    | row s j hj =>
      rw [TileEmbedding.row]
      simp only [middleEmbedding]
      rw [← not_iff_not, ← slide_or_middle b n s j hj,
          Set.mem_compl_iff, not_not]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨.row s k hk, rfl⟩
      · rintro ⟨i, e⟩
        cases i with
        | site _ h => cases h
        | row t k hk =>
          obtain ⟨rfl, h⟩ := Cell.row.inj e
          exact ⟨k, hk, h⟩

lemma splitBoundaryBar_left (f : CategoryTheory.HorizontalBar.SimplexMap 0 n) :
    contextMap (boundaryTileMap b (adjoinEndpoints f)) = (splitBoundaryBar b n).left.insert := by
  refine TileMap.contextMap_insert _ (admissible_signed .identity _) _ ?_ ?_ ?_
  · intro s
    simp only [boundaryTileMap, boundaryTile]
    split
    · exact ⟨orientedCut_activeMap_first .., orientedCut_activeMap_last ..⟩
    · exact ⟨rfl, rfl⟩
  · intro i h; cases h
  · intro s j hj
    exact ⟨_, slide_lt n hj, rfl, boundaryTileMap_slide b f s j hj⟩

lemma splitBoundaryBar_right (n) :
    contextMap (middleTileLeft b n) = (splitBoundaryBar b n).right.insert := by
  refine TileMap.contextMap_insert _ (admissible_signed .identity _) _ ?_ ?_ ?_
  · intro s
    have := middleWidth_lt_boundaryWidth b n s
    simp only [middleTileLeft, RowMap.restrictInterval]
    omega
  · intro i h; cases h
  · intro s j hj
    refine ⟨_, (middleEmbedding b n).fitsWidth_lt hj, rfl, ?_⟩
    simp only [middleTileLeft, middleEmbedding, RowMap.restrictInterval]
    omega

open MonoidalCategory

variable (J)

noncomputable def splitMapVertexBar (n) :
    evalOn J (vertexTile b n) ⟶ evalOn J (vertexTile b 0) ⊗ evalOn J (middleTile b n) :=
  (splitVertexBar b n).splitMap J.diagram

noncomputable def splitMapBoundaryBar (n) :
    evalOn J (boundaryTile b n) ⟶ evalOn J (boundaryTile b 0) ⊗ evalOn J (middleTile b n) :=
  (splitBoundaryBar b n).splitMap J.diagram

lemma splitMapVertexBar_weakEq (n) : WeakEq (splitMapVertexBar J b n) :=
  (splitVertexBar b n).weakEq J.diagram J.segal

lemma splitMapBoundaryBar_weakEq (n) : WeakEq (splitMapBoundaryBar J b n) :=
  (splitBoundaryBar b n).weakEq J.diagram J.segal

noncomputable def middleUnit (n) :
    𝟙_ CategoryTheory.BigradedDG.Morita.DGAlgebra ⟶ evalOn J (middleTile b n) :=
  CategoryTheory.HorizontalBar.contextUnit J.diagram (tileContext (middleTile b n))

lemma fromDegreeZero_splitMapVertexBar (n) :
    (fromDegreeZero (vertexBar J b)).app (CategoryTheory.HorizontalBar.simplex n) ≫
      splitMapVertexBar J b n =
      (ρ_ _).inv ≫ _ ◁ middleUnit J b n := by
  have e :
      (fromDegreeZero (vertexBar J b)).app (CategoryTheory.HorizontalBar.simplex n) =
        (splitVertexBar b n).left.send J.diagram :=
    J.diagram.totalMap_congr _ _ (TileMap.total _ (.same (admissible_signed .identity _))) (CategoryTheory.HorizontalBar.ContextEmbedding.total _)
      (splitVertexBar_left b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (fromZero (CategoryTheory.HorizontalBar.simplex n))))
  rw [e]
  exact (splitVertexBar b n).send_left J.diagram

lemma fromDegreeZero_splitMapBoundaryBar (n) :
    (fromDegreeZero (boundaryBar J b)).app (CategoryTheory.HorizontalBar.simplex n) ≫
      splitMapBoundaryBar J b n =
      (ρ_ _).inv ≫ _ ◁ middleUnit J b n := by
  have e :
      (fromDegreeZero (boundaryBar J b)).app (CategoryTheory.HorizontalBar.simplex n) =
        (splitBoundaryBar b n).left.send J.diagram :=
    J.diagram.totalMap_congr _ _ (TileMap.total _ (.same (admissible_signed .identity _))) (CategoryTheory.HorizontalBar.ContextEmbedding.total _)
      (splitBoundaryBar_left b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom (fromZero (CategoryTheory.HorizontalBar.simplex n))))
  rw [e]
  exact (splitBoundaryBar b n).send_left J.diagram

lemma incidenceMap_splitMap (n) :
    act J (incidenceTileMap b n) ≫ splitMapVertexBar J b n =
      splitMapBoundaryBar J b n ≫ (act J (incidenceTileMap b 0) ▷ _) := by
  have left :
      (splitBoundaryBar b n).left.insert ≫ contextMap (incidenceTileMap b n) =
        contextMap (incidenceTileMap b 0) ≫ (splitVertexBar b n).left.insert := by
    let p :=
      CategoryTheory.HorizontalBar.SimplexMap.ofToHom
        (fromZero (CategoryTheory.HorizontalBar.simplex n))
    rw [← splitBoundaryBar_left b p, ← splitVertexBar_left b p, contextMap_seq, contextMap_seq,
        incidenceTileMap_seq]
  have right :
      (splitBoundaryBar b n).right.insert ≫ contextMap (incidenceTileMap b n) =
        𝟙 _ ≫ (splitVertexBar b n).right.insert := by
    rw [← splitBoundaryBar_right, ← splitVertexBar_right, id_comp, contextMap_seq,
        middleTile_incidenceTileMap]
  have t := (splitBoundaryBar b n).natural J.diagram (splitVertexBar b n)
    ((incidenceTileMap b n).total (.same (admissible_signed .identity _)))
    ((incidenceTileMap b 0).total (.same (admissible_signed .identity _))) (.id _) left right
  rw [J.diagram.totalMap_id, tensorHom_id] at t
  exact t

end HorizontalDescent.IncidenceBars

end

end OAI.Geometry.ExoticSphere
