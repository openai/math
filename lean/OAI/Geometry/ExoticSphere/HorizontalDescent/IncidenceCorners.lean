import OAI.CategoryTheory.DG.DerivedBimodule.TensorBaseChange
import OAI.Geometry.ExoticSphere.HorizontalDescent.IncidenceBars
import OAI.Geometry.ExoticSphere.SlotAction.AlgebraAction

/-!
The two coordinate descriptions of the incidence square agree on the corner algebras and their
marked maps.
-/

/-! ## Corners in two coordinate systems -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

namespace HorizontalDescent.IncidenceBars
open _root_.CategoryTheory Category TileDiagram BigradedTrace SlotAction Incidence
open OAI.CategoryTheory.DG hiding HasSlots.Slot live
open Manifold.TorusGluing SlotAction.GluingSquare

set_option backward.isDefEq.respectTransparency false

namespace CornerComparison

variable (b : Bool)

/-- Cell exhibiting each vertex. -/
noncomputable def vertexEmbedding :
    CategoryTheory.HorizontalBar.ContextEmbedding (Vertices b) (tileContext (vertexTile b 0)) where
  atCell i := .site i.val i.property
  injective := fun _ _ h => Subtype.ext (Cell.site.inj h)
  preservesColor _ := rfl

lemma vertexEmbedding_surj : Function.Surjective (vertexEmbedding b).atCell := by
  rintro (⟨i,h⟩|⟨_,_,h⟩)
  · exact ⟨⟨i, h⟩, rfl⟩
  · rw [vertexTile_zero] at h
    omega

noncomputable def slotEmbedding :
    CategoryTheory.HorizontalBar.ContextEmbedding Bands (tileContext slotTile) where
  atCell s := .row s 0 (show 0 < 1 from Nat.zero_lt_one)
  injective := fun _ _ h => (Cell.row.inj h).1
  preservesColor _ := rfl

lemma slotEmbedding_surj : Function.Surjective slotEmbedding.atCell := by
  rintro (⟨_,h⟩|⟨s,n,h⟩)
  · cases h
  · change n < 1 at h
    have : n = 0 := by omega
    subst n
    exact ⟨s, rfl⟩

lemma wide₀ (s) : 0 < (boundaryTile b 0).width s := by
  dsimp [boundaryTile]
  split <;> omega

lemma wide₁ (s) (h : hi s ∈ SlotAction.live b) :
    (boundaryTile b 0).width s = 2 := by simp [boundaryTile,h]

lemma wide_top (s) (h : hi s ∈ SlotAction.live b) :
    1 < (boundaryTile b 0).width s := by
  rw [wide₁ b s h]
  decide

variable {b}

noncomputable def armIndex (p : SlotAction.Incidence b) : ℕ :=
  if lo p.s = p.i.val then 0 else 1

lemma armIndex_lt (p : SlotAction.Incidence b) :
    armIndex p < (boundaryTile b 0).width p.s := by
  unfold armIndex
  split
  · exact wide₀ ..
  · next e =>
    exact wide_top _ _ (by rw [p.touch.resolve_left e]; exact p.i.property)

noncomputable def armEmbedding (b) :
    CategoryTheory.HorizontalBar.ContextEmbedding (Incidences b)
      (tileContext (boundaryTile b 0)) where
  atCell p := .row p.s (armIndex p) (armIndex_lt p)
  preservesColor _ := rfl
  injective := by
    intro p q e
    obtain ⟨s, f⟩ := Cell.row.inj e
    have vp := p.touch
    have vq := q.touch
    refine Incidence.ext (Subtype.ext ?_) s
    unfold armIndex at f
    rcases vp with hp|hp
    · rw [ite_eq_left hp] at f
      split at f
      · next h => rw [← hp, ← h, s]
      · contradiction
    · rw [ite_eq_right (by rw [← hp]; exact (lo_lt _).ne)] at f
      split at f
      · contradiction
      · next h => rw [← hp, ← (vq.resolve_left h), s]

variable (b)

lemma armEmbedding_low (s : Slot) :
    (armEmbedding b).atCell (Incidence.low b s) = .row s 0 (wide₀ b s) := by
  simp [armEmbedding, armIndex, Incidence.low, lower]

lemma armEmbedding_high (s : Slot) (h) :
    (armEmbedding b).atCell (Incidence.high b s h) = .row s 1 (wide_top b s h) := by
  simp [armEmbedding, armIndex, Incidence.high, upper, (lo_lt s).ne]

lemma armEmbedding_surj : Function.Surjective (armEmbedding b).atCell := by
  rintro (⟨_,h⟩|⟨s,n,h⟩)
  · cases h
  · by_cases h0 : n = 0
    · subst n; exact ⟨_, armEmbedding_low b s⟩
    simp only [boundaryTile] at h
    split at h
    · next f =>
      have : n = 1 := by omega
      subst n
      exact ⟨_, armEmbedding_high b s f⟩
    · omega

/-! ## Reflection at the high outlets -/

noncomputable def armTerm (p : SlotAction.Incidence b) :
    VertexOperation (Incidences b).color .band where
  vertexInput := none
  bandWord s := if s = 0 then [(p, bridge p.i.val p.s)] else []
  core := by simp
  band := by
    intro s i t
    split
    · next h => exact fun _ => ⟨rfl, h, by simp⟩
    · simp
  nodup _ := by split <;> simp [LinearWord]
  unique := by
    intro s t
    split <;> split <;> simp_all

lemma armTerm_used (p q : SlotAction.Incidence b) : p ∈ (armTerm b q).used ↔ p = q := by
  constructor
  · rintro (h|⟨s,t,h⟩)
    · cases h
    · simp only [armTerm] at h
      split at h
      · exact (Prod.mk.inj (List.mem_singleton.mp h)).1
      · cases h
  · rintro rfl
    exact .inr ⟨0, _, List.mem_singleton.mpr rfl⟩

noncomputable def turnMap : (Incidences b).toInputs ⟶ (Incidences b).toInputs where
  term := armTerm b
  disjointInputs := fun _ _ _ h k =>
    ((armTerm_used b ..).mp h).symm.trans ((armTerm_used b ..).mp k)

lemma total_turnMap : Inputs.Total (turnMap b) :=
  fun i => ⟨i, (armTerm_used b ..).mpr rfl⟩

lemma turnMap_sq : turnMap b ≫ turnMap b = 𝟙 _ := by
  refine Inputs.hom_ext fun p => VertexOperation.ext ?_ (funext fun s => ?_)
  · exact (VertexOperation.vertexInput_none _ rfl).trans
      (VertexOperation.vertexInput_none _ rfl).symm
  · rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub_P (e := rfl)]
    change relabel (if s = 0 then [(p, bridge p.i.val p.s)] else [])
      (fun q => [(q, bridge q.i.val q.s)]) =
        (VertexOperation.var (Incidences b).color p).bandWord s
    rw [VertexOperation.bandWord_var]
    simp
    split <;> simp [bridge_square]

lemma turned_leaf (p : SlotAction.Incidence b) :
    (((armEmbedding b).select ≫ turnMap b).term p).bandWord 0 =
      [((armEmbedding b).atCell p, bridge p.i.val p.s)] := by
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_select_comp]
  rfl

/-! ## West boundary after rename -/

lemma leg_incidenceTileMap (i : SlotAction.live b) (s : Slot) :
    (incidenceTileMap b 0).leg .identity i s =
      relabel (incidenceWord b i s)
        (fun p => [((armEmbedding b).atCell p, bridge p.i.val p.s)]) := by
  unfold incidenceWord
  split
  · next h =>
    rw [relabel_cons, relabel_nil, List.append_nil, twist_one]
    rcases h with l|r
    · have : i = lower b s := Subtype.ext l.symm
      subst i
      rw [TileMap.leg_low]
      change (boundaryTile b 0).rowWord .identity s 0 (RowMap.truncateRow _ 0 + 1) =
        [((armEmbedding b).atCell (Incidence.low b s), bridge (lo s) s)]
      rw [RowMap.truncateRow, Nat.min_eq_right (Nat.zero_le _), Tile.rowWord_unit (wide₀ b s),
          armEmbedding_low, bridge_low]
      rfl
    · have j : hi s ∈ SlotAction.live b := by rw [r]; exact i.property
      have : i = upper b s j := Subtype.ext r.symm
      subst i
      rw [TileMap.leg_high]
      rw [vertexTile_zero, wide₁ b s j]
      change twist (mirror s) ((boundaryTile b 0).rowWord .identity s (RowMap.truncateRow _ 0 +
            1) 2) =
        [((armEmbedding b).atCell (Incidence.high b s j), bridge (hi s) s)]
      rw [RowMap.truncateRow, Nat.min_eq_right (Nat.zero_le _),
          Tile.rowWord_unit (wide_top b s j), twist_singleton, armEmbedding_high, bridge_high]
      change [(_, mirror s * 1)] = _
      rw [TorusMatrix.right_one]
  · next h =>
    rw [relabel_nil, TileMap.leg, ite_eq_right (h <| Or.inl ·), ite_eq_right (h <| Or.inr ·)]

lemma inLeft_eq :
    contextMap (incidenceTileMap b 0) ≫ (vertexEmbedding b).select =
      ((armEmbedding b).select ≫ turnMap b) ≫ vertexSide b := by
  apply Inputs.hom_ext
  intro i
  change SlotAction.live b at i
  refine VertexOperation.ext ?_ (funext fun s => ?_)
  · rw [CategoryTheory.HorizontalBar.ContextEmbedding.root_comp_select]
    change (boundaryTile b 0).root i = none
    rw [Tile.root, dite_eq_right (by simp [boundaryTile])]
  · rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_select]
    change (incidenceTileMap b 0).leg .identity i s =
      relabel (incidenceWord b i s)
        (fun p => ((((armEmbedding b).select ≫ turnMap b).term p).bandWord 0))
    rw [leg_incidenceTileMap, show
      (fun p => ((((armEmbedding b).select ≫ turnMap b).term p).bandWord 0)) =
        (fun p => [((armEmbedding b).atCell p, bridge p.i.val p.s)]) from
      funext (turned_leaf b)]

lemma read_row (s : Slot) :
    (boundaryTile b 0).rowWord .identity s 0 ((boundaryTile b 0).width s) =
      relabel (incidentPair b s)
        (fun p => [((armEmbedding b).atCell p, bridge p.i.val p.s)]) := by
  rw [incidentPair, relabel_cons, twist_one, armEmbedding_low]
  rw [show bridge (Incidence.low b s).i.val (Incidence.low b s).s = 1 from bridge_low s]
  split
  · next h =>

    conv => lhs; rw [wide₁ b s h]
    rw [Tile.rowWord_succ (Nat.zero_le _) (wide_top b s h), Tile.rowWord_unit (wide₀ b s)]
    rw [relabel_cons, relabel_nil, List.append_nil, twist_singleton, armEmbedding_high]
    rw [show bridge (Incidence.high b s h).i.val (Incidence.high b s h).s =
        mirror s from bridge_high s,
        mirror_square]
    rfl
  · next h =>
    have a : (boundaryTile b 0).width s = 1 := by simp [boundaryTile,h]
    conv => lhs; rw [a]
    rw [Tile.rowWord_unit (wide₀ b s)]
    rfl

lemma north_eq :
    contextMap (mergeBoundary b 0) ≫ slotEmbedding.select =
      ((armEmbedding b).select ≫ turnMap b) ≫ slotSide b := by
  refine Inputs.hom_ext fun s => VertexOperation.ext
    ((VertexOperation.vertexInput_none _ rfl).trans (VertexOperation.vertexInput_none _ rfl).symm) (funext fun t => ?_)
  rw [CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_select]
  change (if t = 0 then (mergeBoundary b 0).rowWord .identity .identity s 0 else []) =
    relabel (if t = 0 then incidentPair b s else [])
      (fun p => ((((armEmbedding b).select ≫ turnMap b).term p).bandWord 0))
  split
  · have r := (mergeBoundary b 0).admissible s
    rw [TileMap.rowWord, r.start (by simp [slotTile])]
    rw [show (mergeBoundary b 0).rowMap s (0+1) = (boundaryTile b 0).width s from
        r.finish (by simp [slotTile])]
    rw [show SlotTurns.identity.turn s = 1 from rfl, twist_one, read_row]
    rw [show
      (fun p => ((((armEmbedding b).select ≫ turnMap b).term p).bandWord 0)) =
        (fun p => [((armEmbedding b).atCell p, bridge p.i.val p.s)]) from
      funext (turned_leaf b)]
  · rfl

variable {M : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (J : LabeledDiagram M)

lemma total_select {x y : ContextPresentation SignedColor}
    (p : CategoryTheory.HorizontalBar.ContextEmbedding x y)
    (hp : Function.Surjective p.atCell) : Inputs.Total p.select :=
  Inputs.total_pick _ _ _ hp

lemma select_iso {x y : ContextPresentation SignedColor}
    (p : CategoryTheory.HorizontalBar.ContextEmbedding x y)
    (hp : Function.Surjective p.atCell) :
    IsIso (J.diagram.totalMap y x (total_select p hp)) := by
  refine ⟨p.send J.diagram, ?_, ?_⟩
  · rw [CategoryTheory.HorizontalBar.ContextEmbedding.send, J.diagram.totalMap_comp,
        ← J.diagram.totalMap_id]
    exact J.diagram.totalMap_congr _ _ _ _ (p.insert_of_surj hp)
  · rw [CategoryTheory.HorizontalBar.ContextEmbedding.send, J.diagram.totalMap_comp,
        ← J.diagram.totalMap_id]
    exact J.diagram.totalMap_congr _ _ _ _ p.insert_select

lemma total_jointCorner :
    Inputs.Total ((armEmbedding b).select ≫ turnMap b) :=
  (total_select _ (armEmbedding_surj b)).comp (total_turnMap b)

lemma turnMap_iso :
    IsIso (J.diagram.totalMap (Incidences b) (Incidences b) (total_turnMap b)) := by
  refine ⟨J.diagram.totalMap _ _ (total_turnMap b), ?_, ?_⟩ <;>
    rw [J.diagram.totalMap_comp, ← J.diagram.totalMap_id] <;>
    exact J.diagram.totalMap_congr _ _ _ _ (turnMap_sq b)

noncomputable def nw :
    evalOn J (boundaryTile b 0) ⟶ J.diagram.obj (Incidences b).ctx :=
  J.diagram.totalMap (tileContext (boundaryTile b 0)) (Incidences b) (total_jointCorner b)

lemma nw_iso : IsIso (nw b J) := by
  have _ := turnMap_iso b J
  have _ := select_iso J (armEmbedding b) (armEmbedding_surj b)
  have e : nw b J =
      J.diagram.totalMap _ _ (total_select _ (armEmbedding_surj b)) ≫ J.diagram.totalMap _ _ (total_turnMap b) :=
    (J.diagram.totalMap_comp (tileContext (boundaryTile b 0)) (Incidences b) (Incidences b) _ _).symm
  rw [e]
  exact IsIso.comp_isIso

lemma total_vertexEmbedding : Inputs.Total (vertexEmbedding b).select :=
  total_select _ (vertexEmbedding_surj b)

noncomputable def sw :
    evalOn J (vertexTile b 0) ⟶ J.diagram.obj (Vertices b).ctx :=
  J.diagram.totalMap (tileContext (vertexTile b 0)) (Vertices b) (total_vertexEmbedding b)

lemma sw_iso : IsIso (sw b J) :=
  select_iso J _ (vertexEmbedding_surj b)

noncomputable def neMap :
    evalOn J slotTile ⟶ J.diagram.obj Bands.ctx :=
  J.diagram.totalMap (tileContext slotTile) Bands (total_select _ slotEmbedding_surj)

lemma ne_iso : IsIso (neMap J) :=
  select_iso J _ slotEmbedding_surj

lemma total_contextMap {x y : Tile} (f : TileMap x y) :
    Inputs.Total (contextMap f) :=
  f.total (.same (admissible_signed .identity y))

lemma act_eq {x y : Tile} (f : TileMap x y) :
    act J f = J.diagram.totalMap (tileContext x) (tileContext y) (total_contextMap f) :=
  rfl

lemma nw_sw :
    act J (incidenceTileMap b 0) ≫ sw b J =
      nw b J ≫ J.diagram.totalMap (Incidences b) (Vertices b) (total_vertexSide b) := by
  rw [act_eq, sw, nw, J.diagram.totalMap_comp, J.diagram.totalMap_comp]
  exact J.diagram.totalMap_congr _ _ _ _ (inLeft_eq b)

lemma nw_ne :
    act J (mergeBoundary b 0) ≫ neMap J =
      nw b J ≫ J.diagram.totalMap (Incidences b) Bands (total_slotSide b) := by
  rw [act_eq, neMap, nw, J.diagram.totalMap_comp, J.diagram.totalMap_comp]
  exact J.diagram.totalMap_congr _ _ _ _ (north_eq b)

lemma sw_vertex (i : SlotAction.live b) :
    vertexEntry J b i 0 ≫ sw b J =
      J.diagram.totalMap (ContextPresentation.atom (vertex i.val)) (Vertices b)
        ((Vertices b).total_inlet i) := by

  let p := CategoryTheory.HorizontalBar.ContextEmbedding.single (Vertices b) i
  have h : vertexEntry J b i 0 = p.send J.diagram ≫ (vertexEmbedding b).send J.diagram :=
    (p.send_seq J.diagram (vertexEmbedding b)).symm
  have cancel : (vertexEmbedding b).send J.diagram ≫ sw b J = 𝟙 _ := by
    rw [CategoryTheory.HorizontalBar.ContextEmbedding.send, sw, J.diagram.totalMap_comp,
        ← J.diagram.totalMap_id]
    exact J.diagram.totalMap_congr _ _ _ _ (vertexEmbedding b).insert_select
  rw [h, assoc, cancel, comp_id]
  rfl

variable {x : Tile}

noncomputable abbrev recoloredContext (x) :=
  (tileContext x).post VertexColor.color

noncomputable def recoloredMap (f : TileMap x (vertexTile b 0)) :
    (recoloredContext x).toInputs ⟶ (Vertices' b).toInputs :=
  changeOfColors.arrow (contextMap f ≫ (vertexEmbedding b).select)

lemma total_recoloredMap (f : TileMap x (vertexTile b 0)) :
    Inputs.Total (recoloredMap b f) :=
  (changeOfColors.total_arrow _).mpr ((total_contextMap f).comp (total_vertexEmbedding b))

lemma total_incidenceComposite (f : TileMap x (vertexTile b 0)) :
    Inputs.Total (recoloredMap b f ≫ glueVertices b) :=
  (total_recoloredMap b f).comp (total_glueVertices b)

noncomputable def vertexWord (x : Tile) (i : Incidence.Seam) : Word (Cell x) :=
  (x.root i).elim [] (fun a => [(a, 1)])

lemma slotWord_recoloredMap (f : TileMap x (vertexTile b 0)) (i : SlotAction.live b) (s)
    (hs : Incident i s) :
    ((recoloredMap b f).term i).slotWord s =
      wrap (bridge i.val s) (vertexWord x i.val) (f.leg .identity i.val s) := by
  change (((contextMap f ≫ (vertexEmbedding b).select).term i).includeColors).slotWord s = _
  rw [VertexOperation.slotWord_includeColors, VertexOperation.branchWord,
      CategoryTheory.HorizontalBar.ContextEmbedding.root_comp_select,
      CategoryTheory.HorizontalBar.ContextEmbedding.inputs_comp_select]
  · rfl
  · exact hs

lemma recoloredMap_low (f : TileMap x (vertexTile b 0)) (s) :
    ((recoloredMap b f).term (lower b s)).slotWord s =
      vertexWord x (lo s) ++ x.rowWord .identity s 0 (f.rowMap s 0) := by
  rw [slotWord_recoloredMap b f _ _ (.inl rfl)]
  dsimp only [lower]
  rw [bridge_low, TileMap.leg_low]
  simp [wrap]

lemma recoloredMap_high (f : TileMap x (vertexTile b 0)) (s h) :
    ((recoloredMap b f).term (upper b s h)).slotWord s =
      x.rowWord .identity s (f.rowMap s 0) (x.width s) ++ vertexWord x (hi s) := by
  rw [slotWord_recoloredMap b f _ _ (.inr rfl)]
  dsimp only [upper]
  rw [bridge_high, TileMap.leg_high, vertexTile_zero, wrap, ite_eq_left (rev_mirror s),
      ← twist_mul, mirror_square, twist_one]

lemma incidenceComposite (f : TileMap x (vertexTile b 0)) (s) :
    ((recoloredMap b f ≫ glueVertices b).term ()).slotWord s =
      vertexWord x (lo s) ++ x.rowWord .identity s 0 (x.width s) ++ vertexWord x (hi s) := by
  rw [slotWord_glueVertices, recoloredMap_low]
  split
  · rw [recoloredMap_high, ← List.append_assoc, List.append_assoc (vertexWord x (lo s))
        (x.rowWord .identity s 0 (f.rowMap s 0)), ← Tile.rowWord_add (Nat.zero_le _) ((f.admissible s).le 0) le_rfl]
  · next h =>
    have fin := (f.admissible s).finish h
    rw [vertexTile_zero] at fin
    have cut : vertexWord x (hi s) = [] := by
      rw [vertexWord, Tile.root, dite_eq_right (h <| f.vertices_mono ·)]
      rfl
    rw [fin, cut]

lemma composeIncidence_equal (f g : TileMap x (vertexTile b 0)) :
    recoloredMap b f ≫ glueVertices b = recoloredMap b g ≫ glueVertices b := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [incidenceComposite, incidenceComposite]

lemma composeIncidence_restore (f : TileMap x (vertexTile false 0))
    (g : TileMap x (vertexTile true 0)) :
    (recoloredMap false f ≫ glueVertices false) ≫ GluingSquare.restore =
      recoloredMap true g ≫ glueVertices true := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [slotWord_restore, incidenceComposite, incidenceComposite]

/-! ## Augmentation in a `AlgebraAction` -/

variable {N : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra} (S : AlgebraAction M N)

lemma incidenceComposite_run (f : TileMap x (vertexTile b 0)) :
    act S.vertexAlgebras f ≫ sw b S.vertexAlgebras ≫ fromVertices S.X b =
      S.X.totalMap (recoloredContext x) (Ambient b) (total_incidenceComposite b f) := by
  rw [act_eq, sw, ← assoc, S.vertexAlgebras.diagram.totalMap_comp]
  change (signedColor S.X).totalMap (tileContext x) (Vertices b) ((total_contextMap f).comp
      (total_vertexEmbedding b)) ≫ _ = _
  rw [← run_signedColor, fromVertices, S.X.totalMap_comp]

lemma incidenceComposite_equal (f g : TileMap x (vertexTile b 0)) :
    act S.vertexAlgebras f ≫ sw b S.vertexAlgebras ≫ fromVertices S.X b =
      act S.vertexAlgebras g ≫ sw b S.vertexAlgebras ≫ fromVertices S.X b := by
  refine (incidenceComposite_run b S f).trans (Eq.trans ?_ (incidenceComposite_run b S g).symm)
  exact S.X.totalMap_congr _ _ _ _ (composeIncidence_equal b f g)

lemma incidenceComposite_restore (f : TileMap x (vertexTile false 0))
    (g : TileMap x (vertexTile true 0)) :
    (act S.vertexAlgebras f ≫ sw false S.vertexAlgebras ≫ fromVertices S.X false) ≫ runRestore S.X =
      act S.vertexAlgebras g ≫ sw true S.vertexAlgebras ≫ fromVertices S.X true := by
  rw [incidenceComposite_run, incidenceComposite_run, runRestore, S.X.totalMap_comp]
  exact S.X.totalMap_congr _ _ _ _ (composeIncidence_restore f g)

open OAI.CategoryTheory.DG.SimplicialTotal

noncomputable def close (n) : TileMap (vertexTile b n) (vertexTile b 0) :=
  vertexTileMap b (CategoryTheory.HorizontalBar.SimplexMap.ofToHom
      (x := CategoryTheory.HorizontalBar.simplex n) (y := CategoryTheory.HorizontalBar.simplex 0)
    (Quiver.Hom.op (SimplexCategory.const _ _ 0)))

noncomputable def augmentation :
    vertexBar S.vertexAlgebras b ⟶ (Functor.const SimplexOp).obj (S.X.obj (Ambient b).ctx) :=
  CategoryTheory.HorizontalBar.simplicialMap (X := vertexBar S.vertexAlgebras b)
    (Y := (Functor.const SimplexOp).obj (S.X.obj (Ambient b).ctx))
    (fun n => act S.vertexAlgebras (close b n) ≫ sw b S.vertexAlgebras ≫ fromVertices S.X b)
    (fun f => by
      rw [vertexBar_map, ← assoc, act_seq]
      exact (incidenceComposite_equal b S _ _).trans (comp_id _).symm)

lemma augmentation_zero :
    (CornerComparison.augmentation b S).app (CategoryTheory.HorizontalBar.simplex 0) =
      sw b S.vertexAlgebras ≫ fromVertices S.X b := by
  change act S.vertexAlgebras (close b 0) ≫ _ = _
  rw [TileMap.unique (vertexTile_zero b) (close b 0) (.id _), act_id, id_comp]

noncomputable def realizedCornerMap :
    vertexRealization S.vertexAlgebras b ⟶ S.X.obj (Ambient b).ctx :=
  realizeAugmentation (CornerComparison.augmentation b S)

lemma realizedCornerMap_includeZero :
    includeZero (vertexBar S.vertexAlgebras b) ≫ realizedCornerMap b S = sw b S.vertexAlgebras ≫
      fromVertices S.X b :=
  (includeZero_realizeAugmentation _).trans (augmentation_zero b S)

lemma realizedCornerMap_restore :
    restoreTot S.vertexAlgebras ≫ realizedCornerMap true S =
      realizedCornerMap false S ≫ runRestore S.X := by
  apply realizeAugmentation_square
  rw [augmentation_zero, augmentation_zero]
  have h := incidenceComposite_restore S (.id _) (IncidenceBars.restore 0)
  rw [act_id, id_comp] at h
  exact h.symm

lemma realizedCornerMap_incidenceMap :
    realizeAlg.map (incidenceMap S.vertexAlgebras b) ≫ realizedCornerMap b S =
      realizedAugmentation S.vertexAlgebras b ≫ neMap S.vertexAlgebras ≫ fromSlots S.X b := by
  apply realizeAugmentation_square
  rw [augmentation_zero]
  change act S.vertexAlgebras (incidenceTileMap b 0) ≫ _ =
    act S.vertexAlgebras (mergeBoundary b 0) ≫ _
  rw [← assoc, ← assoc (act S.vertexAlgebras (mergeBoundary b 0)),
      nw_sw, nw_ne]
  change (nw b S.vertexAlgebras ≫ (signedColor S.X).totalMap (Incidences b) (Vertices b)
      (total_vertexSide b)) ≫ _ =
    (nw b S.vertexAlgebras ≫ (signedColor S.X).totalMap (Incidences b) Bands (total_slotSide b)) ≫ _
  rw [← toVertices_signedColor, ← toSlots_signedColor, assoc, assoc, GluingSquare.square]

lemma realizedCornerMap_vertex (i : SlotAction.live b) :
    (vertexEntry S.vertexAlgebras b i 0 ≫ includeZero (vertexBar S.vertexAlgebras b)) ≫
      realizedCornerMap b S =
      runVertexInclusion S.X b i := by
  rw [assoc, realizedCornerMap_includeZero, ← assoc, sw_vertex]
  exact (vertexInclusion_signedColor _ _ _).symm

end CornerComparison

/-! ## Cube consequences -/

open OAI.CategoryTheory.DG.DerivedBimodule

section CubeLemmas

variable {A B C D A' B' C' D' : CategoryTheory.BigradedDG.Morita.DGAlgebra}
variable {s : A ⟶ B} {i : B ⟶ D} {g : A ⟶ C} {t : C ⟶ D}
  {s' : A' ⟶ B'} {i' : B' ⟶ D'} {g' : A' ⟶ C'} {t' : C' ⟶ D'}
  {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
  {k : s ≫ i = g ≫ t} {k' : s' ≫ i' = g' ≫ t'}

/-- Same square, verticals renamed. -/
lemma rests {j : B ⟶ D} {h : A ⟶ C} {l : s ≫ j = h ≫ t}
    (e : i = j) (f : g = h) (w : TwoSidedBaseChange k) :
    TwoSidedBaseChange l := by
  cases e
  cases f
  exact w

lemma baseChange_south (q : CommCube k k' a b c d)
    (w : TwoSidedBaseChange k) (w' : TwoSidedBaseChange k') (n : TwoSidedBaseChange q.top) :
    TwoSidedBaseChange q.bottom :=
  (baseChange_paste_iff k q.bottom w).mp
    (rests q.right.symm q.left.symm ((baseChange_paste_iff q.top k' n).mpr w'))

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

private lemma fourth_map {X Y Z W : Cochain} {p : X ⟶ Y} {r : X ⟶ Z}
    {v : Y ⟶ W} {u : Z ⟶ W}
    (e : ∀ x, v.map (p.map x) = u.map (r.map x))
    (hp : WeakEq p) (hr : WeakEq r) (hu : WeakEq u) :
    WeakEq v := by
  have h : p ≫ v = r ≫ u := CochainMap.eq_of_apply_eq e
  rw [← hp.right, h]
  exact hr.comp hu

lemma fourth_weakEquiv (q : CommCube k k' a b c d)
    (w : TwoSidedBaseChange k) (w' : TwoSidedBaseChange k')
    (wa : WeakEq a) (wb : WeakEq b) (wc : WeakEq c) : WeakEq d := by
  have h : q.target.Quasi := fun j l =>
    fourth_map (p := (barMap k).app j l) (v := q.target.app j l)
      (r := q.source.app j l) (u := (barMap k').app _ _)
      (q.commute j l) (w.1 j l) (q.quasi_source wa wb wc j l) (w'.1 _ _)
  exact h () ()

open MonoidalCategory

lemma baseChange_of_tensorComparison
    {p : A ⟶ B} {r : A ⟶ C} {u : B ⟶ D} {v : C ⟶ D}
    (h : p ≫ u = r ≫ v) {H : Morita.DGAlgebra}
    (z : 𝟙_ Morita.DGAlgebra ⟶ H)
    (c : C ⟶ A ⊗ H) (d : D ⟶ B ⊗ H)
    (wc : WeakEq c) (wd : WeakEq d)
    (hc : r ≫ c = (ρ_ _).inv ≫ _ ◁ z)
    (hd : u ≫ d = (ρ_ _).inv ≫ _ ◁ z)
    (hv : v ≫ d = c ≫ p ▷ _) :
    TwoSidedBaseChange h := by
  have e : p ≫ 𝟙 _ = 𝟙 _ ≫ p := by simp
  have f : 𝟙 _ ≫ z = z ≫ 𝟙 _ := by simp
  have q : CommCube h (tensor_comm e f) (ρ_ _).inv (ρ_ _).inv c d :=
    { top := by rw [tensorHom_id, rightUnitor_inv_naturality]
      right := by rw [id_tensorHom, hd]
      left := by rw [id_tensorHom, hc]
      bottom := by rw [tensorHom_id, hv] }
  exact (q.baseChange_iff (WeakEq.iso _) (WeakEq.iso _) wc wd).mpr
    ((baseChange_id p).tensor (baseChange_id z).flip)

end CubeLemmas

/-! ## Resolution criterion -/

open OAI.CategoryTheory.DG.SimplicialTotal

variable {M M' : SignedColor → CategoryTheory.BigradedDG.Morita.DGAlgebra} (J : LabeledDiagram M)
  (b : Bool)

def DerivedRealizationBaseChange : Prop :=
  ∀ {A B : CategoryTheory.BigradedDG.Morita.DGAlgebra} {C D :
      SimplexOp ⥤ CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (s : A ⟶ B) (g : (Functor.const SimplexOp).obj A ⟶ C)
    (i : (Functor.const SimplexOp).obj B ⟶ D) (t : C ⟶ D)
    (h : ∀ n, s ≫ i.app n = g.app n ≫ t.app n)
    (_ : ∀ n, TwoSidedBaseChange (h n)),
    ∃ e : s ≫ (inv (constantAugAlg.app B) ≫ realizeAlg.map i) =
      (inv (constantAugAlg.app A) ≫ realizeAlg.map g) ≫ realizeAlg.map t,
      TwoSidedBaseChange e

lemma incidenceMap_bc (l : DerivedRealizationBaseChange) :
    TwoSidedBaseChange (includeZero_incidenceMap J b) := by
  have faces (n) :
      (incidenceMap J b).app (CategoryTheory.HorizontalBar.simplex 0) ≫ (fromDegreeZero (vertexBar J b)).app n =
      (fromDegreeZero (boundaryBar J b)).app n ≫ (incidenceMap J b).app n :=
    ((incidenceMap J b).naturality (fromZero n)).symm
  have bf (n) : TwoSidedBaseChange (faces n) := by
    exact baseChange_of_tensorComparison (faces n) (middleUnit J b n.unop.len)
      (splitMapBoundaryBar J b _) (splitMapVertexBar J b _) (splitMapBoundaryBar_weakEq J b _) (splitMapVertexBar_weakEq J b _)
      (fromDegreeZero_splitMapBoundaryBar J b _) (fromDegreeZero_splitMapVertexBar J b _) (incidenceMap_splitMap J b _)
  obtain ⟨_, h⟩ := l _ (fromDegreeZero (boundaryBar J b)) (fromDegreeZero _) _ faces bf
  exact h.flip

open CornerComparison

lemma realizedCornerMap_weakEq {N : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (S : AlgebraAction M N)
    (l : DerivedRealizationBaseChange) (h : S.BC) :
    WeakEq (realizedCornerMap b S) := by
  have q : CommCube (includeZero_incidenceMap S.vertexAlgebras b) (GluingSquare.square S.X b)
      (nw b S.vertexAlgebras) (realizedAugmentation S.vertexAlgebras b ≫ neMap S.vertexAlgebras)
      (sw b S.vertexAlgebras) (realizedCornerMap b S) :=
    { top := by
        rw [← assoc, realizedAugmentation_includeZero, toSlots_signedColor]
        exact nw_ne b S.vertexAlgebras
      right := ((realizedCornerMap_incidenceMap b S).trans (assoc _ _ _).symm)
      left := by rw [toVertices_signedColor]; exact nw_sw b S.vertexAlgebras
      bottom := realizedCornerMap_includeZero b S }
  have _ := nw_iso b S.vertexAlgebras
  have _ := sw_iso b S.vertexAlgebras
  have _ := ne_iso S.vertexAlgebras
  exact fourth_weakEquiv q (incidenceMap_bc S.vertexAlgebras b l) (h b) (WeakEq.iso _)
    ((realizedAugmentation_weakEq S.vertexAlgebras b).comp (WeakEq.iso _)) (WeakEq.iso _)

/-! ## Induced augmentation in `DerivedHom` -/

variable {N : Bool → CategoryTheory.BigradedDG.Morita.DGAlgebra} (S : AlgebraAction M N)

noncomputable def comparison :
    DerivedHom (vertexRealization S.vertexAlgebras b) (N b) :=
  ho (realizedCornerMap b S) ≫ S.endomorphismIso b

lemma comparison_iso (l : DerivedRealizationBaseChange) (h : S.BC) : IsIso (comparison b S) := by
  have _ := (realizedCornerMap_weakEq b S l h).isIso
  unfold comparison
  infer_instance

lemma comparison_vertexMap (i : SlotAction.live b) :
    vertexMap S.vertexAlgebras b i ≫ comparison b S = S.vertexMap b i := by
  rw [vertexMap, comparison, assoc, ← assoc (ho _), ← ho_comp, realizedCornerMap_vertex]
  rfl

lemma comparison_restore :
    ho (restoreTot S.vertexAlgebras) ≫ comparison true S =
      comparison false S ≫ S.restore := by
  rw [comparison, comparison, AlgebraAction.restore, assoc, IsIso.hom_inv_id_assoc,
    ← assoc, ← ho_comp, realizedCornerMap_restore, ho_comp, assoc]

/-! ## The square consequence for diamond -/

variable {J} {J' : LabeledDiagram M'} (f : DiagramMap J J')

lemma includeZero_natural_vertexBar :
    includeZero (vertexBar J b) ≫ shiftTot b f = shift f (vertexTile b 0) ≫
      includeZero (vertexBar J' b) :=
  includeZero_natural (shiftVertexBar b f)

lemma adjoinEndpoints_north (l : DerivedRealizationBaseChange)
    (north : TwoSidedBaseChange (shift_act f (mergeBoundary b 0))) :
    TwoSidedBaseChange (includeZero_natural_vertexBar b f) := by
  have q : CommCube (includeZero_incidenceMap J b) (includeZero_incidenceMap J' b)
      (shift f _) (realizeAlg.map (shiftBoundaryBar b f))
      (shift f _) (shiftTot b f) :=
    { top := includeZero_natural (shiftBoundaryBar b f)
      left := shift_act f (incidenceTileMap b 0)
      right := by
        rw [shiftTot, ← Functor.map_comp, shift_incidenceMap, Functor.map_comp]
      bottom := includeZero_natural_vertexBar b f }
  have r : CommCube q.top (shift_act f (mergeBoundary b 0))
      (𝟙 _) (realizedAugmentation J b) (𝟙 _) (realizedAugmentation J' b) :=
    { top := by rw [id_comp, realizedAugmentation_includeZero]
      left := by rw [id_comp, comp_id]
      right := (shift_realizedAugmentation b f).symm
      bottom := by rw [id_comp, realizedAugmentation_includeZero] }
  exact baseChange_south q (incidenceMap_bc J b l) (incidenceMap_bc J' b l)
    ((r.baseChange_iff (WeakEq.id _) (realizedAugmentation_weakEq J b) (WeakEq.id _) (realizedAugmentation_weakEq J' b)).mpr north)

end HorizontalDescent.IncidenceBars

end

end OAI.Geometry.ExoticSphere
