import OAI.CategoryTheory.DG.DerivedBimodule.Strictification
import OAI.CategoryTheory.DG.SplitRestriction
import OAI.Geometry.ExoticSphere.BigradedTrace.LegsAndTurns
import OAI.Geometry.ExoticSphere.SlotAction.BandInsertion
import OAI.Geometry.ExoticSphere.SlotAction.GluingSquare

/-!
Evaluation of slot insertions respects the gluing square and the restoration operations.
-/

namespace OAI

noncomputable section

open _root_.CategoryTheory

universe v u
variable {C D : Type} {W : Type u} [Category.{v} W] [MonoidalCategory W] [SymmetricCategory W]
variable [Geometry.ExoticSphere.SlotAction.LinearGrammar C]
  [Geometry.ExoticSphere.SlotAction.LinearGrammar D]

attribute [local instance] Geometry.ExoticSphere.SlotAction.asGrammar

namespace CategoryTheory.DG.SplitDiagram
open OAI.Geometry.ExoticSphere.SlotAction

variable (F : SplitDiagram (TermContext C) W)

def totalMap (x y : ContextPresentation C) {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) :
    F.obj x.ctx ⟶ F.obj y.ctx :=
  F.map (x.act y hf)

theorem totalMap_congr (x y : ContextPresentation C) {f g : x.toInputs ⟶ y.toInputs}
    (hf : Inputs.Total f) (hg : Inputs.Total g) (e : f = g) :
    F.totalMap x y hf = F.totalMap x y hg := by subst g; rfl

theorem totalMap_id (x : ContextPresentation C) :
    F.totalMap x x (.id _) = 𝟙 _ := by
  unfold totalMap
  simp only [ContextPresentation.contextMap_id, map_id]

@[reassoc] theorem totalMap_comp (x y z : ContextPresentation C) {f : x.toInputs ⟶ y.toInputs}
    {g : y.toInputs ⟶ z.toInputs} (hf : Inputs.Total f) (hg : Inputs.Total g) :
    F.totalMap x y hf ≫ F.totalMap y z hg = F.totalMap x z (hf.comp hg) := by
  unfold totalMap
  rw [← map_comp]
  simp only [ContextPresentation.contextMap_comp]

theorem totalMap_recast {p : C → D} (r : ChangeOfColors p) (X : SplitDiagram (TermContext D) W)
    (x y : ContextPresentation C) {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) :
    X.totalMap (x.post p) (y.post p) ((r.total_arrow f).mpr hf) =
      (r.rename.preservesSlots.toPreservesCuts.pullObj X).totalMap x y hf := by
  unfold totalMap
  simp only [x.contextMap_post y r]
  rfl

@[reassoc] theorem Hom.natural_totalMap {F G : SplitDiagram (TermContext C) W} (α : F ⟶ G)
    (x y : ContextPresentation C) {f : x.toInputs ⟶ y.toInputs} (hf : Inputs.Total f) :
    F.totalMap x y hf ≫ α.app y.ctx = α.app x.ctx ≫ G.totalMap x y hf :=
  α.natural _

end CategoryTheory.DG.SplitDiagram

namespace Geometry.ExoticSphere.SlotAction
open _root_.OAI.Geometry.ExoticSphere.Incidence

namespace ContextPresentation

variable (x : ContextPresentation C) (i : x.ι)

def inlet : (atom (x.color i)).toInputs ⟶ x.toInputs :=
  Inputs.inject _ _ (fun _ => i) (fun _ _ _ => rfl) (fun _ => rfl)

theorem total_inlet : Inputs.Total (x.inlet i) :=
  Inputs.total_inject _ _ _

end ContextPresentation

namespace GluingSquare

open OAI.CategoryTheory.DG (SplitDiagram TermContext)

abbrev atom (c : SignedColor) := (ContextPresentation.atom c).post VertexColor.color

def bandInclusion (b : Bool) (s : Slot) :
    (atom .band).toInputs ⟶ (Ambient b).toInputs :=
  changeOfColors.arrow (Bands.inlet s) ≫ stack b

theorem total_bandInclusion (b : Bool) (s : Slot) : Inputs.Total (bandInclusion b s) :=
  ((changeOfColors.total_arrow _).mpr (Bands.total_inlet s)).comp (total_stack b)

def vertexInclusion (b : Bool) (i : SlotAction.live b) :
    (atom (vertex i)).toInputs ⟶ (Ambient b).toInputs :=
  changeOfColors.arrow ((Vertices b).inlet i) ≫ glueVertices b

theorem total_vertexInclusion (b : Bool) (i : SlotAction.live b) :
    Inputs.Total (vertexInclusion b i) :=
  ((changeOfColors.total_arrow _).mpr ((Vertices b).total_inlet i)).comp (total_glueVertices b)

variable (F : SplitDiagram (TermContext Color) W)

abbrev signedColor :=
  rename.preservesSlots.toPreservesCuts.pullObj F

theorem run_signedColor (x y : ContextPresentation SignedColor) {f : x.toInputs ⟶ y.toInputs}
    (hf : Inputs.Total f) :
    F.totalMap (x.post VertexColor.color) (y.post VertexColor.color)
      ((changeOfColors.total_arrow f).mpr hf) =
      (signedColor F).totalMap x y hf :=
  F.totalMap_recast changeOfColors _ _ hf

variable (b : Bool)

abbrev runBandInclusion (s : Slot) :=
  F.totalMap (atom .band) (Ambient b) (total_bandInclusion b s)

abbrev runVertexInclusion (i : SlotAction.live b) :=
  F.totalMap (atom (vertex i)) (Ambient b) (total_vertexInclusion b i)

abbrev runRestore :=
  F.totalMap (Ambient false) (Ambient true) total_restore

abbrev toVertices :=
  F.totalMap (Incidences' b) (Vertices' b) (total_left b)

abbrev toSlots :=
  F.totalMap (Incidences' b) Bands' (total_incidenceToSlots b)

abbrev fromVertices :=
  F.totalMap (Vertices' b) (Ambient b) (total_glueVertices b)

abbrev fromSlots :=
  F.totalMap Bands' (Ambient b) (total_stack b)

theorem square :
    toSlots F b ≫ fromSlots F b = toVertices F b ≫ fromVertices F b := by
  unfold toSlots fromSlots toVertices fromVertices
  rw [F.totalMap_comp, F.totalMap_comp]
  exact F.totalMap_congr _ _ _ _ (comm b).symm

theorem toVertices_signedColor :
    toVertices F b = (signedColor F).totalMap (Incidences b) (Vertices b) (total_vertexSide b) :=
      run_signedColor ..

theorem toSlots_signedColor :
    toSlots F b = (signedColor F).totalMap (Incidences b) Bands (total_slotSide b) :=
      run_signedColor ..

theorem bandInclusion_signedColor (s : Slot) :
    runBandInclusion F b s =
      (signedColor F).totalMap (ContextPresentation.atom .band) Bands (Bands.total_inlet s) ≫
        fromSlots F b := by
  rw [← run_signedColor]
  exact (F.totalMap_comp _ Bands' _ _ _).symm

theorem vertexInclusion_signedColor (i : SlotAction.live b) :
    runVertexInclusion F b i =
      (signedColor F).totalMap (ContextPresentation.atom (vertex i)) (Vertices b)
        ((Vertices b).total_inlet i) ≫ fromVertices F b := by
  rw [← run_signedColor]
  exact (F.totalMap_comp _ (Vertices' b) _ _ _).symm

end GluingSquare

end Geometry.ExoticSphere.SlotAction

end

end OAI

/-!
## Single-band grafting

Add one layer to an arm with input in slot coordinates.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open _root_.OAI.Geometry.ExoticSphere.Incidence _root_.CategoryTheory

section
variable {C : Type} [LinearGrammar C] (X : ContextPresentation C)

theorem ContextPresentation.term_inlet (i : X.ι) :
    (X.inlet i).term i = LinearGrammar.var (atom (X.color i)).toInputs () := by
  unfold inlet
  simpa only [LinearGrammar.ascribe_refl] using
    Inputs.term_inject (y := (atom (X.color i)).toInputs) (x := X.toInputs)
      (fun _ => i) (fun _ _ _ => rfl) (fun _ => rfl) ()

theorem ContextPresentation.used_inlet_ne {i j : X.ι} (h : j ≠ i) :
    LinearGrammar.used ((X.inlet i).term j) = ∅ := by
  ext u
  refine iff_of_false ?_ (Set.notMem_empty _)
  exact fun e => h ((X.inlet i).disjointInputs e (by beta_reduce; rw [X.term_inlet, LinearGrammar.used_var]; exact rfl))

end

namespace GluingSquare

variable (b : Bool)

private theorem changeOfColors_inlet_slotWord (X : ContextPresentation SignedColor) (i j : X.ι)
    [DecidableEq X.ι] (s : Slot) (hs : s ∈ (X.color j).slots) :
    ((changeOfColors.arrow (X.inlet i)).term j).slotWord s =
      if j = i then [((), 1)] else [] := by
  change (VertexOperation.includeColors ((X.inlet i).term j)).slotWord s = _

  by_cases h : j = i
  · subst j
    rw [ite_eq_left rfl, X.term_inlet]
    rw [VertexOperation.var_eq', VertexOperation.includeColors_var, SlotOperation.slotWord_var,
        ite_eq_left hs]
  · rw [ite_eq_right h]
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨u, t⟩ k
    have e := SlotOperation.used_mem _ k
    rw [VertexOperation.used_includeColors] at e
    have l : ((X.inlet i).term j).used = ∅ := X.used_inlet_ne h
    rw [l] at e
    exact e

theorem slotWord_bandInclusion (s r : Slot) :
    ((bandInclusion b s).term ()).slotWord r =
      if r = s then [((), 1)] else [] := by
  rw [bandInclusion, slotWord_stack]
  exact changeOfColors_inlet_slotWord Bands s r 0 rfl

theorem slotWord_vertexInclusion (i : live b) (s : Slot) :
    ((vertexInclusion b i).term ()).slotWord s =
      if Incident i s then [((), 1)] else [] := by
  rw [vertexInclusion, slotWord_glueVertices]
  rw [changeOfColors_inlet_slotWord (Vertices b) i (lower b s) s (.inl rfl)]
  by_cases h : hi s ∈ live b
  · rw [dite_eq_left h, changeOfColors_inlet_slotWord (Vertices b) i (upper b s h) s (.inr rfl)]
    simp only [Subtype.ext_iff, lower, upper, Incident]
    by_cases hl : lo s = i
    · erw [ite_eq_left hl, ite_eq_right ((lo_lt s).ne.symm.trans_eq hl), ite_eq_left (.inl hl)]
      rfl
    · simp [hl]
  · rw [dite_eq_right h]
    have ne : hi s ≠ i := fun e => h (e.symm ▸ i.prop)
    simp [Subtype.ext_iff, lower, Incident, ne]

theorem bandInclusion_restore (s : Slot) :
    bandInclusion false s ≫ restore = bandInclusion true s := by
  rw [bandInclusion, Category.assoc, stack_restore]
  rfl

theorem vertexInclusion_restore (i : live false) :
    vertexInclusion false i ≫ restore = vertexInclusion true ⟨i, trivial⟩ := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [slotWord_restore, slotWord_vertexInclusion, slotWord_vertexInclusion]

abbrev VerticesWithBand := (Vertices b).sum (ContextPresentation.atom .band)

abbrev VerticesWithBand' := (VerticesWithBand b).post VertexColor.color

variable {b} (p : SlotAction.Incidence b)

def insertAtVertex (i : live b) : VertexOperation (VerticesWithBand b).color (vertex i) where
  vertexInput := some (.inl i)
  core := by rintro _ ⟨⟩; exact ⟨rfl,by nofun⟩
  bandWord s := if i = p.i ∧ s = p.s then [(.inr (), bridge p.i p.s)] else []
  band := by
    intro s j t
    split
    · next h =>
      obtain ⟨rfl, rfl⟩ := h
      intro k
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp k)
      exact ⟨rfl, p.touch, by nofun⟩
    · simp
  nodup _ := by split <;> simp [LinearWord]
  unique := by
    intro s r j t u
    split
    · next h =>
      split
      · next k => exact fun _ _ => h.2.trans k.2.symm
      · simp
    · simp

theorem used_insertAtVertex (i : live b) (j : (VerticesWithBand b).ι) :
    j ∈ (insertAtVertex p i).used ↔ i = Sum.elim id (fun _ => p.i) j := by
  constructor
  · rintro (h|⟨s,t,k⟩)
    · cases h; rfl
    simp only [insertAtVertex] at k
    split at k
    · next h =>
      rw [(Prod.mk.inj (List.mem_singleton.mp k)).1]
      exact h.1
    · cases k
  · rintro rfl
    cases j with
    | inl => exact .inl rfl
    | inr => exact .inr ⟨p.s,bridge p.i p.s,by simp [insertAtVertex]⟩

/-- Add a band to a vertex tuple. -/
def graft : (VerticesWithBand b).toInputs ⟶ (Vertices b).toInputs where
  term := insertAtVertex p
  disjointInputs := fun _ _ _ h k => ((used_insertAtVertex p _ _).mp h).trans ((used_insertAtVertex p _ _).mp k).symm

theorem total_graft : Inputs.Total (graft p) :=
  fun j => ⟨_, (used_insertAtVertex p _ j).mpr rfl⟩

def insertBand : (VerticesWithBand' b).toInputs ⟶ (Ambient b).toInputs :=
  changeOfColors.arrow (graft p) ≫ glueVertices b

theorem total_insertBand : Inputs.Total (insertBand p) :=
  ((changeOfColors.total_arrow _).mpr (total_graft p)).comp (total_glueVertices b)

private theorem insertAtVertex_low (s : Slot) :
    (insertAtVertex p (lower b s)).includeColors.slotWord s =
      (Sum.inl (lower b s), 1) ::
        (if lo s = p.i ∧ s = p.s then [(.inr (), 1)] else []) := by
  rw [VertexOperation.slotWord_includeColors (insertAtVertex p (lower b s)) s (.inl rfl)]
  simp only [insertAtVertex, vertex, VertexColor.slotTurn, VertexOperation.branchWord, lower,
      Subtype.ext_iff, bridge_low]

  split
  · next h =>
    rw [show bridge p.i p.s = 1 by rw [← h.1, ← h.2, bridge_low]]
    simp [wrap]
  · simp

private theorem insertAtVertex_high (s : Slot) (h) :
    (insertAtVertex p (upper b s h)).includeColors.slotWord s =
      (if hi s = p.i ∧ s = p.s then [(Sum.inr (), 1)] else []) ++
        [(.inl (upper b s h), 1)] := by
  rw [VertexOperation.slotWord_includeColors (insertAtVertex p (upper b s h)) s (.inr rfl)]
  simp only [insertAtVertex, vertex, VertexColor.slotTurn, VertexOperation.branchWord, upper,
      Subtype.ext_iff, bridge_high]
  split
  · next e =>
    rw [show bridge p.i p.s = mirror s by rw [← e.1, ← e.2, bridge_high]]
    simp [wrap, mirror_square]
  · simp

theorem slotWord_insertBand (s : Slot) :
    ((insertBand p).term ()).slotWord s =
      (Sum.inl (lower b s), 1) ::
        ((if s = p.s then [(.inr (), 1)] else []) ++
          if h : hi s ∈ live b then [(.inl (upper b s h),1)] else []) := by
  rw [insertBand, slotWord_glueVertices]
  change (insertAtVertex p (lower b s)).includeColors.slotWord s ++
    (if h : hi s ∈ live b then (insertAtVertex p (upper b s h)).includeColors.slotWord s else []) = _
  rw [insertAtVertex_low]
  conv =>
    lhs; rhs; arg 2; ext; rw [insertAtVertex_high]
  by_cases e : s = p.s
  · subst s
    rcases p.touch with hl|hh
    · simp [hl, (lo_lt p.s).ne.symm.trans_eq hl]
    · have h : hi p.s ∈ live b := hh.symm ▸ p.i.prop
      rw [dite_eq_left h, dite_eq_left h]
      simp [hh, (lo_lt p.s).ne.trans_eq hh]
  · simp [e]

end GluingSquare

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction.GluingSquare
open OAI.CategoryTheory.DG _root_.CategoryTheory

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  (X : SplitDiagram (TermContext Color) C) (b : Bool)

abbrev slotDiagram := arrowDiagram (toSlots X b)

abbrev vertexDiagram := arrowDiagram (fromVertices X b)

abbrev gluingMap : slotDiagram X b ⟶ vertexDiagram X b :=
  ArrowDiagram.homMk _ _ (square X b)

variable {X} {Y : SplitDiagram (TermContext Color) C}

abbrev fromSlotDiagram (f : X ⟶ Y) : slotDiagram X b ⟶ slotDiagram Y b :=
  ArrowDiagram.homMk _ _ (f.natural_totalMap (Incidences' b) Bands' (total_incidenceToSlots b))

abbrev fromVertexDiagram (f : X ⟶ Y) : vertexDiagram X b ⟶ vertexDiagram Y b :=
  ArrowDiagram.homMk _ _ (f.natural_totalMap (Vertices' b) (Ambient b) (total_glueVertices b))

theorem fromComm (f : X ⟶ Y) :
    gluingMap X b ≫ fromVertexDiagram b f = fromSlotDiagram b f ≫ gluingMap Y b := by
  apply NatTrans.ext
  funext i
  fin_cases i
  · exact f.natural_totalMap (Incidences' b) (Vertices' b) (total_left b)
  · exact f.natural_totalMap Bands' (Ambient b) (total_stack b)

end SlotAction.GluingSquare

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open OAI.CategoryTheory.DG hiding Slot live
open _root_.OAI.Geometry.ExoticSphere.Incidence _root_.CategoryTheory Manifold.TorusGluing BigradedTrace
open ContextPresentation

namespace VertexActions

private theorem onPage_bandSlot :
    (((atom (VertexColor.band : SignedColor)).fromContext).term ()).bandWord 0 =
      [(⟨0, Nat.zero_lt_succ _⟩, 1)] :=
  rfl

theorem line_send (c : SignedColor) (s : c.slots) (u : TorusMatrix) :
    (atom .band).contextMap (atom c) (send c s u) =
    slotOperation true _ c s.val s.prop u (by simp) := by
  apply TermContext.hom_ext
  intro i
  obtain rfl : i = ⟨0, Nat.zero_lt_succ _⟩ := @Subsingleton.elim (Fin 1) _ _ _
  rw [term_contextMap]
  change ((((atom (.band : SignedColor)).fromContext) ≫ send c s u).term ()) =
    slotTerm true _ c _ s.prop u (by simp)
  apply VertexOperation.ext
  · exact vertexInput_comp_send ..
  funext d
  rw [bandWord_comp_send, onPage_bandSlot]
  simp [slotTerm]

theorem line_insertIdentityV (i : Incidence.Seam) (l : IncidentSlots i) :
    (atom (.band : SignedColor)).contextMap (atom (vertex i)) (insertIdentity (vertex i) l) =
      legOp true Set.univ i trivial l :=
  line_send ..

theorem line_step (u) :
    (atom (.band : SignedColor)).contextMap (atom (.band : SignedColor)) (step u) = turnOp _ u :=
  line_send ..

end VertexActions

private lemma word_single {w : Word Unit} (hw : LinearWord w)
    {u : TorusMatrix} (h : ((), u) ∈ w) : w = [((), u)] := by
  cases w with
  | nil => cases h
  | cons a w =>
    cases w with
    | nil => exact congrArg List.singleton (List.mem_singleton.mp h).symm
    | cons _ _ => exact ((List.nodup_cons.mp hw).1 List.mem_cons_self).elim

namespace VertexActions

open LinearGrammar

private theorem unary_vac {y : Inputs SignedColor} (f : band ⟶ y)
    {j k : y.ι} (h : () ∈ used (f.term j)) (e : k ≠ j) :
    f.term k = vac _ _ :=
  (used_empty _).mp (Set.eq_empty_iff_forall_notMem.mpr (fun _ h' => e (f.disjointInputs h' h)))

theorem eq_send {y : ContextPresentation SignedColor} {j : y.ι}
    {f : band ⟶ y.toInputs} {s : (y.color j).slots} {u : TorusMatrix}
    (h : ((), u) ∈ (f.term j).bandWord s) :
    f = send (y.color j) s u ≫ y.inlet j := by
  let g := send (y.color j) s u ≫ y.inlet j
  have eqg : g.term j = (send (y.color j) s u).term () := by
    unfold g
    rw [Inputs.term_comp, y.term_inlet, var_sub]
  have act : () ∈ used (g.term j) := by
    rw [eqg]
    exact VertexOperation.used_bandWord _ (s := s) (t := u) (by rw [bandWord_send]; simp)
  apply Inputs.hom_ext
  intro k
  by_cases e : k = j
  swap
  · exact (unary_vac f (VertexOperation.used_bandWord _ h) e).trans (unary_vac g act e).symm
  subst k
  rw [eqg]
  apply VertexOperation.ext
  · rw [vertexInput_send]
    cases e : (f.term j).vertexInput with
    | none => rfl
    | some => exact ((f.term j).ne_band h e).elim
  funext d
  rw [bandWord_send]
  split
  · next e => subst d; exact word_single ((f.term j).nodup _) h
  · next e =>
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨_, _⟩ hd
    exact e ((f.term j).unique hd h)

/-- A band passed through a leaf carries precisely its indicated turn. -/
theorem bandWord_sends {x : Inputs SignedColor} {y : ContextPresentation SignedColor} {f : band ⟶ x}
    {g : x ⟶ y.toInputs} {i : x.ι} {j : y.ι} {s : (y.color j).slots}
    {u v w : TorusMatrix} (hf : ((), v) ∈ (f.term i).bandWord 0)
    (hg : (i, u) ∈ (g.term j).bandWord s) (h : u * v = w) :
    f ≫ g = send (y.color j) s w ≫ y.inlet j := by
  apply eq_send
  rw [Inputs.term_comp, VertexOperation.sub_eq', VertexOperation.bandWord_sub]
  exact List.mem_append.mpr (.inr ((mem_relabel ..).mpr ⟨_, _, hg, _, hf, h⟩))

end VertexActions

variable {b : Bool}

abbrev Incidence.localSlot (p : SlotAction.Incidence b) : IncidentSlots p.i := ⟨p.s, p.touch⟩

section
variable {W : Type*} [Category* W] [MonoidalCategory W] [SymmetricCategory W]
  (F : CategoryTheory.DG.SplitDiagram (TermContext SignedColor) W)

theorem VertexActions.map_step (u) :
    F.map (turn_active _ u) =
      F.totalMap (atom .band) (atom .band) (total_step u) := by
  simp only [SplitDiagram.totalMap, line_step]

theorem VertexActions.map_insertIdentityV (i : Incidence.Seam) (l : IncidentSlots i) :
    F.map (leg_active true Set.univ i trivial l) =
      F.totalMap (atom .band) (atom (vertex i)) (total_insertIdentity (vertex i) l) := by
  simp only [SplitDiagram.totalMap, line_insertIdentityV]

end

namespace GluingSquare

private theorem incidence_bandWord (p : SlotAction.Incidence b) :
    ((), 1) ∈ (((Incidences b).inlet p).term p).bandWord 0 := by
  rw [term_inlet, VertexOperation.var_eq', VertexOperation.bandWord_var, ite_eq_left ⟨rfl, rfl⟩]
  exact List.mem_singleton.mpr rfl

theorem inlet_vertexSide (p : SlotAction.Incidence b) :
    (Incidences b).inlet p ≫ vertexSide b =
      VertexActions.insertIdentity (vertex p.i) p.localSlot ≫ (Vertices b).inlet p.i :=
  VertexActions.bandWord_sends (incidence_bandWord p)
    ((mem_incidenceWord b).mpr ⟨rfl, rfl, rfl⟩) (TorusMatrix.right_one _)

theorem inlet_slotSide (p : SlotAction.Incidence b) :
    (Incidences b).inlet p ≫ slotSide b =
      VertexActions.step (bridge p.i p.s) ≫ Bands.inlet p.s :=
  VertexActions.bandWord_sends (incidence_bandWord p)
    ((mem_incidentPair b).mpr ⟨rfl, rfl⟩) (TorusMatrix.right_one _)

variable {W : Type*} [Category* W] [MonoidalCategory W] [SymmetricCategory W]
  (F : CategoryTheory.DG.SplitDiagram (TermContext Color) W)

abbrev tapIncidence (p : SlotAction.Incidence b) :=
  (signedColor F).totalMap (ContextPresentation.atom .band) (Incidences b)
    ((Incidences b).total_inlet p)
set_option backward.isDefEq.respectTransparency false

theorem tapIncidence_toSlots (p : SlotAction.Incidence b) :
    tapIncidence F p ≫ toSlots F b =
      (signedColor F).map (turn_active _ (bridge p.i p.s)) ≫
        (signedColor F).totalMap (ContextPresentation.atom .band) Bands
          (Bands.total_inlet p.s) := by
  rw [tapIncidence, toSlots_signedColor, VertexActions.map_step, SplitDiagram.totalMap_comp,
      SplitDiagram.totalMap_comp]
  exact (signedColor F).totalMap_congr _ _ _ _ (inlet_slotSide p)

theorem tapIncidence_toVertices (p : SlotAction.Incidence b) :
    tapIncidence F p ≫ toVertices F b =
      (signedColor F).map (leg_active true Set.univ p.i trivial p.localSlot) ≫
        (signedColor F).totalMap (ContextPresentation.atom (vertex p.i)) (Vertices b)
          ((Vertices b).total_inlet p.i) := by
  rw [tapIncidence, toVertices_signedColor, VertexActions.map_insertIdentityV,
      SplitDiagram.totalMap_comp, SplitDiagram.totalMap_comp]
  exact (signedColor F).totalMap_congr _ _ _ _ (inlet_vertexSide p)

theorem bridge_bandInclusion (p : SlotAction.Incidence b) :
    (signedColor F).map (turn_active _ (bridge p.i p.s)) ≫ runBandInclusion F b p.s =
      (signedColor F).map (leg_active true Set.univ p.i trivial p.localSlot) ≫
        runVertexInclusion F b p.i := by
  rw [bandInclusion_signedColor, ← Category.assoc, ← tapIncidence_toSlots, Category.assoc, square,
      ← Category.assoc, tapIncidence_toVertices, Category.assoc, vertexInclusion_signedColor]

variable (b)

theorem bandInclusion_low (s : Slot) :
    runBandInclusion F b s =
      (signedColor F).map (leg_active true Set.univ (lo s) trivial (Incidence.low b s).localSlot) ≫
        runVertexInclusion F b (lower b s) := by
  refine Eq.trans ?_ (bridge_bandInclusion F (Incidence.low b s))
  have e : bridge (Incidence.low b s).i (Incidence.low b s).s = 1 := bridge_low _
  rw [VertexActions.map_step]
  simp only [e, VertexActions.step_one, SplitDiagram.totalMap_id]
  exact (Category.id_comp _).symm

theorem bandInclusion_high (s : Slot) (h) :
    runBandInclusion F b s =
      (signedColor F).map (turn_active _ (mirror s)) ≫
        (signedColor F).map (leg_active true Set.univ (hi s) trivial
            (Incidence.high b s h).localSlot) ≫
        runVertexInclusion F b (upper b s h) := by
  rw [← bridge_bandInclusion F (Incidence.high b s h), ← Category.assoc]
  have e : bridge (Incidence.high b s h).i (Incidence.high b s h).s = mirror s := bridge_high _
  simp only [VertexActions.map_step, e, SplitDiagram.totalMap_comp, VertexActions.step_mul,
      mirror_square,
    VertexActions.step_one, SplitDiagram.totalMap_id]
  exact (Category.id_comp _).symm

theorem runBandInclusion_restore (s : Slot) :
    runBandInclusion F false s ≫ runRestore F = runBandInclusion F true s := by
  unfold runBandInclusion runRestore
  rw [SplitDiagram.totalMap_comp]
  exact F.totalMap_congr _ _ _ _ (bandInclusion_restore s)

theorem runVertexInclusion_restore (i : SlotAction.live false) :
    runVertexInclusion F false i ≫ runRestore F = runVertexInclusion F true ⟨i, trivial⟩ := by
  unfold runVertexInclusion runRestore
  rw [SplitDiagram.totalMap_comp]
  exact F.totalMap_congr _ _ _ _ (vertexInclusion_restore i)

end GluingSquare
end SlotAction

end

end OAI.Geometry.ExoticSphere
