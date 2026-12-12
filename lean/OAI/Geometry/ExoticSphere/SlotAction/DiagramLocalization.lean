import OAI.CategoryTheory.DG.ActiveImage
import OAI.CategoryTheory.DG.PointedEndomorphisms
import OAI.Geometry.ExoticSphere.SlotAction.PlacementSquare

/-!
The expanded diagram localizes at the specified denominators on vertex and ambient inputs.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open ExoticSphere.Incidence
open _root_.OAI.Geometry.ExoticSphere.SlotAction.Incidence Manifold.TorusGluing _root_.CategoryTheory

variable {I : Type} {a : I → SignedColor} {b : Color}

namespace SlotOperation

variable (q : SlotOperation (fun i => (a i).color) b)

open Classical in
def vertexInput (p : Seam) : Option I :=
  if h : ∃ i ∈ q.used, a i = vertex p then some h.choose else none

private theorem vertex_vertices {i p} (e : a i = vertex p) : p ∈ vertices (a i).color := by
  rw [e]; exact rfl

theorem vertexInput_some {p i} :
    q.vertexInput p = some i ↔ i ∈ q.used ∧ a i = vertex p := by
  unfold vertexInput
  split
  · next h =>
    obtain ⟨hj, ej⟩ := h.choose_spec
    constructor
    · intro e
      rw [← Option.some.inj e]
      exact ⟨hj, ej⟩
    · rintro ⟨hi, ei⟩
      exact congrArg _ (q.sole hj hi (vertex_vertices ej) (vertex_vertices ei))
  · next h =>
    exact iff_of_false (by simp) (fun k => h ⟨i, k⟩)

def localWord (p : Seam) : Word I :=
  (q.vertexInput p).elim [] fun i => [(i, 1)]

theorem localWord_out {p : Seam} (h : p ∉ vertices b) : q.localWord p = [] := by
  unfold localWord
  cases e : q.vertexInput p
  · rfl
  obtain ⟨k, l⟩ := q.vertexInput_some.mp e
  exact (h (q.core k (vertex_vertices l))).elim

private theorem vertex_inj {p r} (h : vertex p = vertex r) : p = r :=
  VertexColor.vertex.inj h

private theorem right_end (s : Slot) :
    ∃ u, q.slotWord s = u ++ q.localWord (hi s) := by
  unfold localWord
  cases e : q.vertexInput (hi s)
  · exact ⟨_, (List.append_nil _).symm⟩
  obtain ⟨k, l⟩ := q.vertexInput_some.mp e
  exact List.getLast?_eq_some_iff.mp (q.high k (vertex_vertices l))

private theorem both_ends (s : Slot) :
    ∃ u, q.slotWord s = q.localWord (lo s) ++ u ++ q.localWord (hi s) := by
  obtain ⟨u, h⟩ := q.right_end s
  cases e : q.vertexInput (lo s)
  · exact ⟨u, by rw [h, show q.localWord (lo s) = [] by simp [localWord, e]]; rfl⟩
  rename_i i
  obtain ⟨k, l⟩ := q.vertexInput_some.mp e
  have hh := q.low k (vertex_vertices l)
  rw [h] at hh
  cases u with
  | nil =>
    exfalso
    cases e' : q.vertexInput (hi s)
    · simp [localWord, e'] at hh
    rename_i j
    have x : j = i := by simpa [localWord,e'] using hh
    rw [x] at e'
    exact (lo_lt s).ne (vertex_inj (l.symm.trans (q.vertexInput_some.mp e').2))
  | cons d v =>
    have ed : d = (i, 1) := Option.some.inj hh
    exact ⟨v, by simp only [h, ed, localWord, e]; rfl⟩

def middle (s : Slot) := (q.both_ends s).choose

theorem split_slotWord (s) :
    q.slotWord s = q.localWord (lo s) ++ q.middle s ++ q.localWord (hi s) :=
  (q.both_ends s).choose_spec

theorem linear_middle (s) : LinearWord (q.middle s) := by
  have h := q.nodup s
  rw [LinearWord, q.split_slotWord, List.map_append, List.map_append, List.nodup_append,
    List.nodup_append] at h
  exact h.1.2.1

theorem mem_of_middle {s x} (h : x ∈ q.middle s) : x ∈ q.slotWord s := by
  rw [q.split_slotWord]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))

private theorem localWord_band {s i t} (h : (i, t) ∈ q.middle s) :
    ∀ p, Incidence.Incident p s → a i ≠ vertex p := by
  intro p hp e
  have k := q.used_mem (q.mem_of_middle h)
  have m : i ∈ (q.localWord p).map Prod.fst := by
    simp [localWord, q.vertexInput_some.mpr ⟨k, e⟩]
  have n : i ∈ (q.middle s).map Prod.fst := List.mem_map.mpr ⟨_, h, rfl⟩
  have l := q.nodup s
  rw [LinearWord, q.split_slotWord, List.map_append, List.map_append, List.nodup_append,
    List.nodup_append] at l
  rcases hp with rfl|rfl
  · exact l.1.2.2 i m i n rfl
  · exact l.2.2 i (List.mem_append.mpr (.inr n)) i m rfl

theorem middle_band {s i t} (h : (i, t) ∈ q.middle s) : a i = .band := by
  cases e : a i with
  | band => rfl
  | vertex p hp =>
    have f : (a i).color ≠ .band := by simp [e]
    have d := (q.fixed f (q.mem_of_middle h)).1
    rw [e] at d
    exact (q.localWord_band h p d e).elim

theorem middle_uniq {s r i t u} (h : (i, t) ∈ q.middle s) (k : (i, u) ∈ q.middle r) :
    s = r :=
  q.band (VertexColor.color_eq_P.mpr (q.middle_band h)) (q.mem_of_middle h) (q.mem_of_middle k)

def vertexComponent (p : Seam) (m : Slot → Bool)
    (ht : ∀ s, m s → Incidence.Incident p s) : VertexOperation a (vertex p) where
  vertexInput := q.vertexInput p
  bandWord s := if m s then twist (bridge p s) (q.middle s) else []
  core e := ⟨(q.vertexInput_some.mp e).2, by nofun⟩
  band := by
    intro s i t
    split
    · next h =>
      intro e
      obtain ⟨_, k, _⟩ := (mem_twist ..).mp e
      exact ⟨q.middle_band k, ht s h, by nofun⟩
    · simp
  nodup s := by
    split
    · exact (linear_twist ..).mpr (q.linear_middle s)
    · simp [LinearWord]
  unique := by
    intro s r i t u h k
    split at h
    · split at k
      · obtain ⟨_, j, _⟩ := (mem_twist ..).mp h
        obtain ⟨_, l, _⟩ := (mem_twist ..).mp k
        exact q.middle_uniq j l
      · cases k
    · cases h

theorem vertexComponent_low (s) (m : Slot → Bool) (ht) (hs : m s) :
    (q.vertexComponent (lo s) m ht).includeColors.slotWord s = q.localWord
      (lo s) ++ q.middle s := by
  rw [VertexOperation.slotWord_includeColors _ _ (show Incidence.Incident (lo s) s from .inl rfl)]
  change wrap (bridge _ _) (q.localWord _) (if m s then twist (bridge _ _) _ else []) = _
  simp [hs, wrap]

theorem vertexComponent_high (s) (m : Slot → Bool) (ht) :
    (q.vertexComponent (hi s) m ht).includeColors.slotWord s =
      (if m s then q.middle s else []) ++ q.localWord (hi s) := by
  rw [VertexOperation.slotWord_includeColors _ _ (show Incidence.Incident (hi s) s from .inr rfl)]
  change wrap (bridge _ _) (q.localWord _) (if m s then twist (bridge _ _) _ else []) = _
  split
  · rw [wrap, bridge_high, rev_mirror, ite_eq_left rfl, ← twist_mul, mirror_square, twist_one]
  · rw [wrap_empty, List.nil_append]

theorem uncoat {c : SignedColor} (q : SlotOperation (fun i => (a i).color) c.color) :
    ∃ r : VertexOperation a c, r.includeColors = q := by
  cases c with
  | band =>
    refine ⟨{
      vertexInput := none
      bandWord := q.middle
      core := by simp
      band := fun h => ⟨q.middle_band h, q.dest (q.mem_of_middle h), by nofun⟩
      nodup := q.linear_middle
      unique := q.middle_uniq
    }, ?_⟩
    apply SlotOperation.ext; funext s
    by_cases hs : s = 0
    · subst s
      rw [VertexOperation.slotWord_includeColors_P _ rfl, q.split_slotWord]
      rw [q.localWord_out (p := lo 0) (fun h => h), q.localWord_out (p := hi 0) (fun h => h)]
      simp
    · rw [SlotOperation.out _ hs, SlotOperation.out _ hs]
  | vertex p hp =>
    let m (p : Seam) (s : Slot) := decide (Incidence.Incident p s)
    have h (p s) : m p s → Incidence.Incident p s := of_decide_eq_true
    refine ⟨q.vertexComponent p (m p) (h p), ?_⟩
    apply SlotOperation.ext; funext s
    by_cases hs : Incidence.Incident p s

    · have hm : m p s := decide_eq_true hs
      conv => rhs; rw [q.split_slotWord]
      rcases hs with rfl|rfl
      · rw [q.vertexComponent_low _ _ _ hm,
          q.localWord_out (p := hi s) (lo_lt s).ne.symm, List.append_nil]
      · rw [q.vertexComponent_high, ite_eq_left hm,
          q.localWord_out (p := lo s) (lo_lt s).ne, List.nil_append]
    · rw [SlotOperation.out _ hs, SlotOperation.out _ hs]

def vertexRestriction (p : Seam) : VertexOperation a (vertex p) :=
  q.vertexComponent p (fun s => lo s == p) fun _ h => .inl (eq_of_beq h)

theorem vertexRestriction_low (s) :
    (q.vertexRestriction (lo s)).includeColors.slotWord s = q.localWord (lo s) ++ q.middle s :=
  q.vertexComponent_low _ _ _ (by simp)

theorem vertexRestriction_high (s) :
    (q.vertexRestriction (hi s)).includeColors.slotWord s = q.localWord (hi s) := by
  erw [vertexRestriction, q.vertexComponent_high]
  simp [(lo_lt s).ne]

theorem vertexRestriction_uses {p i} (h : i ∈ (q.vertexRestriction p).used) :
    a i = vertex p ∨ ∃ s t, lo s = p ∧ (i, t) ∈ q.middle s := by
  rcases h with h|⟨s,t,h⟩
  · exact .inl (q.vertexInput_some.mp h).2
  right
  change (i, t) ∈ (if (lo s == p) then twist (bridge p s) (q.middle s) else []) at h
  split at h
  · next e =>
    obtain ⟨_, k, _⟩ := (mem_twist ..).mp h
    exact ⟨s, _, eq_of_beq e, k⟩
  · cases h

theorem vertexRestriction_apart :
    CategoryTheory.DG.DisjointSupports fun p => (q.vertexRestriction p).used := by
  intro p p' i h k
  rcases q.vertexRestriction_uses h with e|⟨s,_,rfl,m⟩ <;>
    rcases q.vertexRestriction_uses k with e'|⟨r,_,rfl,m'⟩
  · exact vertex_inj (e.symm.trans e')
  · cases e.symm.trans (q.middle_band m')
  · cases e'.symm.trans (q.middle_band m)
  · rw [q.middle_uniq m m']

end SlotOperation

namespace GluingSquare

variable {x y : Inputs SignedColor}

theorem full_arrow (f : x.post VertexColor.color ⟶ y.post VertexColor.color) :
    ∃ g : x ⟶ y, changeOfColors.arrow g = f := by
  choose r hr using fun i : y.ι => SlotOperation.uncoat (a := x.color)
    (c := y.color i) (f.term i)
  refine ⟨⟨r, ?_⟩, Inputs.hom_ext hr⟩
  change CategoryTheory.DG.DisjointSupports (fun i => (r i).used)
  simp only [← VertexOperation.used_includeColors (q := r _), hr]
  exact f.disjointInputs

theorem factor_arrow (b : Bool) (f : x.post VertexColor.color ⟶ (Ambient b).toInputs) :
    ∃ g : x ⟶ (Vertices b).toInputs, changeOfColors.arrow g ≫ glueVertices b = f := by
  let q : SlotOperation (fun i => (x.color i).color) (.ambient b) := f.term ()
  let g : x ⟶ (Vertices b).toInputs :=
    ⟨fun i => q.vertexRestriction i, fun _ _ _ h k => Subtype.ext (q.vertexRestriction_apart h k)⟩
  refine ⟨g, ?_⟩
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [slotWord_glueVertices]

  change (q.vertexRestriction (lo s)).includeColors.slotWord s ++
    (if _h : hi s ∈ live b then (q.vertexRestriction (hi s)).includeColors.slotWord s else []) = q.slotWord s
  rw [q.vertexRestriction_low, q.vertexRestriction_high]
  conv => rhs; rw [q.split_slotWord]
  split
  · rfl
  · next h => rw [q.localWord_out h]

open OAI.CategoryTheory.DG (TermContext Active)

instance : rename.functor.Full where
  map_surjective {u v} f := by
    let U := ContextPresentation.ofCtx u
    let V := ContextPresentation.ofCtx v
    let U' := U.post VertexColor.color
    let V' := V.post VertexColor.color
    obtain ⟨g, h⟩ := full_arrow (x := U.toInputs) (y := V.toInputs) (U'.decode V' f)
    refine ⟨U.contextMap V g, ?_⟩
    change changeOfColors.rename.functor.map _ = _
    erw [← U.contextMap_post V changeOfColors, h, ContextPresentation.contextMap_decode]

abbrev bridgeHom (b : Bool) : rename.functor.obj (Vertices b).ctx ⟶ (Ambient b).ctx :=
  (Vertices' b).contextMap (Ambient b) (glueVertices b)

theorem bridge_active (b : Bool) : Active (bridgeHom b) :=
  ContextPresentation.act _ _ (total_glueVertices b)

theorem bridge_factor (b : Bool) (u : TermContext SignedColor)
    (f : rename.functor.obj u ⟶ (Ambient b).ctx) :
    ∃ g : u ⟶ (Vertices b).ctx, rename.functor.map g ≫ bridgeHom b = f := by
  let U := ContextPresentation.ofCtx u
  let U' := U.post VertexColor.color
  obtain ⟨g, h⟩ := factor_arrow (x := U.toInputs) b (U'.decode (Ambient b) f)
  refine ⟨U.contextMap (Vertices b) g, ?_⟩
  change changeOfColors.rename.functor.map _ ≫ (Vertices' b).contextMap (Ambient b)
    (glueVertices b) = _

  rw [← U.contextMap_post (Vertices b) changeOfColors]
  change U'.contextMap (Vertices' b) (changeOfColors.arrow g) ≫ (Vertices' b).contextMap (Ambient b)
    (glueVertices b) = _
  erw [← ContextPresentation.contextMap_comp, h, ContextPresentation.contextMap_decode]

end GluingSquare

end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Category Limits

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable (X : SplitDiagram (TermContext Color) DGCat)

namespace GluingSquare

abbrev Denominators := ∀ x, CategoryTheory.DG.Denominators ((signedColor X).obj x)

theorem burst : LiftsCuts rename.functor := rename.liftsCuts

theorem strike (b : Bool) : burst.WeaklyTerminal (bridgeHom b) :=
  fun x f _ => bridge_factor b x f

abbrev expandedDiagram := burst.fullImage X

abbrev showExpandedDiagram : expandedDiagram X ⟶ X := burst.incl X

abbrev toExpandedDiagram : signedColor X ⟶ signedColor (expandedDiagram X) := burst.inverse X

abbrev assembleVertices (b : Bool) :
    (signedColor X).obj (Vertices b).ctx ⟶ (expandedDiagram X).obj (Ambient b).ctx :=
  burst.toImage X (bridge_active b)

lemma surj_assembleVertices (b : Bool) : Function.Surjective (assembleVertices X b).obj :=
  burst.weaklyTerminal_surj X (bridge_active b) (strike b)

@[reassoc]
lemma assembleVertices_show (b : Bool) :
    assembleVertices X b ≫ (showExpandedDiagram X).app (Ambient b).ctx = fromVertices X b :=
  burst.toImage_incl X _

abbrev fromRaw {V : SplitDiagram (TermContext Color) DGCat} (f : expandedDiagram X ⟶ V) :
    signedColor X ⟶ signedColor V :=
  toExpandedDiagram X ≫ (burst.pull DGCat).map f

@[reassoc]
lemma assembleVertices_fromRaw {V : SplitDiagram (TermContext Color) DGCat}
    (f : expandedDiagram X ⟶ V) (b : Bool) :
    assembleVertices X b ≫ f.app (Ambient b).ctx =
      (fromRaw X f).app (Vertices b).ctx ≫ fromVertices V b := by
  change ((toExpandedDiagram X).app (Vertices b).ctx ≫ fromVertices (expandedDiagram X) b) ≫ _ = _
  rw [assoc, f.natural_totalMap, ← assoc]
  rfl

end GluingSquare

open GluingSquare

structure DiagramLocalization (S : GluingSquare.Denominators X) where
  V : SplitDiagram (TermContext Color) DGCat
  segal : V.Segal
  f : expandedDiagram X ⟶ V
  bij (y) : Function.Bijective (f.app y).obj
  on_signedColor (x) : Localizes (S x) (ho ((fromRaw X f).app x))
  on_ambient (b) :
    Localizes ((S (Vertices b).ctx).image (assembleVertices X b)) (ho (f.app (Ambient b).ctx))

namespace DiagramLocalization

variable {X} {S : GluingSquare.Denominators X} (p : DiagramLocalization X S)

abbrev localizeVertices : signedColor X ⟶ signedColor p.V := fromRaw X p.f

lemma bij_signedColor (x) : Function.Bijective (p.localizeVertices.app x).obj := by
  have bb : Function.Bijective ((toExpandedDiagram X).app x).obj :=
    ⟨fun _ _ e => congrArg Subtype.val e, fun i => ⟨i.1, rfl⟩⟩
  exact (p.bij _).comp bb

lemma south_surj (b) : Function.Surjective (fromVertices p.V b).obj := by
  have h : Function.Surjective (assembleVertices X b ≫ p.f.app (Ambient b).ctx).obj :=
    (p.bij _).surjective.comp (surj_assembleVertices X b)
  rw [assembleVertices_fromRaw] at h
  intro i
  obtain ⟨j, e⟩ := h i
  exact ⟨(p.localizeVertices.app (Vertices b).ctx).obj j, e⟩

end DiagramLocalization

class HasSegalLocalization : Prop where
  realize : ∀ Y : SplitDiagram (TermContext Color) DGCat, Y.Segal →
    ∀ T, Y.AdmitsLoc T →
    ∃ (V : SplitDiagram (TermContext Color) DGCat) (f : Y ⟶ V),
      V.Segal ∧ (∀ y, Function.Bijective (f.app y).obj) ∧
      (∀ y, Localizes (T y) (ho (f.app y)))

theorem DiagramLocalization.nonempty
    [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [CofCategory DGCat]
      [LeftProper DGCat] [HasDGLocalization] [TensorLocalizations]
    [HasSegalLocalization] {X} {S : GluingSquare.Denominators X} (seg : X.Segal)
      (h : (signedColor X).AdmitsLoc S) :
    Nonempty (DiagramLocalization X S) := by
  obtain ⟨V, f, v, b, l⟩ := HasSegalLocalization.realize (expandedDiagram X) (burst.segal seg)
    _ (burst.admitsLoc seg h)
  refine ⟨V, v, f, b, ?_, ?_⟩
  · intro x
    have g := (burst.inverse_localizes_iff h x (burst.weaklyTerminal_id x)
      (ho (f.app (rename.functor.obj x)))).mp (l _)
    rw [← ho_comp] at g
    exact g
  · intro t
    exact (burst.weaklyTerminal_localizes_iff h (bridge_active t) (strike t) _).mp (l _)

end SlotAction

end

end OAI.Geometry.ExoticSphere

/-! ## `DiagramLocalization` vacuum localization -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

private lemma iso_point {A : DGCat} {I : Type} (s : I → A.Obj)
    (p : 𝟙_ DGCat ⟶ DGCat.induced s) (q : 𝟙_ DGCat ⟶ A)
    (e : p ≫ DGCat.inducedInclusion s = q) :
    IsIso (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map
        (Under.homMk (DGCat.inducedInclusion s)
      (U := Under.mk p) (V := Under.mk q) e)) := by
  subst q
  exact IsIso.id (CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.obj (Under.mk p))

attribute [local instance] asGrammar LinearGrammar.hasInitialNullary

variable {C : Type} [LinearGrammar C]

private def inverse {X Y : SplitDiagram (TermContext C) CategoryTheory.BigradedDG.Morita.DGAlgebra}
    (f : X ⟶ Y) (h : ∀ x, IsIso (f.app x)) : Y ⟶ X where
  app x := inv (f.app x)
  natural {x y} _ hf := by
    rw [← cancel_mono (f.app y), assoc, assoc, IsIso.inv_hom_id, f.natural,
      IsIso.inv_hom_id_assoc, comp_id]
  unit _ := by rw [← f.unit, IsIso.inv_hom_id_assoc]

  split {x a b} _ _ _ := by
    rw [← cancel_mono (f.app a ⊗ₘ f.app b), assoc, assoc, tensorHom_comp_tensorHom,
      ← f.split, IsIso.inv_hom_id_assoc]
    simp

variable (X : SplitDiagram (TermContext Color) DGCat)

namespace GluingSquare

abbrev compareExpanded :=
  (expandedDiagram X).contextPoints.endAlgebraMap X.contextPoints (showExpandedDiagram X)

instance iso_compareExpanded (y : TermContext Color) : IsIso ((compareExpanded X).app y) :=
  iso_point (Subtype.val (p := burst.GeneratedObj X y))
    ((expandedDiagram X).contextPoints.point y) (X.contextPoints.point y)
    ((expandedDiagram X).contextPoints.compat X.contextPoints (showExpandedDiagram X) y)

def compareExpandedInv := inverse (compareExpanded X) (iso_compareExpanded X)

@[reassoc] lemma compareExpanded_compareExpandedInv (y) :
    (compareExpanded X).app y ≫ (compareExpandedInv X).app y = 𝟙 _ :=
  IsIso.hom_inv_id _

abbrev vertexRoots : Pointing (signedColor X) :=
  X.contextPoints.pull GluingSquare.rename.preservesSlots.toPreservesCuts

end GluingSquare
open GluingSquare

namespace DiagramLocalization
variable {X} {S : GluingSquare.Denominators X} (p : DiagramLocalization X S)

abbrev localizeExpanded := (expandedDiagram X).contextPoints.endAlgebraMap p.V.contextPoints p.f

def localizeVacuum : X.contextPoints.endAlgebra ⟶ p.V.contextPoints.endAlgebra :=
  compareExpandedInv X ≫ p.localizeExpanded

lemma faint_localizeVacuum (y) :
    (compareExpanded X).app y ≫ p.localizeVacuum.app y = p.localizeExpanded.app y :=
  compareExpanded_compareExpandedInv_assoc ..

abbrev localizeVertexVacuum : (vertexRoots X).endAlgebra ⟶ (vertexRoots p.V).endAlgebra :=
  (vertexRoots X).endAlgebraMap (vertexRoots p.V) p.localizeVertices

lemma localizeVacuum_signedColor (x) :
    p.localizeVacuum.app (GluingSquare.rename.functor.obj x) = p.localizeVertexVacuum.app x := by
  rw [← cancel_epi ((compareExpanded X).app _), faint_localizeVacuum]
  let y := GluingSquare.rename.functor.obj x
  let fa := ((expandedDiagram X).contextPoints.map X.contextPoints (showExpandedDiagram X)).app y
  let ta := ((vertexRoots X).map (vertexRoots p.V) p.localizeVertices).app x
  let za := ((expandedDiagram X).contextPoints.map p.V.contextPoints p.f).app y
  change CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map za =
    CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map fa ≫
    CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map ta
  rw [← CategoryTheory.BigradedDG.Morita.DGAlgebra.endAlg.map_comp]
  apply congrArg
  apply Under.UnderMorphism.ext
  exact (burst.incl_inverse_assoc X x (p.f.app y)).symm

end DiagramLocalization
end SlotAction

end

end OAI.Geometry.ExoticSphere
