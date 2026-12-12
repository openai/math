import OAI.Geometry.Skein.CollaredCut.ExcisionCriterion
import OAI.Geometry.Skein.CollaredCut.TransverseFamilies
import OAI.Topology.PrismDescent.Refinement

/-!
Operations on cut pieces are identified with global operations satisfying the level tests. This
verifies the local criterion for spatial excision up to Morita equivalence.
-/

/-! ## Spatial excision -/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra OAI.CategoryTheory.DG
open EnhancedSewing PhasedTangle
open Set Function
variable {h : PhaseMode} {P : Topology.Prism} {G : CutCollar h}

namespace FullOperation
open SpatialAlgebra.Index SpatialAlgebra.Envelope CutDiagram
variable {a : DiskTest h}

lemma full_read {X : Envelope (allSignatures h)} (f : X ⟶ CutDiagram.uncut G P) (i) :
    i ∈ (operations f.underlying (0 : Fin 1)).used := by
  obtain ⟨j, hj⟩ := (active_iff _).mp f.active i
  rwa [show j = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..] at hj

def read (f : a.testObject ⟶ CutDiagram.uncut G P) : FullOperation G a P :=
  ⟨operations f.underlying (0 : Fin 1), full_read f⟩

lemma read_bijective :
    Bijective (read (a := a) (G := G) (P := P)) := by
  constructor
  · rintro ⟨⟨p, F⟩, k⟩ ⟨⟨q, G'⟩, l⟩ e
    have eq : p = q := Quiver.Hom.unop_inj (Topology.Prism.ext fun _ => Topology.Prism.unit_eq ..)
    subst q
    refine ActiveCat.Hom.ext (Index.ext rfl fun i => ?_)
    rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..]
    exact congrArg operation e
  · intro x
    exact ⟨⟨_, active_intoSingleton a.testObject.underlying
      (Topology.Prism.const P Topology.Prism.unit.point) (c := G.target P) x.operation
      (eq_univ_of_forall x.full)⟩, rfl⟩

def reader (G : CutCollar h) (a : DiskTest h) :
    G.sweep ⋙ a.testObject.representable ⟶ plots G a where
  app _ := ↾read
  naturality _ _ r := ConcreteCategory.hom_ext _ _ fun f =>
    FullOperation.ext (operations_comp_step f.underlying r.unop (0 : Fin 1))

instance reader_iso (G : CutCollar h) (a : DiskTest h) : IsIso (reader G a) := by
  have i (p) : IsIso ((reader G a).app p) :=
    (isIso_iff_bijective _).mpr (read_bijective (P := p.unop) (G := G) (a := a))
  exact NatIso.isIso_of_isIso_app _

variable (x : FullOperation G a P)

def CompatibleWithCut (l : LabeledScale (G.LabelFamily P)) :=
  (∀ i, x.Avoids (l.cutScale.height i)) ∧ G.Strict x.field l

lemma passesAll_iff (s : CutScale) :
    (straightAvoidance G a).PassesAll (CutScale.finiteLevelSets.set s) x ↔
      ∃ b, x.CompatibleWithCut ⟨s, b⟩ := by
  constructor
  · intro k
    choose b d using fun i => (k _ (mem_range_self i)).2
    exact ⟨b, fun i => (k _ (mem_range_self i)).1, d⟩
  · rintro ⟨b, avoid, d⟩ _ ⟨i, rfl⟩
    exact ⟨avoid i, _, d i⟩

lemma CompatibleWithCut.equates {Q : Topology.Prism} {y : FullOperation G a Q}
    {l : LabeledScale (G.LabelFamily P)} {m : LabeledScale (G.LabelFamily Q)}
    (hx : x.CompatibleWithCut l) (hy : y.CompatibleWithCut m)
    (r : Q ⟶ P) (e : x.pull r = y) (z : l.cutScale ⟶ m.cutScale) (i) :
    (l.label (z.atPos i)).pull r = m.label i := by
  subst y
  have k := hx.2 (z.atPos i)
  rw [z.equal] at k
  exact Label.ext (congrFun ((k.pre r).uniq (hy.2 i)))

end FullOperation

namespace CutDiagram
open FullOperation SpatialAlgebra.Envelope SpatialAlgebra.Index

/-- Exact image on names, single note. -/
lemma cut_say {ι : Type} [Finite ι] {l : LabeledScale (G.LabelFamily P)}
    {b : ι → Color (allSignatures h) P} (w : Operation b (G.target P))
    (use : ∀ i, i ∈ w.used)
    (c : G.Cut l w.op) (x : ObjectFamily (G.target P)) :
    x ∈ range w.evaluate ↔ G.Strict (fun p => (x.get p).field) l := by
  refine Iff.trans ?_ (c.range_piecewiseSmooth w.operationFamily.pp x.pp)
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun p i => (m i).get p, fun i => (m i).pp, fun _ => rfl⟩
  · rintro ⟨u, pp, e⟩
    exact ⟨fun i => ⟨fun p => u p ⟨i, use i⟩, pp _⟩, ObjectFamily.ext e⟩

variable (D : CutDiagram G) (l : LabeledScale (G.LabelFamily P))

lemma mem_cutRange_iff (x : ObjectTuple (uncut G P).underlying) :
    x ∈ range (actOnObjects (D.cutMap P l).underlying) ↔
      G.Strict (fun p => ((x (0 : Fin 1)).get p).field) l := by
  have c := cut_say (operations (D.cutMap P l).underlying (0 : Fin 1)) (full_read (D.cutMap P l))
    (D.cut P l) (x (0 : Fin 1))
  refine Iff.trans ?_ c
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, e⟩
    exact ⟨m, funext fun i => by
      rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..]
      exact e⟩

lemma cutMap_field (p : P) :
    (operations (D.cutMap P l).underlying (0 : Fin 1)).supportRegion p = (G.cutLocus l.cutScale)ᶜ :=
  (D.cut P l).cover p

variable {a : DiskTest h}

lemma lifts_iff (f : a.testObject ⟶ uncut G P) :
    (∃ g, g ≫ D.cutMap P l = f) ↔ (read f).CompatibleWithCut l := by
  have : IsIso (D.cutMap P l).underlying.base := IsIso.id _
  rw [ReflectedTrace.factors_iff a.objectTuple (fun _ => CoverMaps.connected_diskCylinder),
      D.mem_cutRange_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro k i p y hy
    specialize k (0 : Fin 1) p
    erw [cutMap_field] at k
    exact (k hy) ⟨(y, _), ⟨i, rfl⟩, rfl⟩
  · intro k i p
    rw [show i = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) ..]
    erw [cutMap_field]
    rintro _ hz ⟨⟨y, t⟩, ⟨j, e⟩, rfl⟩
    change _ = t at e
    subst t
    exact k j p y hz

lemma unique_compatibleLabeling (a : DiskTest h) (g g' : a.testObject ⟶ (D.fiberDiagram P).obj l)
    (e : read (g ≫ D.cutMap P l) = read (g' ≫ D.cutMap P l)) :
    g = g' := by
  have : IsIso (D.cutMap P l).underlying.base := IsIso.id _
  exact ReflectedTrace.cancel a.objectTuple (fun _ => CoverMaps.connected_diskCylinder.toNonempty)
    (D.cutMap P l) (read_bijective.1 e)

end CutDiagram

/-- Discrete comparison criterion via unique lifting after selecting an element. -/
lemma matches_of_full_and_faithful {I J : Type} [SmallCategory I] [SmallCategory J]
    {X : I ⥤ Type} {Y : J ⥤ Type} {u : I ⥤ J}
    (f : X ⟶ u ⋙ Y)
    (faith : ∀ {i j}, Injective (u.map (X := i) (Y := j)))
    (inj : ∀ i, Injective (f.app i))
    (surj : Surjective (mapElements u f).obj)
    (full : ∀ {i j} (x : X.obj i) (y : X.obj j) (r : u.obj i ⟶ u.obj j),
      Y.map r (f.app i x) = f.app j y → ∃ g, u.map g = r) :
    DiscreteHocolimEquiv u f := by
  have : (mapElements u f).Faithful :=
    ⟨fun e => CategoryTheory.Functor.Elements.Hom.ext (faith (congrArg CategoryTheory.Functor.Elements.Hom.hom e))⟩
  have : (mapElements u f).Full := by
    constructor
    rintro @⟨i, x⟩ @⟨j, y⟩ ⟨r, e⟩
    obtain ⟨g, rfl⟩ := full x y r e
    exact ⟨⟨g, inj j ((f.naturality_apply g x).trans e)⟩, rfl⟩
  have : (mapElements u f).EssSurj :=
    ⟨fun y => let ⟨x, e⟩ := surj y; ⟨x, ⟨eqToIso e⟩⟩⟩
  have : (mapElements u f).IsEquivalence := { }
  exact DiscreteHocolimEquiv.of_homotopyFinal (.right_adjoint _)

namespace CutDiagram
open FullOperation SpatialAlgebra.Envelope OAI.CategoryTheory.DG.Grothendieck
  _root_.CategoryTheory.Functor

def scalesIn (G : CutCollar h) : Label.labelSpace G ⥤ ParamIndex CutScale where
  obj i := (i.fiber.cutScale, i.base)
  map r := (r.fiber.drop, r.base)
  map_id _ := CategoryTheory.Prod.hom_ext (Subsingleton.elim ..) rfl
  map_comp _ _ := CategoryTheory.Prod.hom_ext (Subsingleton.elim ..) rfl

lemma faithful_scalesIn {i j : Label.labelSpace G} :
    Injective ((scalesIn G).map (X := i) (Y := j)) :=
  fun _ _ e => Grothendieck.ext (congrArg (·.2) e) (Subsingleton.elim ..)

variable (D : CutDiagram G) (a : DiskTest h)

abbrev operationMap :
    D.totalDiagram ⋙ a.testObject.representable ⟶ projection _ ⋙ plots G a :=
  whiskerRight D.closeAll a.testObject.representable ≫ whiskerLeft (projection _) (reader G a)

lemma compatibility (i : Label.labelSpace G) (x : a.testObject ⟶ D.totalDiagram.obj i) :
    CompatibleWithCut ((D.operationMap a).app i x) i.fiber :=
  (D.lifts_iff i.fiber (x ≫ D.closeAll.app i)).mp ⟨x, rfl⟩

def scalesInMap :
    D.totalDiagram ⋙ a.testObject.representable ⟶ scalesIn G ⋙ (straightAvoidance G a).testDiagram
      CutScale.finiteLevelSets where
  app i := ↾fun x => ⟨_, (passesAll_iff _ _).mpr ⟨_, D.compatibility a i x⟩⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext ((D.operationMap a).naturality_apply f x)

lemma matches_scalesIn :
    DiscreteHocolimEquiv (scalesIn G) (Y := (straightAvoidance G a).testDiagram
        CutScale.finiteLevelSets) (D.scalesInMap a) := by
  refine matches_of_full_and_faithful _ (@faithful_scalesIn _ _) ?_ ?_ ?_
  · intro i x y e
    have k := congrArg Subtype.val e
    exact D.unique_compatibleLabeling i.fiber a x y k
  · rintro @⟨⟨s, p⟩, x, hx⟩
    obtain ⟨f, rfl⟩ := read_bijective.2 x
    obtain ⟨b, lic⟩ := (passesAll_iff _ s).mp hx
    obtain ⟨g, rfl⟩ := (D.lifts_iff ⟨s, b⟩ f).mpr lic
    exact ⟨.mk (obj := ⟨p, ⟨s, b⟩⟩) g, rfl⟩
  · intro i j x y r e
    have k := congrArg Subtype.val e
    exact ⟨⟨r.2, r.1, CompatibleWithCut.equates _ (D.compatibility a i x)
          (D.compatibility a j y) r.2.unop k r.1⟩, rfl⟩

lemma narrowTest (tips : FramedDisk.HasShrinkHomotopies) :
    MatchesRepresentable a.testObject (projection _) D.closeAll := by
  have := Topology.PrismDescent.descent
  exact (DiscreteHocolimEquiv.post_iff (Resolves.iso (reader G a))).mp
    ((D.matches_scalesIn a).trans (straightAvoidance_matches tips G a))

end CutDiagram

theorem localExcisionTest (tips : FramedDisk.HasShrinkHomotopies) (h : PhaseMode) :
    LocalExcisionTest h :=
  fun D a => D.narrowTest a tips

variable {F : GlobalDiagram h}

/-- Spatial excision (Morita). -/
theorem excises (tips : FramedDisk.HasShrinkHomotopies) (r : RespectsDiskTests F) (s : IsLocal F) :
    Excises F.activeCat :=
  LocalExcisionTest.excises (localExcisionTest tips h) r s

end

end OAI.Geometry.Skein.CollaredCut
