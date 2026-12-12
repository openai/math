import OAI.Geometry.Skein.SpatialAlgebra.InterpolationOfLifts

/-!
Replacing spatial contexts by diagrams of disk contexts reduces descent to diskwise data.
-/

namespace OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PhasedTangle OAI.Topology.HermitianLine OAI.CategoryTheory.DG EnhancedSewing
  _root_.CategoryTheory Category

variable {I : Type} [SmallCategory I] {h : PhaseMode} {y : I ⥤ GlobalEnvelope h}

abbrev base : GlobalEnvelope h ⥤ Topology.Prismᵒᵖ := Envelope.base _

abbrev diskContext (y : I ⥤ GlobalEnvelope h) (i : I) (a : DiskTest .lifted) :=
  (diskList h a).row (base.obj (y.obj i))

structure DiskResolution (y : I ⥤ GlobalEnvelope h) where
  index : I
  diskTest : DiskTest .lifted
  diskMap : diskContext y index diskTest ⟶ y.obj index
  vertical : base.map diskMap = 𝟙 _

namespace DiskResolution

abbrev diskSource (l : DiskResolution y) := diskContext y l.index l.diskTest

@[ext] structure Hom (l m : DiskResolution y) where
  baseMap : l.index ⟶ m.index
  fiberMap : l.diskSource ⟶ m.diskSource
  comm : fiberMap ≫ m.diskMap = l.diskMap ≫ y.map baseMap

instance : SmallCategory (DiskResolution y) where
  Hom := Hom
  id _ := ⟨𝟙 _, 𝟙 _, by rw [id_comp, y.map_id, comp_id]⟩
  comp f g := ⟨f.baseMap ≫ g.baseMap, f.fiberMap ≫ g.fiberMap, by
    rw [assoc, g.comm, ← assoc, f.comm, assoc, y.map_comp]⟩
  id_comp f := Hom.ext (id_comp _) (id_comp _)
  comp_id f := Hom.ext (comp_id _) (comp_id _)
  assoc f g k := Hom.ext (assoc ..) (assoc ..)

def out (y : I ⥤ GlobalEnvelope h) : DiskResolution y ⥤ I where
  obj := index
  map f := f.baseMap

def feed (y : I ⥤ GlobalEnvelope h) : DiskResolution y ⥤ GlobalEnvelope h where
  obj := diskSource
  map f := f.fiberMap

def eval (y : I ⥤ GlobalEnvelope h) : feed y ⟶ out y ⋙ y where
  app := diskMap
  naturality _ _ := Hom.comm

variable {l m : DiskResolution y}

lemma along (f : l ⟶ m) : base.map f.fiberMap = base.map (y.map f.baseMap) := by
  have d := congrArg base.map f.comm
  erw [base.map_comp, base.map_comp, l.vertical, m.vertical, id_comp, comp_id] at d
  exact d

lemma base_feed (y : I ⥤ GlobalEnvelope h) : feed y ⋙ base = out y ⋙ y ⋙ base := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => ?_)
  simp only [eqToHom_refl, comp_id, id_comp]
  exact along f

lemma cocart (f : l ⟶ m) (c : Cocart base f.fiberMap) : Cocart (out y) f where
  ext {n} {g k} e d := by
    change g.baseMap = k.baseMap at d
    exact Hom.ext d (c.ext (congrArg Hom.fiberMap e) (by rw [along, along, d]))
  exists_lift {n} g a e := by
    change f.baseMap ≫ a = g.baseMap at e
    obtain ⟨p, v, w⟩ := c.exists_lift g.fiberMap ((base.map (y.map a) : _))
      (by erw [along, along, ← base.map_comp, ← y.map_comp, e])
    refine ⟨⟨a, p, c.ext ?_ ?_⟩, Hom.ext e v, rfl⟩
    · rw [← assoc, v, g.comm, ← assoc, f.comm, assoc]
      erw [← y.map_comp, e]
    · erw [base.map_comp, base.map_comp, n.vertical, m.vertical, comp_id, id_comp, w]

open Opposite

structure Factor (y : I ⥤ GlobalEnvelope h) (i : I) (a : DiskTest .lifted) {p : Topology.Prismᵒᵖ}
    (b : (diskList h a).row p ⟶ y.obj i) where
  up : diskContext y i a ⟶ y.obj i
  vertical : base.map up = 𝟙 _
  factors : (diskList h a).constantRow.map (base.map b) ≫ up = b

instance (i : I) (a : DiskTest .lifted) {p : Topology.Prismᵒᵖ}
    (b : (diskList h a).row p ⟶ y.obj i) : Nonempty (Factor y i a b) := by
  have c : Cocart base ((diskList h a).constantRow.map (base.map b)) := Envelope.cocart_step ..
  obtain ⟨u, e, d⟩ := c.exists_lift b (𝟙 _) (by rw [comp_id]; rfl)
  exact ⟨⟨u, d, e⟩⟩

section
variable (y : I ⥤ GlobalEnvelope h) (i : I) (a : DiskTest .lifted) {p : Topology.Prismᵒᵖ}
    (b : (diskList h a).row p ⟶ y.obj i)

def factor : Factor y i a b := Classical.ofNonempty

def atop : DiskResolution y := ⟨i, a, _, (factor y i a b).vertical⟩

abbrev half : (diskList h a).row p ⟶ (atop y i a b).diskSource :=
  (diskList h a).constantRow.map (base.map b)

lemma half_cocart : Cocart base (half y i a b) := Envelope.cocart_step ..

@[reassoc] lemma half_diskMap : half y i a b ≫ (atop y i a b).diskMap = b :=
  (factor y i a b).factors

end

lemma universal {x : GlobalEnvelope h} (k : x ⟶ l.diskSource) (c : Cocart base k)
    (r : l.index ⟶ m.index) (v : x ⟶ m.diskSource)
    (d : (k ≫ l.diskMap) ≫ y.map r = v ≫ m.diskMap) :
    ∃! f : l ⟶ m, k ≫ f.fiberMap = v ∧ f.baseMap = r := by
  have b := congrArg base.map d
  erw [base.map_comp, base.map_comp, base.map_comp, l.vertical, m.vertical, comp_id, comp_id] at b
  obtain ⟨p, hp, w⟩ := c.exists_lift v _ b
  refine ⟨⟨r, p, c.ext ?_ ?_⟩, ⟨hp, rfl⟩, fun f hf => Hom.ext hf.2
    (c.ext (hf.1.trans hp.symm) (show base.map f.fiberMap = base.map p by rw [along,hf.2,w]))⟩
  · rw [← assoc, hp, ← assoc, d]
  · erw [base.map_comp, base.map_comp, m.vertical, l.vertical, id_comp, comp_id, w]

variable (l) {j : I}

abbrev push (r : l.index ⟶ j) :=
  atop y j l.diskTest (l.diskMap ≫ y.map r)

def transition (r : l.index ⟶ j) : l ⟶ l.push r :=
  ⟨r, _, half_diskMap y j l.diskTest (l.diskMap ≫ y.map r)⟩

lemma pass_transition (r : l.index ⟶ j) : Cocart base (l.transition r).fiberMap :=
  half_cocart ..

def hoist (y : I ⥤ GlobalEnvelope h) (n : PrismAction I) : n.CocartesianLift (out y) where
  obj z := z.1.push (n.ray z.1.index z.2)
  insertion z := z.1.transition (n.ray z.1.index z.2)
  cocart z := cocart _ (z.1.pass_transition _)
  «over» _ := Iso.refl _
  fac _ := comp_id _

lemma high (hy : Envelope.HasPrismExtension y) : Envelope.HasPrismExtension (feed y) := by
  obtain ⟨n, r, s⟩ := hy
  refine ⟨_, (DiskResolution.hoist y n).preservesLift.compatibleJoin r,
      (Envelope.commutesWithPrisms_iff ..).mpr
    ⟨?_, fun _ _ => pass_transition ..⟩⟩
  erw [base_feed]
  exact (DiskResolution.hoist y n).preservesLift.commutes.comp
    ((Envelope.commutesWithPrisms_iff ..).mp s).1

end DiskResolution

lemma high_forgetFunctor {y : I ⥤ GlobalEnvelope .lifted} (hy : Envelope.HasPrismExtension y) :
    Envelope.HasPrismExtension (y ⋙ forgetFunctor) := by
  obtain ⟨n, r, s⟩ := hy
  rw [Envelope.commutesWithPrisms_iff] at s
  refine ⟨n, r, (Envelope.commutesWithPrisms_iff ..).mpr ⟨s.1, fun i p => ?_⟩⟩
  change Cocart _ (forgetFunctor.map (y.map _))
  have c := s.2 i p
  generalize y.map (n.ray i p) = f at c ⊢
  have k := Envelope.cocart_step (y.obj i) (base.map f).unop
  obtain ⟨g, d, e⟩ := k.exists_lift f (𝟙 _) (by rw [comp_id];rfl)
  have := (k.right (d.symm ▸ c)).isIso (by rw [e];infer_instance)
  erw [← d, forgetFunctor.map_comp, forgetFunctor_step]
  exact (Envelope.cocart_step ..).comp (Cocart.iso ..)

section
variable (P : ObjectProperty I) (closed : ∀ {i j : I}, (i ⟶ j) → P i → P j)
include closed

private def hoist (n : PrismAction I) : n.CocartesianLift P.ι where
  obj z := ⟨_, closed (n.ray z.1.1 z.2) z.1.2⟩
  insertion z := ⟨n.ray z.1.1 z.2⟩
  cocart _ := {
    ext _ d := P.ι.map_injective d
    exists_lift _ a e := ⟨⟨a⟩, P.ι.map_injective e, rfl⟩ }
  «over» _ := Iso.refl _
  fac _ := comp_id _

lemma high_closed (hy : Envelope.HasPrismExtension y) : Envelope.HasPrismExtension (P.ι ⋙ y) := by
  obtain ⟨n, r, s⟩ := hy
  rw [Envelope.commutesWithPrisms_iff] at s
  exact ⟨_, (hoist P closed n).preservesLift.compatibleJoin r,
      (Envelope.commutesWithPrisms_iff ..).mpr
    ⟨(hoist P closed n).preservesLift.commutes.comp s.1, fun _ _ => s.2 _ _⟩⟩

end

section
variable {J : Type} [SmallCategory J]

lemma represented {X : I ⥤ Type} {Y : J ⥤ Type}
    (u : I ⥤ J) (f : X ⟶ u ⋙ Y)
    (repr : ∀ (j : J) (y : Y.obj j),
      ∃ (i : I) (x : X.obj i) (r : j ⟶ u.obj i), Y.map r y = f.app i x ∧
        ∀ (i' : I) (x' : X.obj i') (r' : j ⟶ u.obj i'), Y.map r' y = f.app i' x' →
          ∃! k, X.map k x = x' ∧ r ≫ u.map k = r') :
    DiscreteHocolimEquiv u f := by
  apply DiscreteHocolimEquiv.of_homotopyFinal
  rintro @⟨j, y⟩
  obtain ⟨i, x, r, h, H⟩ := repr j y
  let c : StructuredArrow (D := Y.Elements) (Y.elementsMk j y : Y.Elements) (mapElements u f) :=
    StructuredArrow.mk (C := X.Elements) (Y := (X.elementsMk i x : X.Elements)) ⟨r, h⟩
  have aux (d) : Nonempty (Unique (c ⟶ d)) := by
    obtain ⟨k, ⟨w, v⟩, un⟩ := H d.right.1 d.right.2 d.hom.1 d.hom.2
    exact ⟨⟨⟨StructuredArrow.homMk ⟨k, w⟩ (CategoryTheory.Functor.Elements.Hom.ext v)⟩, fun f =>
      StructuredArrow.hom_ext _ _ (CategoryTheory.Functor.Elements.Hom.ext
        (un f.right.1 ⟨f.right.2, congrArg CategoryTheory.Functor.Elements.Hom.hom (StructuredArrow.w f)⟩))⟩⟩
  let uid (d) := (aux d).some
  have := (Limits.IsInitial.ofUnique c).hasInitial
  exact .initial _

end

namespace DiskResolution
open Functor

lemma narrow (y : I ⥤ GlobalEnvelope h) (a : DiskTest .lifted) (p : Topology.Prismᵒᵖ) :
    Envelope.MatchesRepresentable ((diskList h a).row p) (out y) (eval y) := by
  apply represented
  intro i b
  refine ⟨atop y i a b, half y i a b, 𝟙 _, ?_, ?_⟩
  · change b ≫ y.map (𝟙 i) = _
    erw [y.map_id, comp_id]
    exact (half_diskMap ..).symm
  · intro m v r d
    obtain ⟨f, ⟨e, h⟩, un⟩ := universal (m := m) _ (half_cocart y i a b) r v
      (by erw [half_diskMap]; exact d)
    exact ⟨f, ⟨e, (id_comp _).trans h⟩,
      fun g hg => un g ⟨hg.1, (id_comp _).symm.trans hg.2⟩⟩

attribute [local instance] DGCat.relativeDK

lemma hocolimEquiv_eval {F : GlobalDiagram h} (t : RespectsDiskTests F) (hy : Envelope.HasPrismExtension y) :
    HocolimEquiv (out y) (Y := y ⋙ F.activeCat) (ho (whiskerRight (eval y) F.activeCat)) := by
  refine t.narrow (high hy) hy _ _ fun a => ?_
  obtain ⟨b, e⟩ := all_diskList a
  change Envelope.MatchesRepresentable ((underlyingList a).row (.op Topology.Prism.unit)) _ _
  rw [← e]
  exact narrow y b (.op Topology.Prism.unit)

end DiskResolution

namespace SignatureList
open DiskResolution

variable (B : SignatureList .lifted)

abbrev BareResolution := DiskResolution B.forgetPhase.constantRow

def Liftable : ObjectProperty B.BareResolution :=
  fun l => IsLiftable (x := (underlyingList l.diskTest).row l.index) (y := B.row l.index) l.diskMap

abbrev Nonliftable : ObjectProperty B.BareResolution := fun l => ¬ B.Liftable l

abbrev LiftablePart := B.Liftable.FullSubcategory

lemma same {l m : B.BareResolution} (f : l ⟶ m) : B.Liftable l ↔ B.Liftable m := by
  let n := constantTuple l.diskTest l.index
  have hp := isLiftable_underlyingList n m.diskTest m.index f.fiberMap
  refine (isLiftable_thenStep n (y := B.row l.index) l.diskMap f.baseMap.unop).symm.trans ?_
  change IsLiftable (x := (underlyingList l.diskTest).row l.index) (y := B.row m.index)
    (l.diskMap ≫ B.forgetPhase.constantRow.map f.baseMap) ↔ _
  rw [← f.comm]
  exact hp.leads n _

abbrev liftableEvaluation := B.Liftable.ι ⋙ feed _

lemma high_liftableEvaluation : Envelope.HasPrismExtension B.liftableEvaluation :=
  high_closed B.Liftable (fun f => (B.same f).mp) (high B.forgetPhase.hasPrismExtension)

variable {x : GlobalEnvelope .lifted}

def diskMapTo (n : ObjectTuple x.underlying) :
    B.liftableEvaluation ⋙ (forgetFunctor.obj x).representable ⟶
      (B.Liftable.ι ⋙ out _) ⋙ (B.liftableMaps x).toFunctor where
  app l := ↾fun g =>
    ⟨g ≫ l.1.diskMap, ((isLiftable_underlyingList n l.1.diskTest l.1.index g).leads n _).mpr l.2⟩
  naturality _ _ f := by
    refine ConcreteCategory.ext_apply fun g => Subtype.ext ?_
    change (g ≫ f.1.fiberMap) ≫ _ = (g ≫ _) ≫ _
    rw [assoc, f.1.comm, assoc]
    rfl

lemma diskMapTo_matches (a : DiskTest .lifted) (p : Topology.Prismᵒᵖ) :
    DiscreteHocolimEquiv _ (B.diskMapTo (constantTuple a p)) := by
  apply represented
  rintro i ⟨b, h⟩
  let l := atop B.forgetPhase.constantRow i a (p := p) b
  let k := half B.forgetPhase.constantRow i a (p := p) b
  have pos : B.Liftable l :=
    ((isLiftable_underlyingList (constantTuple a p) a i k).leads (constantTuple a p) (z := B.row i) l.diskMap).mp (by
      erw [half_diskMap];exact h)
  refine ⟨⟨l, pos⟩, k, 𝟙 _, Subtype.ext ?_, ?_⟩
  · change b ≫ B.forgetPhase.constantRow.map (𝟙 _) = k ≫ l.diskMap
    erw [B.forgetPhase.constantRow.map_id, comp_id, half_diskMap]
  · rintro ⟨m, _⟩ v r d
    obtain ⟨f, ⟨e, h⟩, un⟩ := universal (m := m) k (half_cocart ..) r v
      (by erw [half_diskMap]; exact congrArg Subtype.val d)

    exact ⟨⟨f⟩, ⟨e, (id_comp _).trans h⟩, fun g hg =>
      B.Liftable.ι.map_injective (un g.1 ⟨hg.1, (id_comp _).symm.trans hg.2⟩)⟩

abbrev PhaseResolution := DiskResolution B.twistedRow

def forgetObject (l : B.PhaseResolution) : B.BareResolution where
  index := l.index.2
  diskTest := l.diskTest
  diskMap := forgetFunctor.map l.diskMap
  vertical := l.vertical

def forgetMap {l m : B.PhaseResolution} (f : l ⟶ m) : B.forgetObject l ⟶ B.forgetObject m :=
  ⟨f.baseMap.2, forgetFunctor.map f.fiberMap, by
    change forgetFunctor.map _ ≫ forgetFunctor.map _ = forgetFunctor.map _ ≫ _
    erw [← forgetFunctor.map_comp, f.comm, forgetFunctor.map_comp, twistedRow_forgetFunctor]⟩

def drop : B.PhaseResolution ⥤ B.BareResolution where
  obj := B.forgetObject
  map := B.forgetMap
  map_id l := by
    refine DiskResolution.Hom.ext rfl ?_
    exact forgetFunctor.map_id l.diskSource
  map_comp f g := by
    refine DiskResolution.Hom.ext rfl ?_
    exact forgetFunctor.map_comp f.fiberMap g.fiberMap

def descent : B.PhaseResolution ⥤ B.LiftablePart :=
  B.Liftable.lift B.drop (fun l => isLiftable_forgetFunctor l.diskMap)

abbrev forgetEvaluation : feed B.twistedRow ⋙ forgetFunctor ⟶ B.descent ⋙ B.liftableEvaluation :=
  𝟙 (feed B.twistedRow ⋙ forgetFunctor)

open Functor

lemma test_square (n : ObjectTuple x.underlying) :
    whiskerLeft (feed B.twistedRow) (forgetful x) ≫
      Envelope.testMap (forgetFunctor.obj x) B.descent B.forgetEvaluation ≫
        whiskerLeft B.descent (B.diskMapTo n) =
    Envelope.testMap x (out _) (eval B.twistedRow) ≫ whiskerLeft (out _) (B.liftProjection x) := by
  refine NatTrans.ext (funext fun l => ConcreteCategory.ext_apply fun g => Subtype.ext ?_)
  change (forgetFunctor.map g ≫ 𝟙 _) ≫ forgetFunctor.map l.diskMap = forgetFunctor.map
    (g ≫ l.diskMap)
  erw [comp_id, forgetFunctor.map_comp]

theorem narrow_forgetEvaluation (vent : B.NoCompactChamberInteriorComponent) (a : DiskTest .lifted)
    (p : Topology.Prismᵒᵖ) :
    Envelope.MatchesRepresentable (forgetFunctor.obj ((underlyingList a).row p)) B.descent
      B.forgetEvaluation := by
  have s :=
    resolves_slots (constantTuple a p) (feed B.twistedRow) (high B.hasPrismExtension_twistedRow)
    (fun l => ⟨l.diskTest, l.index.2, rfl⟩)
  unfold Envelope.MatchesRepresentable
  apply ((B.diskMapTo_matches a p).before_iff _ _).mp
  apply (DiscreteHocolimEquiv.pre_iff s).mp
  erw [test_square]
  exact DiscreteHocolimEquiv.trans (narrow B.twistedRow a p) (matchesD_liftProjection
      (constantTuple a p) vent)

attribute [local instance] DGCat.relativeDK

theorem descent_gives {F : GlobalDiagram .bare} (t : RespectsDiskTests F) (vent : B.NoCompactChamberInteriorComponent) :
    PreservesHocolim B.descent (B.liftableEvaluation ⋙ F.activeCat) := by
  have narrow (a : DiskTest .bare) :
      Envelope.MatchesRepresentable a.testObject B.descent B.forgetEvaluation := by
    obtain ⟨b, e⟩ := lifts_pan a
    rw [← e]
    exact B.narrow_forgetEvaluation vent b (.op Topology.Prism.unit)
  have m :=
    t.narrow (high_forgetFunctor (high B.hasPrismExtension_twistedRow)) B.high_liftableEvaluation
      B.descent B.forgetEvaluation narrow
  dsimp only [forgetEvaluation] at m
  erw [whiskerRight_id, ho_id] at m
  exact m

end SignatureList

end

end OAI.Geometry.Skein.SpatialAlgebra.PhaseOrbit
