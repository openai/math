import OAI.CategoryTheory.DG.CoversOfContexts
import OAI.CategoryTheory.DG.Displayed.SmallSubcategory
import OAI.CategoryTheory.DG.PresheafRealization
import OAI.CategoryTheory.DG.PrismWeights
import OAI.CategoryTheory.DG.SimplicialHomotopy.LocalSystems
import OAI.Geometry.Skein.DecorationDescent.NullaryObjects

/-!
Compatibility over finite powers of the decorations descends trace data to the underlying spatial
diagram.
-/

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable (T)

abbrev powerEnvelope := ActiveCat (PowerIndex T (𝟭 _))

abbrev projection := forgetEnv T (𝟭 _)

variable (x : ActiveCat (Index (plain U)))

def fiberObject (i : FiniteNonempty) : powerEnvelope T :=
  ⟨i, (level T i).liftIndex x.underlying⟩

def fiberMap {i j : FiniteNonempty} (f : i ⟶ j) : fiberObject T x i ⟶ fiberObject T x j :=
  ⟨transitionArrow T (𝟭 _) f ((level T i).liftIndex x.underlying),
   Grothendieck.active_lift (shift T (𝟭 _)) f ((level T i).liftIndex x.underlying)⟩

lemma pullDiagram_projection {i j : FiniteNonempty} (f : i ⟶ j) :
    (projection T).map (DecorationDescent.fiberMap T x f) = 𝟙 x :=
  ActiveCat.Hom.ext (transitionArrow_forgetPower T (𝟭 _) f ((level T i).liftIndex x.underlying))

def fiberDiagram : FiniteNonempty ⥤ CostructuredArrow (projection T) x where
  obj i := CostructuredArrow.mk (Y := fiberObject T x i) (𝟙 _)
  map f :=
    CostructuredArrow.homMk (DecorationDescent.fiberMap T x f)
      ((comp_id _).trans (pullDiagram_projection T x f))
  map_id _ := rfl
  map_comp {i _ _} f g := CostructuredArrow.hom_ext _ _
    (ActiveCat.Hom.ext (transitionArrow_comp T (𝟭 _) f g ((level T i).liftIndex x.underlying)).symm)

variable (c : CostructuredArrow (projection T) x) {i j : FiniteNonempty}

def fiberDiagramHom (i : FiniteNonempty) :
    (c ⟶ (fiberDiagram T x).obj i) ≃
      ((i.Carrier → c.left.underlying.base.Carrier) × (level T i).envLifts c.hom) where
  toFun g := (g.left.underlying.base.reindex,
    ⟨⟨g.left.underlying.fiber, (Grothendieck.active_iff _).mp g.left.active⟩,
      ((comp_id _).symm.trans (CostructuredArrow.w g))⟩)
  invFun t :=
    CostructuredArrow.homMk ⟨⟨⟨t.1⟩, t.2.val.underlying⟩,
      (Grothendieck.active_iff _).mpr t.2.val.active⟩ ((comp_id _).trans t.2.prop)
  left_inv _ := rfl
  right_inv _ := rfl

def underFiberDiagram (i : FiniteNonempty) :
    (c ⟶ (fiberDiagram T x).obj i) ≃
      (i.Carrier → c.left.underlying.base.Carrier × T.envLifts c.hom) :=
  (fiberDiagramHom T x c i).trans <|
  (Equiv.prodCongr (Equiv.refl _) (T.envPowerLifts _ _)).trans <|
    (Equiv.arrowProdEquivProdArrow ..).symm

lemma underFiberDiagram_val (g : c ⟶ (fiberDiagram T x).obj i) (t : i.Carrier) :
    (underFiberDiagram T x c i g t).2.val.underlying =
      (T.nth t).change.map g.left.underlying.fiber := rfl

lemma underFiberDiagram_nat (g : c ⟶ (fiberDiagram T x).obj i) (f : i ⟶ j) :
    underFiberDiagram T x c j (g ≫ (fiberDiagram T x).map f) =
      underFiberDiagram T x c i g ∘ f.reindex := by
  funext t
  dsimp only [Function.comp_apply]
  refine Prod.ext rfl (Subtype.ext (ActiveCat.Hom.ext ?_))
  rw [underFiberDiagram_val, underFiberDiagram_val]
  exact congrArg ((T.nth t).change.map)
    (comp_id ((reindexPower T f).change.map g.left.underlying.fiber))

lemma fiberDiagram_final (a : T.Ample) : HomotopyFinal (fiberDiagram T x) :=
  fun b =>
    FiniteNonempty.aspheric_restrictHistory _ b (underFiberDiagram T x b)
      (underFiberDiagram_nat T x b)
      (Classical.arbitrary _, (a.envLifts b.hom).some)

lemma fiberDiagram_restrictHistory (a : T.Ample) :
    CommaTest.Left (transitions T (𝟭 _)) (projection T) :=
  fun y => ⟨FiniteNonempty, inferInstance, fiberDiagram T _, y.underlying.base, rfl,
    FiniteNonempty.aspheric, fiberDiagram_final T _ a, fun _ _ _ => ⟨rfl, rfl⟩⟩

universe v u

lemma fiberDiagram_depicts (C : Type u) [Category.{v} C] [Relative C]
    [Saturated C] [PointwiseConservative C] [ExtendsLeft C] [Finality C] [FlatSections C]
      (a : T.Ample) :
    LocalDiagramEquiv C (transitions T (𝟭 _)) ⊥ (projection T) := by
  refine (fiberDiagram_restrictHistory T a).localDiagramEquiv
    (fun y => ⟨fiberObject T y FiniteNonempty.lone, rfl⟩)
    (fun Y => ⟨fun _ => inverts_bot Y, fun _ => ?_⟩)
  intro x y f hf
  induction hf using transition_cases with
  | step g x =>
    let y : powerEnvelope T := ⟨⟨_, x⟩⟩
    let z := (projection T).obj y
    change WeakEq (Y.map ((projection T).map (DecorationDescent.fiberMap T z g)))
    erw [pullDiagram_projection, Y.map_id]
    exact WeakEq.id _

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {A : CylinderAlgebra h} {o : PrismExtension A}

variable (c : TraceCondition o R)

def restrictHistory (d : DecorationMap R T) {x : LocalDiagrams T}
    (a : (d.traceCondition c).AdmissibleHistory x) : c.AdmissibleHistory ((restrict d).obj x) :=
  ⟨d.history a.history, a.proof⟩

lemma restrictHistory_injective (d : DecorationMap R T) (x : LocalDiagrams T) :
    Function.Injective (restrictHistory c d (x := x)) :=
  fun _ _ e => TraceCondition.AdmissibleHistory.ext (d.history_injective
      (congrArg TraceCondition.AdmissibleHistory.history e))

variable {T' : Decorations U}

lemma kept_cart (d : DecorationMap R T) (e : DecorationMap T T') (x : LocalDiagrams T')
    (a : History o x.val) :
    (d.history (e.history a)).PreservedBy ((d.seq e).history a)
      (OverMap.restrictMap d (OverMap.cartesianLift e x)).val := by
  rw [← d.history_seq]
  exact History.PreservedBy.id _

lemma allow_restrictComposedHistory (d : DecorationMap R T) (e : DecorationMap T T')
    (x : LocalDiagrams T') (a : History o x.val) :
    (d.traceCondition c).allow ((restrict e).obj x).prop (e.history a) ↔
      ((d.seq e).traceCondition c).allow x.prop a :=
  c.invariant (OverMap.restrictMap d (OverMap.cartesianLift e x)).prop (kept_cart ..)

def restrictComposedHistory (d : DecorationMap R T) (e : DecorationMap T T') {x : LocalDiagrams T'}
    (a : ((d.seq e).traceCondition c).AdmissibleHistory x) :
    (d.traceCondition c).AdmissibleHistory ((restrict e).obj x) :=
  ⟨e.history a.history, (allow_restrictComposedHistory c d e x _).mpr a.proof⟩

def PreservesTrace {x y : LocalDiagrams R} (f : x ⟶ y) (a : c.AdmissibleHistory x)
    (b : c.AdmissibleHistory y) :
    Prop :=
  a.history.PreservedBy b.history f.val

lemma preservesTrace_restrictHistory (d : DecorationMap R T) {x y : LocalDiagrams T} (f : x ⟶ y)
    (a : (d.traceCondition c).AdmissibleHistory x) (b : (d.traceCondition c).AdmissibleHistory y) :
    PreservesTrace c ((restrict d).map f) (restrictHistory c d a) (restrictHistory c d b) ↔
      PreservesTrace (d.traceCondition c) f a b :=
  d.kept_iff ..

lemma preservesTrace_restrictComposedHistory (d : DecorationMap R T) (e : DecorationMap T T')
    {x y : LocalDiagrams T'} (f : x ⟶ y)
    (a : ((d.seq e).traceCondition c).AdmissibleHistory x)
    (b : ((d.seq e).traceCondition c).AdmissibleHistory y) :
    PreservesTrace (d.traceCondition c) ((restrict e).map f) (restrictComposedHistory c d e a)
      (restrictComposedHistory c d e b) ↔
      PreservesTrace ((d.seq e).traceCondition c) f a b :=
  e.kept_iff ..

lemma preservesTrace_cart (d : DecorationMap R T) (e : DecorationMap T T')
    {x : LocalDiagrams T'} (a : ((d.seq e).traceCondition c).AdmissibleHistory x) :
    PreservesTrace c (OverMap.restrictMap d (OverMap.cartesianLift e x))
      (restrictHistory c d (restrictComposedHistory c d e a)) (restrictHistory c (d.seq e) a) :=
  kept_cart d e x a.history

section

variable {x y z : LocalDiagrams R} {f : x ⟶ y} {g : y ⟶ z}
variable {a : c.AdmissibleHistory x} {b : c.AdmissibleHistory y} {u : c.AdmissibleHistory z}

lemma first (p : PreservesTrace c f a b) :
    PreservesTrace c (f ≫ g) a u ↔ PreservesTrace c g b u :=
  ⟨fun e => ((c.flat.pre ⟨p⟩ rfl).2 ⟨e⟩).choose.down, History.PreservedBy.comp p⟩

lemma last (q : PreservesTrace c g b u) :
    PreservesTrace c (f ≫ g) a u ↔ PreservesTrace c f a b :=
  ⟨fun e => ((c.flat.post ⟨q⟩ rfl).2 ⟨e⟩).choose.down, fun p => History.PreservedBy.comp p q⟩

lemma preservesTrace_both {a' : c.AdmissibleHistory x} {b' : c.AdmissibleHistory y}
    (p : PreservesTrace c f a b) (q : PreservesTrace c f a' b') :
    a = a' ↔ b = b' :=
  ⟨by rintro rfl; exact TraceCondition.AdmissibleHistory.ext (History.PreservedBy.above p q),
   by rintro rfl; exact TraceCondition.AdmissibleHistory.ext (History.PreservedBy.below p q)⟩

end

lemma preservesTrace_cross {T'' : Decorations U}
    (d : DecorationMap R T) (e : DecorationMap T T') (s : DecorationMap T' T'')
    {x : LocalDiagrams T''} (a : (((d.seq e).seq s).traceCondition c).AdmissibleHistory x) :
    PreservesTrace c (OverMap.restrictMap d (OverMap.cross e s x))
      (restrictHistory c d (restrictComposedHistory c d (e.seq s) a))
      (restrictHistory c (d.seq e) (restrictComposedHistory c (d.seq e) s a)) := by
  apply (last c (preservesTrace_cart c (d.seq e) s a)).mp
  have eq : OverMap.restrictMap d (OverMap.cross e s x) ≫
      OverMap.restrictMap (d.seq e) (OverMap.cartesianLift s x) =
        OverMap.restrictMap d (OverMap.cartesianLift (e.seq s) x) :=
    FullSubcat.hom_ext (SplitDiagram.Hom.ext (funext (fun _ => id_comp _)))
  rw [eq]
  exact preservesTrace_cart c d (e.seq s) a

/-! ## Lifting leaves -/

lemma ample_power (a : T.Ample) (ι : Type) : (T.power ι).Ample := by
  intro P κ b c z i
  obtain ⟨f, h⟩ := a z i
  exact ⟨fun p _ => f p, fun _ => h⟩

lemma lift_shot (a : T.Ample) {P : Topology.Prism} {x y : Color (plain U) P}
    (f : SpatialAlgebra.Unary x y) :
    ∃ g : SpatialAlgebra.Unary (T.sortOf x) (T.sortOf y), (SpatialAlgebra.forgetDecoration T).unary g = f :=
  ⟨⟨f.op, f.pp, fun i => (a f i).choose, fun i => (a f i).choose_spec⟩, rfl⟩

lemma lift_history (a : T.Ample) (x : SpatialAlgebra.Diagram (plain U)) :
    Function.Surjective ((SpatialAlgebra.forgetDecoration T).history (o := o) (F := x)) := by
  rintro ⟨e, h⟩
  obtain ⟨e, rfl⟩ := (SpatialAlgebra.forgetDecoration T).surjective_pullTrace e
  refine ⟨⟨e, ?_⟩, rfl⟩
  intro P x y f
  obtain ⟨g, u⟩ := lift_shot a f
  rw [← u]
  exact ((SpatialAlgebra.forgetDecoration T).pullTrace_accurate e).mp h g

lemma lift_leaf (a : T.Ample) (d : DecorationMap R T) (x : LocalDiagrams (plain U)) :
    Function.Surjective (restrictComposedHistory c d (SpatialAlgebra.forgetDecoration T) (x := x)) := by
  rintro ⟨e, h⟩
  obtain ⟨e, rfl⟩ := lift_history a x.val e
  exact ⟨⟨e, (allow_restrictComposedHistory c d _ x e).mp h⟩, rfl⟩

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable {A : CylinderAlgebra h} {o : PrismExtension A}
variable (c : TraceCondition o R) (r : DecorationMap R T)

/-- Restriction to R. All changes of level occur strictly over R. -/
def restrictTotal : (powerDiagram T).Total ⥤ LocalDiagrams R where
  obj x := (restrict (diagonalMap r x.base)).obj x.val
  map {x y} a := OverMap.restrictMap (e := reindexPower T a.base) (z := y.val) (diagonalMap r x.base) a.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev levelCriterion (i : FiniteNonempty) := (diagonalMap r i).traceCondition c

abbrev Trace (x : (powerDiagram T).Total) := (levelCriterion c r x.base).AdmissibleHistory x.val

def image (x : (powerDiagram T).Total) :
    DecorationDescent.Trace c r x → c.AdmissibleHistory ((restrictTotal r).obj x) :=
  restrictHistory c (diagonalMap r x.base)

open OAI.CategoryTheory.DG.Displayed

def RespectsTrace {x y : (powerDiagram T).Total} (f : x ⟶ y) (a : DecorationDescent.Trace c r x)
    (b : DecorationDescent.Trace c r y) :
    Prop :=
  PreservesTrace c ((restrictTotal r).map f) (image c r x a) (image c r y b)

lemma respectsTrace_vertical {i : FiniteNonempty} {x y} (f : (powerDiagram T).Hom (𝟙 i) x y) (a b) :
    RespectsTrace c r (totalHom f) a b ↔ PreservesTrace (levelCriterion c r i) (under T f) a b :=
  preservesTrace_restrictHistory c (diagonalMap r i) (under T f) a b

def traceDecoration : (powerDiagram T).Marking where
  Mark := DecorationDescent.Trace c r
  Compatible := RespectsTrace c r
  id _ := History.PreservedBy.id _
  cancelLeft {_ _ _ f g} := DecorationDescent.first c (f := (restrictTotal r).map f) (g := (restrictTotal r).map g)
  cancelRight {_ _ _ f g} := last c (f := (restrictTotal r).map f) (g := (restrictTotal r).map g)
  src f a := ⟨_, (respectsTrace_vertical c r f a _).mpr (TraceCondition.sends (under T f) a).down⟩
  tgt f b := ⟨_, (respectsTrace_vertical c r f _ b).mpr (TraceCondition.pullArrow (under T f) b).down⟩

abbrev traceDiagram := (traceDecoration c r).addMarks

lemma traceDiagram_cart : (traceDiagram c r).HasPrecartesianLifts :=
  (traceDecoration c r).preCartesian fun {i _} f y b =>
    ⟨_, _, _, preCart T f y, preservesTrace_cart c (diagonalMap r i) (reindexPower T f) b⟩

def traceAtLevel (i : FiniteNonempty) :
    (traceDiagram c r).FiberCat i ⥤ (levelCriterion c r i).Solutions where
  obj x := ⟨x.val.1, x.val.2⟩
  map f := ⟨_, ⟨(respectsTrace_vertical c r f.val _ _).mp f.prop⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def toTraceFiber (i : FiniteNonempty) :
    (levelCriterion c r i).Solutions ⥤ (traceDiagram c r).FiberCat i where
  obj x := ⟨⟨x.base, x.val⟩⟩
  map f := ⟨OverMap.vertical f.base, (respectsTrace_vertical c r _ _ _).mpr f.val.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma traceAtLevel_zigzagEquivalence (i : FiniteNonempty) :
    ZigzagEquivalence (traceAtLevel c r i) :=
  ⟨toTraceFiber c r i, .refl _, .refl _⟩

variable {J : Type} [SmallCategory J] (p : J ⥤ FiniteNonempty)

abbrev criterion := (SpatialAlgebra.forgetDecoration R).traceCondition c

def liftTrace {x : LocalDiagrams (plain U)} (a : (criterion c).AdmissibleHistory x) :
    (traceDecoration c r).LiftMarking ((readAll T p).obj x) where
  app j := restrictComposedHistory c (diagonalMap r (p.obj j)) (erase T (p.obj j)) a
  respects {i j} f :=
    preservesTrace_cross c (diagonalMap r (p.obj i)) (reindexPower T (p.map f)) (erase T (p.obj j)) a

lemma traceDecoration_compatible {x y : LocalDiagrams (plain U)} (f : x ⟶ y)
    (a : (criterion c).AdmissibleHistory x) (b : (criterion c).AdmissibleHistory y) (j : J) :
    (traceDecoration c r).Compatible (totalHom (((readAll T p).map f).app j))
      ((liftTrace c r p a).app j) ((liftTrace c r p b).app j) ↔
    PreservesTrace (criterion c) f a b :=
  (respectsTrace_vertical ..).trans
    (preservesTrace_restrictComposedHistory c (diagonalMap r (p.obj j)) (erase T (p.obj j)) f a b)

def liftSections :
    (criterion c).series.DisplayedFunctor ((traceDecoration c r).markedLifts p) (readAll T p) where
  obj := liftTrace c r p
  map e := ⟨fun j => (traceDecoration_compatible c r p _ _ _ j).mpr e.down⟩
  map_id' _ _ := Subsingleton.elim ..
  map_comp' _ _ _ := Subsingleton.elim ..

def traceSection : (criterion c).Solutions ⥤ (traceDiagram c r).FunctorLift p :=
  (liftSections c r p).total ⋙ (traceDecoration c r).assemble p

lemma traceSection_snip :
    traceSection c r (𝟭 _) ⋙ (traceDiagram c r).restrictSection p = traceSection c r p := rfl

lemma liftMarking_ext_at [IsPreconnected J] {s : (powerDiagram T).FunctorLift p}
    (a b : (traceDecoration c r).LiftMarking s) (j : J) (e : a.app j = b.app j) : a = b := by
  have img (x) : Function.Injective (image c r x) :=
    restrictHistory_injective c (diagonalMap r x.base) x.val
  have eq := induct_on_objects {i | a.app i = b.app i} (j₀ := j) e (fun f =>
    (img _).eq_iff.symm.trans
      ((preservesTrace_both c (a.respects f) (b.respects f)).trans (img _).eq_iff))
  cases a; cases b; cases funext eq; rfl

variable [IsConnected J]

lemma liftTrace_complete (h : T.Ample) :
    (liftSections c r p).FiberwiseEquivalence where
  bijective_map := by
    intro x y f a b
    let j : J := Classical.arbitrary _
    exact ⟨Function.injective_of_subsingleton _, fun u =>
      ⟨⟨(traceDecoration_compatible c r p _ _ _ j).mp (u.down j)⟩, Subsingleton.elim ..⟩⟩
  essentiallySurjective {x} y := by
    let j : J := Classical.arbitrary _
    obtain ⟨a, e⟩ := lift_leaf c (ample_power h _) (diagonalMap r (p.obj j)) x (y.app j)
    cases liftMarking_ext_at c r p (liftTrace c r p a) y j e
    exact ⟨a, ⟨((traceDecoration c r).markedLifts p).id' _ rfl⟩⟩

lemma traceSection_zigzagEquivalence (h : T.Ample) (w : ZigzagEquivalence (readAll T p)) :
    ZigzagEquivalence (traceSection c r p) :=
  ((liftTrace_complete c r p h).zigzagEquivalence
      ((traceDecoration c r).markedLifts_groupoidalBifibration p) w).comp
    ((traceDecoration c r).zigzagEquivalence_assemble p)

theorem descend_from
    (h : T.Ample) (level : ∀ i, DiagramConnected (levelCriterion c r i).Solutions)
    (base : ZigzagEquivalence (readAll T (𝟭 _)))
    (stock : ∀ V : SmallDisplayed FiniteNonempty, V.HasPrecartesianLifts →
      (∀ i, Aspheric (V.FiberCat i)) → ZigzagEquivalence (readAll T V.fst)) :
    DiagramConnected (criterion c).Solutions := by
  have := FiniteNonempty.aspheric.connected
  have w := traceSection_zigzagEquivalence c r _ h base
  refine w.diagramConnected_of (diagramConnected_sections _ (traceDiagram_cart c r)
    (fun i => (traceAtLevel_zigzagEquivalence c r i).diagramConnected_of (level i)) ?_)
  intro V s a
  have := ((s.homotopyFinal a).aspheric_iff.mpr FiniteNonempty.aspheric).connected
  apply w.right_iff.mp
  rw [traceSection_snip]
  exact traceSection_zigzagEquivalence c r _ h (stock V s a)

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

variable (T)
open OAI.CategoryTheory.DG.Displayed

def levelFunctor : powerEnvelope T ⥤ FiniteNonempty where
  obj x := x.underlying.base
  map f := f.underlying.base
  map_id _ := rfl
  map_comp _ _ := rfl

variable (V : Displayed.{0, 0, 0, 0} FiniteNonempty)

abbrev pullback := V.pull (levelFunctor T)

lemma pullback_cart (h : V.HasPrecartesianLifts) : (pullback T V).HasPrecartesianLifts :=
  fun f y => h f.underlying.base y

def pullbackStalk (x) : (pullback T V).FiberCat x ≌ V.FiberCat x.underlying.base where
  functor := {
    obj y := ⟨y.val⟩
    map f := f
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  inverse := {
    obj y := ⟨y.val⟩
    map f := f
    map_id _ := rfl
    map_comp _ _ := rfl
  }
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := id_comp _

def swap : ActiveCat (PowerIndex T V.fst) ⥤ (pullback T V).Total where
  obj x := ⟨⟨⟨x.underlying.base.base, x.underlying.fiber⟩⟩, x.underlying.base.val⟩
  map f := ⟨⟨⟨f.underlying.base.base, f.underlying.fiber⟩, f.active⟩, f.underlying.base.val⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def unswap : (pullback T V).Total ⥤ ActiveCat (PowerIndex T V.fst) where
  obj x := ⟨⟨⟨x.base.underlying.base, x.val⟩, x.base.underlying.fiber⟩⟩
  map f := ⟨⟨⟨f.base.underlying.base, f.val⟩, f.base.underlying.fiber⟩, f.base.active⟩
  map_id _ := rfl
  map_comp _ _ := rfl

lemma swap_covers : AsphericCover (swap T V) := by
  let e : ActiveCat (PowerIndex T V.fst) ≌ (pullback T V).Total :=
    { functor := swap T V
      inverse := unswap T V
      unitIso := Iso.refl _
      counitIso := Iso.refl _
      functor_unitIso_comp _ := id_comp _ }
  have : (swap T V).IsEquivalence := e.isEquivalence_functor
  exact AsphericCover.of_full_faithful (swap T V) (fun x => ⟨e.inverse.obj x, rfl⟩)

universe v u

lemma localDiagramEquiv_of_aspheric (C : Type u) [Category.{v} C] [Relative C]
    [Saturated C] [PointwiseConservative C] [ExtendsLeft C] [Finality C] [FlatSections C]
    [ExtendsRight C]
    (a : T.Ample) (h : V.HasPrecartesianLifts) (m : ∀ i, Aspheric (V.FiberCat i)) :
    LocalDiagramEquiv C (transitions T V.fst) ⊥ (forgetEnv T V.fst) :=
  let d := HasPrecartesianLifts.localDiagramEquiv (W := pullback T V) (pullback_cart T V h)
    (fun x => (aspheric_iff_of_equivalence (pullbackStalk T V x)).mpr (m _))
    C _ (trace_id T (𝟭 _))
  let d₂ := (swap_covers T V).localDiagramEquiv_inverseImage C
    ((transitions T (𝟭 _)).inverseImage (pullback T V).fst)
    (fun x => trace_id T (𝟭 _) x.base)
  let both := d₂.comp (d.comp (fiberDiagram_depicts T C a))
  both

end

end OAI.Geometry.Skein.DecorationDescent

namespace OAI.Geometry.Skein.DecorationDescent

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category Functor

open OAI.CategoryTheory.DG SpatialAlgebra PhasedTangle EnhancedSewing CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {R T : Decorations U}

open Limits

variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [HasLimitsOfSize.{0, 0} DGCat]
  [MatchingAcyclicity DGCat] [CofibrantUnit DGCat] [CofCategory DGCat] [LeftProper DGCat]

lemma read_depicted (T : Decorations U) {J : Type} [SmallCategory J]
    (p : J ⥤ FiniteNonempty) (a : Aspheric J)
    (d : LocalDiagramEquiv SmallSSet (transitions T p) ⊥ (forgetEnv T p)) :
    ZigzagEquivalence (readAll T p) :=
  let localSpaceEquiv_profile := (PrismAction.localSpaceEquiv_trivialAction ..).mpr d
  let depicts := localSpaceEquiv_profile.transfer (C := DGCat) (PrismAction.compatibleJoin_trivialAction _)
  let mild :=
    (nullaryInitial_forgetDecoration T p a).initialLan (C := DGCat) (asphericNullary_powerIndex T p)
      (TotalContext.asphericNullary _)
  let light := (SplitPrismAction.constant _).prismExtension DGCat (trim T p).preservesSlots mild
  let j := a.nonempty.some
  readAll_zigzagEquivalence T p (light.zigzagEquivalence (P := IsLocal) depicts
    (fiberwiseLocal_weInvariant T p) (fun _ _ => PrismAction.isLocal_trivialAction _)
      (fiberwiseLocal_local T p) (pullDiagram_fiberwiseLocal T p)
      (fun Y _ h => (restrictIso_isLocal T p Y j).mp (h.1 j)))

theorem descend {A : CylinderAlgebra h} {o : SpatialAlgebra.PrismExtension A}
    (c : TraceCondition o R)
    (r : DecorationMap R T) (a : T.Ample)
    (level : ∀ (ι : Type) [Finite ι] [Nonempty ι],
      DiagramConnected (((r.seq (T.replicate ι)).traceCondition c).Solutions)) :
    DiagramConnected (((SpatialAlgebra.forgetDecoration R).traceCondition c).Solutions) :=
  descend_from c r a (fun i => level i.Carrier)
    (read_depicted T _ FiniteNonempty.aspheric (fiberDiagram_depicts T SmallSSet a))
    (fun V h m => read_depicted T _
      ((h.homotopyFinal m).aspheric_iff.mpr FiniteNonempty.aspheric)
      (localDiagramEquiv_of_aspheric T V SmallSSet a h m))

end

end OAI.Geometry.Skein.DecorationDescent
