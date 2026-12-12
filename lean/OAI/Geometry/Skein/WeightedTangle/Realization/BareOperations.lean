import OAI.Geometry.Skein.SpatialAlgebra.Restriction
import OAI.Geometry.Skein.WeightedTangle.InputLifting

/-!
Unweighted operations give comparison arrows between the bare and weighted evaluations at weight
zero.
-/

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

def evaluatedArrow {g : SiteFamily P} (t : Fin 0 → SiteFamily P)
    {z : ∀ p, RegularTangle (g.s p)} (h : RegularTanglePlot z)
    (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (z p).profile) :
    MovingOp t g where
  dom := ∅
  admissibleOp p := .null _ (z p)
  plot := RegularOpPlot.null _ g.plot h
  finiteNonzeroFibers := dry

abbrev constantSweep (t : ∀ i, WeightedTangle.Site (L i)) (z : RegularTangle s)
    (h : WeightedTangle.FiniteNonzeroFibers z.profile) :
    StationaryOp t s :=
  evaluatedArrow _ (.const z) (fun _ => h)

variable {t : ∀ i, WeightedTangle.Site (L i)} {z : RegularTangle s}

lemma join_w (A : StationaryOp t s) (x : ∀ i, ClosedTerm X True (t i)) :
    (A.join x).profile = A.regularOp.profile := by
  rw [StationaryOp.join, Term.plug_profile]
  exact (congrArg _ (funext fun i => Fin.elim0 i.val)).trans (A.term X).paste_empty

lemma constantSweep_join (h : WeightedTangle.FiniteNonzeroFibers z.profile)
    (x : ∀ i, ClosedTerm X True (t i)) :
    (constantSweep t z h).join x = .of X z := by
  apply ClosedTerm.ext (join_w _ _)
  rw [StationaryOp.join, Term.plug_marks, iUnion_of_empty, union_empty]
  rfl

lemma eq_constantSweep (h : WeightedTangle.FiniteNonzeroFibers z.profile) {A : StationaryOp t s}
    {x : ∀ i, ClosedTerm X True (t i)} (e : A.join x = .of X z) :
    A = constantSweep t z h := by
  refine PartialOp.ext _ _ (Set.ext fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i) ?_
  intro p
  rw [Topology.Prism.unit_eq p Topology.Prism.unit.point]
  exact (join_w ..).symm.trans (congrArg Term.profile e)

def blankEntry (S : SectionSystem.{w} SiteContexts) (t : ∀ i, WeightedTangle.Site (L i)) :
    S.LiftedObject (inputContext t) :=
  (enter S t fun i => Fin.elim0 i).choose

lemma blankSlot (t : ∀ i, WeightedTangle.Site (L i)) : IsEmpty (Slot (inputContext t)) :=
  inferInstanceAs (IsEmpty (Fin 0))

lemma blank_strikes (e e' : S.LiftedObject (inputContext t)) :
    ∃ u, S.src u = e ∧ S.dst u = e' :=
  let ⟨u, h, k, _⟩ :=
    lift_inputs S t e e' (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  ⟨u, h, k⟩

lemma nilUp : ∀ {x : ∀ i, ClosedTerm X True (t i)} {e u}, E.Up d x e u :=
  ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

lemma placementMap_eq {J : DGCat} {u v : BundledGrassmannHom J} {x}
    (p : CommutesAtSource (.one x) u v) :
    u = v := by
  have e : v.src = x := p.topRight
  exact (BundledGrassmannHom.compTotal_one _).symm.trans <| p.w.trans (by rw [← e,BundledGrassmannHom.one_compTotal])

lemma opIso_blank (q : OperationEvaluation E d) (A : StationaryOp t s)
    (x y : ∀ i, ClosedTerm X True (t i)) (e g : S.LiftedObject (inputContext t)) (u v) :
    q.opIso A x e u = q.opIso A y g v := by
  obtain rfl : x = y := Subsingleton.elim ..
  obtain ⟨b, rfl, rfl⟩ := blank_strikes e g
  have k := q.stable A (x := x) b (u := u) (v := v) nilUp nilUp (fun i => Fin.elim0 i)
  rw [S.send_arrowVal b (.of_isEmpty (blankSlot t)), S.blank b (blankSlot t),
      BundledGrassmannHom.map_one] at k
  exact placementMap_eq k

abbrev voidInputContext (i : Fin 0) : WeightedTangle.Site (Fin.elim0 i) :=
  Fin.elim0 i

variable (q : OperationEvaluation E d)

def nullaryValue (z : RegularTangle s) (h : WeightedTangle.FiniteNonzeroFibers z.profile) :
    BundledGrassmannHom (categoryAt S s) :=
  q.opIso (constantSweep voidInputContext z h) (fun i => Fin.elim0 i)
    (blankEntry S voidInputContext)
    (fun i => Fin.elim0 i)

lemma opIso_nullaryValue (h : WeightedTangle.FiniteNonzeroFibers z.profile) (A : StationaryOp t s)
    {x : ∀ i, ClosedTerm X True (t i)} (j : A.join x = .of X z)
    (e : S.LiftedObject (inputContext t)) (u) :
    q.opIso A x e u = nullaryValue q z h := by
  rw [eq_constantSweep h j]
  have k : (Fin.elim0 : Fin 0 → Manifold.Collars.CollaredPiece 2) = L := Subsingleton.elim ..
  subst L
  have f : voidInputContext = t := Subsingleton.elim ..
  subst t
  exact opIso_blank ..

lemma opIso_constantSweep (h : WeightedTangle.FiniteNonzeroFibers z.profile)
    (x : ∀ i, ClosedTerm X True (t i)) (e : S.LiftedObject (inputContext t)) (u) :
    q.opIso (constantSweep t z h) x e u = nullaryValue q z h :=
  opIso_nullaryValue q h _ (constantSweep_join h x) ..

lemma nullaryValue_isoFromTo (z : RegularTangle s)
    (h : WeightedTangle.FiniteNonzeroFibers z.profile) (e : S.LiftedObject (inputContext t)) :
    IsoFromTo (nullaryValue q z h)
      (S.objectVal (S.push e (constantSweep t z h).arrow)) (E.eval (.of X z)) := by
  have c := q.isoFromTo (constantSweep t z h) (x := fun i => Fin.elim0 i) (e := e)
    (u := fun i => Fin.elim0 i) nilUp
  rwa [opIso_constantSweep, constantSweep_join] at c

lemma finite_at_weightZero (a : DecoratedTangle b) :
    WeightedTangle.FiniteNonzeroFibers (RegularTangle.weightZero a).profile := by
  intro c n
  rw [RegularTangle.weightZero_weightZero a c n, support_zero]
  exact finite_empty

abbrev bareValue (a : DecoratedTangle b) := nullaryValue q (.weightZero a) (finite_at_weightZero a)

section
variable {g : SiteFamily P} (t : Fin 0 → SiteFamily P)
    {z : ∀ p, RegularTangle (g.s p)} (h : RegularTanglePlot z)
    (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (z p).profile)

abbrev underlyingFamily : SpatialAlgebra.ObjectFamily g.asPlot.showColor :=
  ⟨fun p => (z p).all, h.all g.plot⟩

lemma actOnObjects_evaluatedArrow (n) :
    SpatialAlgebra.actOnObjects (Realization.project.totalMap.map (Families.operationArrow
          (evaluatedArrow t h dry))) n =
    (underlyingFamily h).singleton := by
  funext i
  apply SpatialAlgebra.ObjectFamily.ext
  intro p
  change ((evaluatedArrow t h dry).admissibleOp p).pack.insert _ = (z p).all
  rw [evaluatedArrow]
  dsimp
  rw [RegularOp.pack_null]
  rfl

end

variable {n : ℕ} {R : Fin n → Manifold.Collars.CollaredPiece 2} {v : ∀ i, WeightedTangle.Site (R i)}
    (w : ∀ i, RegularTangle (v i)) (dry : ∀ i, WeightedTangle.FiniteNonzeroFibers (w i).profile)

abbrev inputs (w : ∀ i, RegularTangle (v i)) (X : Labels) (i) :
    ClosedTerm X True (v i) := .of X (w i)

private lemma apartConstantSweep :
    DisjointSupports fun i => (constantSweep voidInputContext (w i) (dry i)).dom :=
  fun _ _ j => Fin.elim0 j

def nullaryEntry (S : SectionSystem.{w} SiteContexts) : S.LiftedObject (inputContext v) :=
  S.push (blankEntry S voidInputContext)
    (castList (fun i => constantSweep voidInputContext (w i) (dry i)) (apartConstantSweep w dry))

lemma loaded :
    E.Up d (inputs w X) (nullaryEntry w dry S) (fun i => nullaryValue q (w i) (dry i)) where
  hasFiniteFibers i := fun _ => dry i
  leg i := by
    rw [nullaryEntry, slotVal_castList]
    exact nullaryValue_isoFromTo ..

lemma nullaryEntry_opIso (A : StationaryOp v s) (h : WeightedTangle.FiniteNonzeroFibers z.profile)
    (j : A.join (inputs w X) = .of X z) :
    q.opIso A (inputs w X) (nullaryEntry w dry S)
      (fun i => nullaryValue q (w i) (dry i)) = nullaryValue q z h := by
  have k := q.sub A _ (apartConstantSweep w dry)
    (x := fun i => Fin.elim0 i) (e := blankEntry S voidInputContext)
    (u := fun i => Fin.elim0 i) nilUp
  simp only [opIso_constantSweep, constantSweep_join] at k
  exact k.symm.trans (opIso_nullaryValue q h _
    (by rw [StationaryOp.sub_join]; simp only [constantSweep_join]; exact j) ..)

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

namespace OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily

open TangleCategory (Frame support pullFrame)
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction OAI.CategoryTheory.DG.BarGluing
open OAI.CategoryTheory.DG.CoherentSections hiding Component

universe w
variable {P Q : Topology.Prism} {M N : Manifold.Collars.CollaredPiece 2} {X Y : Labels} {d : Prop}
variable {S : SectionSystem.{w} SiteContexts} {E : TermEvaluation S X}
  {b : WeightedTangle.Boundary M} {s : WeightedTangle.Site M}
variable {L : Fin 0 → Manifold.Collars.CollaredPiece 2}

open SpatialAlgebra

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]

structure PartialComparison (G : SplitDiagram J DGCat) (U : SectionSystem.{w} J) where
  Good : J → Prop
  empty_mem {x} : IsEmpty (Slot x) → Good x
  app {x} : Good x → (G.obj x ⟶ U.dgFiber x)
  natural {x y} {f : x ⟶ y} (hx : Good x) (hy : Good y) (hf : Active f) :
    G.map hf ≫ app hy = app hx ≫ U.activeMap hf
  entry {x} (z : IsEmpty (Slot x)) (n : (G.obj x).Obj) (e : U.LiftedObject x) :
    (app (empty_mem z)).obj n = U.objectVal e

namespace PartialComparison
variable {G : SplitDiagram J DGCat} {U : SectionSystem.{w} J}
variable (r : PartialComparison G U)

def pre {H : SplitDiagram J DGCat} (g : H ⟶ G) : PartialComparison H U where
  Good := r.Good
  empty_mem := r.empty_mem
  app k := g.app _ ≫ r.app k
  natural hx hy hf := by rw [g.natural_assoc, r.natural _ _ hf, Category.assoc]
  entry z n e := r.entry z _ e

lemma activated {x y} (f : x ⟶ y)
    (z : IsEmpty (Slot x)) (k : r.Good y) (a : (G.obj x).Obj) (e : U.LiftedObject x) :
    (r.app k).obj ((G.map (f := f) (.of_isEmpty z)).obj a) =
      U.objectVal (U.push e f) := by
  rw [U.push_objectVal e (.of_isEmpty z), ← r.entry z a e]
  exact DGCat.obj_congr (r.natural _ k (.of_isEmpty z)) _

variable {h : EnhancedSewing.PhaseMode} {F : J ⥤ Index (allSignatures h)} {B : GlobalDiagram h}

lemma exposes {c : PreservesCuts F} (f : PartialComparison (c.pullObj B) U)
    {x y} (a : x ⟶ y) (z : IsEmpty (Slot x))
    (n : ObjectTuple (F.obj y)) (k : f.Good y)
    (p : ∀ m, actOnObjects (F.map a) m = n) (e : U.LiftedObject x) :
    U.objectVal (U.push e a) = (f.app k).obj (mark B n) := by
  let m := (unique_objectTuple (c.blank x z)).some.default
  rw [← p m]
  erw [← OAI.CategoryTheory.DG.HasObjectLabels.map_mark B (c.active (.of_isEmpty z))]
  exact (f.activated _ z k _ e).symm

end PartialComparison

abbrev inversePower := Realization.project.strictOnSlots.preservesSlots.toPreservesCuts.pull DGCat

abbrev BareToWeighted (G : GlobalDiagram .bare) (S : SectionSystem.{w} SiteContexts) :=
  PartialComparison (inversePower.obj G) S

abbrev bareEmbedding {h : EnhancedSewing.PhaseMode} (F : GlobalDiagram h) (b : Background h M) :
    (actual F b).toCategory ⟶ F.obj (singleton (vertex b)) :=
  toVertexFiber F b ≫ fiberInclusion F (vertex b)

namespace PartialComparison
variable {G : GlobalDiagram .bare}
variable (f : BareToWeighted G S)

abbrev test (g : SiteFamily P) := f.Good (Families.oneSite g)

abbrev tested (s : WeightedTangle.Site M) := f.Good (oneSite s)

def comparisonAt (g : SiteFamily P) (h : f.test g) :
    (fiber G g.asPlot.showColor).toCategory ⟶ S.dgFiber (Families.oneSite g) :=
  fiberInclusion G g.asPlot.showColor ≫ f.app h

/-- Actual arrows at an allowed site. -/
def composite (s : WeightedTangle.Site M) (h : f.tested s) :
    (actual G s.boundary).toCategory ⟶ categoryAt S s :=
  bareEmbedding G s.boundary ≫ f.app h

lemma exposes_evaluatedArrow {g : SiteFamily P} {t : Fin 0 → SiteFamily P}
    {z : ∀ p, RegularTangle (g.s p)} (h : RegularTanglePlot z)
    (dry : ∀ p, WeightedTangle.FiniteNonzeroFibers (z p).profile) (k : f.test g)
      (e : S.LiftedObject (Families.inputContext t)) :
    S.objectVal (S.push e (Families.operationArrow (evaluatedArrow t h dry))) =
      (f.comparisonAt g k).obj (underlyingFamily h) :=
  f.exposes (c := Realization.project.strictOnSlots.preservesSlots.toPreservesCuts) _
    (inferInstanceAs (IsEmpty (Fin 0))) _ k (actOnObjects_evaluatedArrow t h dry) e

lemma exposes_constantSweep {t : ∀ i, WeightedTangle.Site (L i)}
    (z : RegularTangle s) (dry : WeightedTangle.FiniteNonzeroFibers z.profile) (k : f.tested s)
    (e : S.LiftedObject (inputContext t)) :
    S.objectVal (S.push e (constantSweep t z dry).arrow) = (f.composite s k).obj z.all :=
  f.exposes_evaluatedArrow (.const z) _ k e

lemma records (q : OperationEvaluation E d)
    (z : RegularTangle s) (h : WeightedTangle.FiniteNonzeroFibers z.profile) (k : f.tested s) :
    IsoFromTo (nullaryValue q z h) ((f.composite s k).obj z.all) (E.eval (.of X z)) := by
  rw [← f.exposes_constantSweep z h k (blankEntry S voidInputContext)]
  exact nullaryValue_isoFromTo ..

lemma image (q : OperationEvaluation E d)
    (a : DecoratedTangle b) (k : f.tested (.weightZero b ⟨a⟩)) :
    IsoFromTo (bareValue q a) ((f.composite _ k).obj a)
      (E.eval (.of X (.weightZero a))) := by
  have h := f.records q (.weightZero a) (finite_at_weightZero a) k
  rwa [RegularTangle.all_weightZero] at h

lemma project_step {n : ℕ} (t : Fin n → SiteFamily P) (r : Q ⟶ P) :
    Realization.project.totalMap.map (Families.step t r) =
      Index.step (Realization.project.totalMap.obj (Families.inputContext t)) r := by
  refine Grothendieck.ext rfl ?_
  let i := (Realization.project.change.fiberMap (Opposite.op Q))
  change i.map (𝟙 _) = 𝟙 _ ≫ 𝟙 _
  rw [i.map_id, Category.id_comp]

lemma pull_comparisonAt (g : SiteFamily P) (r : Q ⟶ P) (h : f.test g)
    (k : f.test (g.pull r)) :
    fiberPull G g.asPlot.showColor r ≫ f.comparisonAt _ k =
      f.comparisonAt g h ≫ S.activeMap (Families.step_active _ r) := by
  have w := f.natural h k (Families.step_active _ r)
  change G.map (Realization.project.strictOnSlots.preservesSlots.active
      (Families.step_active _ r)) ≫ _ = _ at w
  simp only [project_step] at w
  unfold comparisonAt
  erw [fiberPull_fiberInclusion_assoc, w, Category.assoc]

lemma sample_composite (g : SiteFamily P) (p : P) (h : f.test g)
    (k : f.tested (g.s p)) :
    sample G g.asPlot.showColor p ≫ f.composite _ k =
      f.comparisonAt g h ≫ S.activeMap (Families.step_active _
          (Topology.Prism.const Topology.Prism.unit p)) :=
  f.pull_comparisonAt g (Topology.Prism.const Topology.Prism.unit p) h k

lemma push_composite {t : WeightedTangle.Site N} (p : PhasedTangle.Unary t.boundary s.boundary)
    (h : f.tested t) (k : f.tested s) {u : oneSite t ⟶ oneSite s}
    (a : Active u) (w : Realization.project.totalMap.map u = (vertexUnary p).toArrow) :
    push G p ≫ f.composite s k = f.composite t h ≫ S.activeMap a := by
  have n := f.natural h k a
  change G.map (Realization.project.strictOnSlots.preservesSlots.active a) ≫ _ = _ at n
  simp only [w] at n
  unfold composite bareEmbedding
  erw [Category.assoc, push_enter_assoc, fiberUnary_fiberInclusion_assoc, n]
  rw [Category.assoc, Category.assoc]

end PartialComparison

def HasNoPorts (x : SiteContexts) : Prop :=
  ∀ i p, ((x.fiber.color i).s p).count = 0

lemma hasNoPorts_oneSite {s : WeightedTangle.Site M} (h : s.count = 0) :
    HasNoPorts (oneSite s) := fun _ _ => h

lemma hasNoPorts_of_empty {x : SiteContexts} (h : IsEmpty (Slot x)) : HasNoPorts x :=
  fun i => (h.false i).elim

namespace PartialComparison

variable {G : GlobalDiagram .bare}

def DefinedWithoutPorts (f : BareToWeighted G S) : Prop :=
  ∀ x, HasNoPorts x → f.Good x

lemma DefinedWithoutPorts.ok {f : BareToWeighted G S} (r : f.DefinedWithoutPorts)
    (b : WeightedTangle.Boundary M) (h : Nonempty (DecoratedTangle b)) :
      f.tested (.weightZero b h) :=
  r _ (hasNoPorts_oneSite rfl)

lemma DefinedWithoutPorts.weightZero {f : BareToWeighted G S} (r : f.DefinedWithoutPorts)
    (a : DecoratedTangle b) : f.tested (.weightZero b ⟨a⟩) :=
  r.ok _ _

end PartialComparison

end

end OAI.Geometry.Skein.WeightedTangle.Realization.BareComparison
