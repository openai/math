import OAI.Geometry.Skein.DiskDensity.NerveCriterion
import OAI.Geometry.Skein.SpatialAlgebra.CohomologicalTrace
import OAI.Geometry.Skein.SpatialAlgebra.DecorationPowers
import OAI.Geometry.Skein.SpatialAlgebra.DiskDensity

/-!
A change of decoration inducing equivalences on operation weights transports solutions of the trace
conditions.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.DG
open _root_.CategoryTheory

lemma Resolves.exhaust
    {I : Type} [SmallCategory I] {X Y : I ⥤ Type}
    {f : X ⟶ Y} (r : Resolves f)
    (P : ∀ i, Y.obj i → Prop)
    (flat : ∀ {i j} (p : i ⟶ j) y, P j (Y.map p y) ↔ P i y)
    (onImage : ∀ i x, P i (f.app i x)) :
    ∀ i y, P i y :=
  fun i y => Geometry.Skein.DiskDensity.spread (mapElements (Y := Y) (𝟭 I) f)
    ((hocolimEquivD_iff (Y := Y) (𝟭 I) f).mp r)
    (fun z => P z.1 z.2)
    (fun ⟨p, h⟩ => by rw [← h, flat])
    (fun _ => onImage _ _) (Y.elementsMk i y)

end CategoryTheory.DG

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory Category OAI.CategoryTheory.DG Envelope Limits
open EnhancedSewing PhasedTangle CylinderMovie

attribute [local instance] DGCat.relativeDK

variable {h : PhaseMode} {U : Signatures.{0} h} {T S : Decorations U}
variable {P Q R : Topology.Prism}

namespace Trace

variable {A : CylinderAlgebra h} {o : SpatialAlgebra.PrismExtension A}
  {F : SpatialAlgebra.Diagram S}
variable {a : Color S P} {b : Color S Q}

def PreservesUnary (E : Trace o (enhancedFamily F)) (f : singleton a ⟶ singleton b) : Prop :=
  ∀ (r : Q ⟶ P) (v : SpatialAlgebra.Unary (a.pull r) b),
    (singleton a).step r ≫ v.toArrow = f →
      CohomologyCat.Q.map (fiberPull F a r ≫ fiberUnary F v) ≫ E.link b =
        E.link a ≫ o.pull a.out r ≫ o.unary v.out

open Index

variable (E : Trace o (enhancedFamily F))

private lemma operation_congr {x y : Index S} {f g : x ⟶ y} (h : f = g) (i : y.Pos) :
    HEq (operations f i) (operations g i) := by subst f; rfl

lemma honours_iff (r : Q ⟶ P) (v : SpatialAlgebra.Unary (a.pull r) b) :
    E.PreservesUnary ((singleton a).step r ≫ v.toArrow) ↔
      CohomologyCat.Q.map (fiberPull F a r ≫ fiberUnary F v) ≫ E.link b =
        E.link a ≫ o.pull a.out r ≫ o.unary v.out := by
  refine ⟨fun h => h r v rfl, fun h s w k => ?_⟩
  obtain rfl : s = r := congrArg (fun f => f.base.unop) k
  have l := eq_of_heq (operation_congr k 0)
  rw [operations_step_comp, operations_step_comp] at l
  obtain rfl : w = v := Unary.atInput_injective (singleton (a.pull s)).colors 0 l
  exact h

lemma honours_toArrow {c : Color S P} (v : SpatialAlgebra.Unary a c) :
    E.PreservesUnary v.toArrow ↔
    CohomologyCat.Q.map (fiberUnary F v) ≫ E.link c = E.link a ≫ o.unary v.out := by
  erw [← id_comp v.toArrow, honours_iff E (𝟙 P) (a := a) v,
    fiberPull_id, id_comp, o.pull_id, id_comp]

lemma honours_step (f : singleton a ⟶ singleton b) (t : Active f) (s : R ⟶ Q) :
    E.PreservesUnary (b := b.pull s) (f ≫ (singleton b).step s) ↔ E.PreservesUnary f := by
  obtain ⟨v, k⟩ := exists_unary f t
  let r := f.base.unop
  rw [← k, assoc, v.toArrow_step, ← assoc, ← (singleton a).step_comp r s]
  erw [honours_iff E (s ≫ r) (a := a) (b := b.pull s) (v.pull s), honours_iff E r v]
  have cancel {X Y : (fiber F a).asBimoduleObject ⟶ o.mat b.out} (p : X.obj = Y.obj) :
      X = Y ↔ X ≫ o.pull b.out s = Y ≫ o.pull b.out s :=
    ⟨fun h => h ▸ rfl, (o.dk_pull b.out s).qff.cancel (congrFun p)⟩
  refine Iff.trans ?_ (cancel (X := CohomologyCat.Q.map (fiberPull F a r ≫ fiberUnary F v) ≫
        E.link b)
    (Y := E.link a ≫ o.pull a.out r ≫ o.unary v.out) rfl).symm
  erw [assoc, assoc, assoc, ← E.fiber_pull b s,
    ← Functor.map_comp_assoc, assoc, fiberUnary_pull, ← fiberPull_comp_assoc,
    o.unary_pull, ← o.pull_comp_assoc]; rfl

end Trace

namespace DecorationMap

variable (d : DecorationMap T S)

abbrev envelopeMap := d.syntaxMap.layout.activeCat

abbrev FullyFaithfulWeights := (prismAction T).WeightFF d.envelopeMap

variable {A : CylinderAlgebra h} {o : SpatialAlgebra.PrismExtension A}
  {F : SpatialAlgebra.Diagram S}

open Index

lemma honours_image (E : Trace o (enhancedFamily F)) (h : (d.pullTrace E).Accurate)
    {a : Color T P} {b : Color T Q}
    (f : singleton a ⟶ singleton b) (hf : Active f) :
    E.PreservesUnary (a := d.color a) (b := d.color b) (d.change.map f) := by
  obtain ⟨v, k⟩ := exists_unary f hf
  rw [← k, d.change.map_comp, d.map_toArrow, d.step]
  apply (E.honours_iff f.base.unop (a := d.color a) (b := d.color b) (d.unary v)).mpr
  erw [Functor.map_comp_assoc, (d.pullTrace_accurate _).mp h v, E.fiber_pull_assoc (d.color a)]

lemma envelopeMap_step (x : Envelope T) (r : P ⟶ x.cell) :
    d.envelopeMap.map (x.step r) = Envelope.step (d.envelopeMap.obj x) r :=
  ActiveCat.Hom.ext (d.step r)

variable {d}

lemma accuracy (hd : d.FullyFaithfulWeights) (E : Trace o (enhancedFamily F))
    (h : (d.pullTrace E).Accurate) :
    E.Accurate := by
  intro P a' b' v
  obtain ⟨a, rfl⟩ := d.color.surjective a'
  obtain ⟨b, rfl⟩ := d.color.surjective b'
  let x : Envelope T := ⟨singleton a⟩
  let y : Envelope T := ⟨singleton b⟩
  have w :
      ∀ q : Topology.Prismᵒᵖ, ∀ f : d.envelopeMap.obj x ⟶ d.envelopeMap.obj
        (y.prismExtension.obj q),
      E.PreservesUnary (a := d.color a) (b := (d.color b).pull (Topology.Prism.fst P q.unop)) f.underlying := by
    refine (hd x y).exhaust _ ?_ (fun q f =>
      d.honours_image E h (a := a) (b := b.pull (Topology.Prism.fst P q.unop)) f.underlying f.active)
    intro i j r f
    change E.PreservesUnary (a := d.color a) (b := (d.color b).pull (Topology.Prism.fst P j.unop))
      (f ≫ d.envelopeMap.map (y.prismExtension.map r)).underlying ↔ _
    erw [prismExtension_map, envelopeMap_step]
    exact E.honours_step (a := d.color a) (b := (d.color b).pull (Topology.Prism.fst P i.unop))
      f.underlying f.active (Topology.Prism.prodMap (𝟙 P) r.unop)
  apply (E.honours_toArrow v).mp
  apply (E.honours_step v.toArrow v.active_toArrow (Topology.Prism.fst P P)).mp
  exact w (.op P) ⟨_, v.active_toArrow.comp ((singleton _).active_step _)⟩

variable (d)

lemma commutes : (prismAction T).Commutes (prismAction S) d.envelopeMap := by
  rw [← commutesWithPrisms_iff_commutes, commutesWithPrisms_iff]
  refine ⟨⟨Iso.refl _, fun _ _ => comp_id _⟩, fun x p => ?_⟩
  change Cocart _ (d.envelopeMap.map (x.step (Topology.Prism.fst x.cell p.unop)))
  rw [envelopeMap_step]
  exact cocart_step ..

variable {d}

section

variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat]
variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws]

lemma FullyFaithfulWeights.zigzagEquivalence (w : d.FullyFaithfulWeights) :
    ZigzagEquivalence (DecorationDescent.restrict d) := by
  have es : d.envelopeMap.EssSurj := ⟨by
    rintro ⟨x⟩
    obtain ⟨x, rfl⟩ := d.obj_bij.surjective x
    exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩⟩
  obtain ⟨l, _⟩ := ExtensionLaws.exists_prismExtension d.syntaxMap
  exact l.zigzagEquivalence
    (w.localDiagramEquiv d.commutes (real_prismAction T) (real_prismAction S)
      (fun _ _ => res_detects_essSurj d.envelopeMap))
    weInvariant_isLocal (P := IsLocal)
    (fun _ s => s.prismLocal.localOnPrisms)
    (fun _ s => s.prismLocal.localOnPrisms.inverts)
    d.isLocal_restrictDiagram
    (fun _ _ => DecorationDescent.isLocal_detect d)

end

def pullSolutions (d : DecorationMap T S) (c : TraceCondition o T) :
    (d.traceCondition c).series.DisplayedFunctor c.series (DecorationDescent.restrict d) where
  obj p := ⟨d.history p.history, p.proof⟩
  map a := ⟨(d.kept_iff ..).mpr a.down⟩
  map_id' _ _ := Subsingleton.elim ..
  map_comp' _ _ _ := Subsingleton.elim ..

lemma FullyFaithfulWeights.history_onto (w : d.FullyFaithfulWeights)
    (F : SpatialAlgebra.Diagram S) :
    Function.Surjective (d.history (o := o) (F := F)) := by
  intro e
  obtain ⟨E, h⟩ := d.surjective_pullTrace e.toTrace
  exact ⟨⟨E, accuracy w E (h.symm ▸ e.accurate)⟩, History.ext h⟩

lemma FullyFaithfulWeights.pullSolutions_onto (w : d.FullyFaithfulWeights) (c : TraceCondition o T)
    (F : LocalDiagrams S) :
    Function.Surjective ((d.pullSolutions c).obj (i := F)) := by
  intro p
  obtain ⟨E, h⟩ := w.history_onto _ p.history
  have v : c.allow (d.isLocal_restrictDiagram _ F.prop) (d.history E) := by rw [h]; exact p.proof
  exact ⟨⟨E, v⟩, TraceCondition.AdmissibleHistory.ext h⟩

lemma FullyFaithfulWeights.complete (w : d.FullyFaithfulWeights) (c : TraceCondition o T) :
    (d.pullSolutions c).FiberwiseEquivalence where
  bijective_map := ⟨Function.injective_of_subsingleton _, fun a =>
    ⟨⟨(d.kept_iff ..).mp a.down⟩, Subsingleton.elim ..⟩⟩
  essentiallySurjective {F} y := by
    obtain ⟨x, rfl⟩ := w.pullSolutions_onto c F y
    exact ⟨x, ⟨c.series.id' _ rfl⟩⟩

lemma traceCondition_seq {Z : Decorations U} (d : DecorationMap T S) (e : DecorationMap S Z)
    (c : TraceCondition o T) :
    (d.seq e).traceCondition c = e.traceCondition (d.traceCondition c) := by
  have ext {x y : TraceCondition o Z} (h : @TraceCondition.allow _ _ _ _ _ x =
        @TraceCondition.allow _ _ _ _ _ y) :
      x = y := by cases x; cases y; cases h; rfl
  apply ext
  funext F s E
  exact congrArg (c.allow ((d.seq e).isLocal_restrictDiagram F s)) (d.history_seq e E)

variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat]
variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws]

lemma FullyFaithfulWeights.connected (w : d.FullyFaithfulWeights) (c : TraceCondition o T)
    (h : DiagramConnected c.Solutions) :
    DiagramConnected (d.traceCondition c).Solutions :=
  ((w.complete c).zigzagEquivalence c.flat w.zigzagEquivalence).diagramConnected_of h

end DecorationMap
end Geometry.Skein.SpatialAlgebra

namespace Geometry.Skein.SpatialAlgebra
open _root_.CategoryTheory OAI.CategoryTheory.DG CouponArray CylinderMovie FramedDisk Limits

attribute [local instance] DGCat.relativeDK

variable {A : CylinderAlgebra .bare} {o : SpatialAlgebra.PrismExtension A}
variable [Saturated DGCat] [ExtendsLeft DGCat] [PointwiseConservative DGCat] [Finality DGCat]
  [HasPresheafModels DGCat]
variable [HasCofFactorization DGCat] [HasColimitsOfSize.{0, 0} DGCat] [ExtensionLaws]

/-- Resolution input. -/
theorem connected_power (p : FramingComparison)
    (c : TraceCondition o (Rectangles .plain))
    (blossoms : ∀ H : Decoration, DiagramConnected (H.trivialDecoration.traceCondition c).Solutions)
    (ι : Type) [Nonempty ι] :
    DiagramConnected ((p.canonicalFraming.seq (p.T.replicate ι)).traceCondition c).Solutions := by
  obtain ⟨H, d, e, w⟩ := p.compares ι inferInstance
  rw [← e, DecorationMap.traceCondition_seq]
  exact DecorationMap.FullyFaithfulWeights.connected w _ (blossoms H)

end Geometry.Skein.SpatialAlgebra

end

end OAI
