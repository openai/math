import OAI.Geometry.Skein.DiskEnhancement.Extension
import OAI.Geometry.Skein.DiskEnhancement.ParameterFamilies

/-!
A family enhancement transports graded labels compatibly with stacking and base change.
-/

namespace OAI.Geometry.Skein.DiskEnhancement

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

namespace CompositionSystem.Lift

variable {I J N M D : Type*}
variable {L : CompositionSystem N} {R : CompositionSystem M} {S : CompositionSystem D}
variable {f : N → M} {g : M → D}
variable {F : L.Map R f} {G : R.Map S g}
variable {U : L.UnitConstraints} {V : R.UnitConstraints} {W : S.UnitConstraints}

structure Coherent (A : L.Lift) (U : L.UnitConstraints) : Prop where
  associative : A.Associative
  unital : A.Unital U

def AdmitsLift (A : L.Lift) (B : R.Lift) (F : L.Map R f) :=
  Nonempty (A.Map B F)

variable {A : L.Lift} {B : R.Lift} {C : S.Lift}

namespace AdmitsLift

lemma seq : AdmitsLift A B F → AdmitsLift B C G → AdmitsLift A C (F.seq G) :=
  fun ⟨u⟩ ⟨v⟩ => ⟨u.seq v⟩

lemma congr {F' : L.Map R f} (s : AdmitsLift A B F)
    (e : ∀ x y, F.cell x y = F'.cell x y) : AdmitsLift A B F' :=
  (CompositionSystem.Map.ext e : F = F') ▸ s

lemma identity (A : L.Lift) : AdmitsLift A A L.identity := ⟨A.identity⟩

lemma post (full : G.Full) :
    AdmitsLift B C G → AdmitsLift A C (F.seq G) → AdmitsLift A B F :=
  fun ⟨v⟩ ⟨t⟩ => ⟨(v.post_lift full t).choose⟩

lemma pre {R : CompositionSystem N} {B : R.Lift}
    {F : L.Map R (fun x => x)} {g : N → D} {G : R.Map S g}
    (rich : F.FullyFaithful) :
    AdmitsLift A B F → AdmitsLift A C (F.seq G) → AdmitsLift B C G :=
  fun ⟨u⟩ ⟨t⟩ => ⟨(u.pre_lift rich t).choose⟩

lemma along (s : AdmitsLift A B F) (i : I → N) :
    AdmitsLift (A.along i) B (F.along i) :=
  let ⟨u⟩ := s; ⟨u.along i⟩

lemma core {i : I → N} (s : A.Associative) (t : B.Associative)
    (p : F.Preserves U V) (h : U.EssentiallySurjective i) :
    AdmitsLift (A.along i) B (F.along i) → AdmitsLift A B F :=
  fun ⟨b⟩ => ⟨(extend s t p h b).choose⟩

lemma localize : AdmitsLift A B F → AdmitsLift A (B.along f) F.localize :=
  fun ⟨u⟩ => ⟨u.localize⟩

end AdmitsLift

lemma Coherent.along (w : A.Coherent U) (i : I → N) :
    (A.along i).Coherent (U.along i) :=
  ⟨w.associative.along i, fun _ _ => w.unital.left _ _, fun _ _ => w.unital.right _ _⟩

lemma pull_coherent (p : F.Preserves U V) (full : F.Full) (w : B.Coherent V) :
    ∃ A, Coherent A U ∧ AdmitsLift A B F := by
  obtain ⟨A, ⟨u⟩⟩ := B.pull full
  exact ⟨A, ⟨w.associative.pull u full, w.unital.pull u p full⟩, ⟨u⟩⟩

lemma push_coherent {R : CompositionSystem N} {f : N → N} (h : f = id)
    {V : R.UnitConstraints} {F : L.Map R f}
    (p : F.Preserves U V) (rich : F.FullyFaithful) (w : A.Coherent U) :
    ∃ B, Coherent B V ∧ AdmitsLift A B F := by
  subst f
  obtain ⟨B, ⟨u⟩⟩ := A.push rich
  exact ⟨B, ⟨w.associative.push u rich, w.unital.push u p rich⟩, ⟨u⟩⟩

lemma push_surj (h : Function.Surjective f)
    (p : F.Preserves U V) (rich : F.FullyFaithful) (w : A.Coherent U) :
    ∃ B, Coherent B V ∧ AdmitsLift A B F := by
  choose i e using h
  have core : U.EssentiallySurjective i := by
    intro x
    exact ⟨f x, (p.reach_iff rich).mpr (by rw [e]; exact .refl _)⟩
  have pr : (F.along i).Preserves (U.along i) V :=
    ⟨fun _ => p.unit _, fun a => p.left a, fun b => p.right b⟩
  obtain ⟨B, wB, t⟩ := push_coherent (funext e) pr (fun _ _ => rich _ _) (w.along i)
  exact ⟨B, wB, t.core w.associative wB.associative p core⟩

/-- Transport on reindexing. -/
def reindex {f g : I → N} (A : (L.along f).Lift) (e : f = g) :
    (L.along g).Lift := e ▸ A

lemma coherent_reindex {f g : I → N} {A : (L.along f).Lift} (e : f = g)
    (w : A.Coherent (U.along f)) : (A.reindex e).Coherent (U.along g) := by
  cases e; exact w

lemma reindex_along {f g : I → N} (A : (L.along f).Lift) (e : f = g)
    (j : J → I) :
    (A.reindex e).along j = reindex (L := L) (A.along j)
      (show f ∘ j = g ∘ j by rw [e]) := by
  cases e; rfl

/-- Two lifts after restriction both compared via a section. -/
lemma AdmitsLift.both {N : Type*} {L R : CompositionSystem N} {A A' : L.Lift} {B : R.Lift}
    {p q : R.Map L (fun x => x)} {s : L.Map R (fun x => x)}
    (hp : AdmitsLift B A p) (hq : AdmitsLift B A' q)
    (full : p.Full)
    (e : ∀ x y, s.cell x y ≫ p.cell x y = 𝟙 _)
    (d : ∀ x y, s.cell x y ≫ q.cell x y = 𝟙 _) :
    AdmitsLift A A' L.identity :=
  let t : AdmitsLift A B s :=
    hp.post full ((AdmitsLift.identity A).congr (fun x y => (e x y).symm))
  (t.seq hq).congr d

end CompositionSystem.Lift

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra
open CouponArray (VertexLabel)

open CompositionSystem CompositionSystem.Lift
variable [IntervalOperations] {C : CylinderAlgebra .bare} (o : PrismExtension C)
variable {P Q R : Topology.Prism}

variable {J : Type*} {s : J → FrameRow}

structure ConnectingFamily (q : P) (s : J → FrameRow) where
  boundary : VertexLabel P
  destination : J
  sample_eq : evalBoundary q boundary = s destination

include o in

lemma connectivity_coherent {p q : P} (h : ConnectsTo P p q s)
    {A : ((point C).along s).Lift} (wa : A.Coherent ((pointUnits C).along s)) :
    ∃ B : (point C).Lift, B.Coherent (pointUnits C) ∧
      AdmitsLift (B.along s) A ((point C).along s).identity := by
  let i : ConnectingFamily q s → VertexLabel P := ConnectingFamily.boundary
  let d : ConnectingFamily q s → J := ConnectingFamily.destination
  let j : J → ConnectingFamily q s := fun a => ⟨VertexLabel.stationary P (s a), a, rfl⟩
  let f := (evalMap o p).along i
  have surj : Function.Surjective (evalBoundary p ∘ i) := by
    intro x
    obtain ⟨y, a, rfl, e⟩ := h x
    exact ⟨⟨y, a, e⟩, rfl⟩
  have e : s ∘ d = evalBoundary q ∘ i := funext (fun x => x.sample_eq.symm)
  let A' := reindex (L := point C) (A.along d) e
  have ej : A'.along j = A := by
    unfold A'
    rw [reindex_along]
    rfl
  let g := ((evalMap o q).along i).localize
  let U := (familyUnits o P).along i
  have pf : f.Preserves U (pointUnits C) :=
    let t := evalMap_preserves o p
    ⟨fun _ => t.unit _, fun a => t.left a, fun a => t.right a⟩

  have pg : g.Preserves U ((pointUnits C).along _) :=
    let t := evalMap_preserves o q
    ⟨fun _ => t.unit _, fun a => t.left a, fun a => t.right a⟩
  obtain ⟨D, wd, u⟩ := pull_coherent (B := A') pg
    (fun _ _ => (evalMap_fullyFaithful o q).full _ _) (coherent_reindex e (wa.along d))
  obtain ⟨B, wb, v⟩ := push_surj surj pf (fun _ _ => evalMap_fullyFaithful o p _ _) wd
  refine ⟨B, wb, ?_⟩
  rw [← ej]
  exact AdmitsLift.both (s := ((constantMap o P).along s).localize)
    ((v.along j).localize) ((u.along j).localize)
    (fun _ _ => (evalMap_fullyFaithful o p).full _ _)
    (fun _ _ => includeConstant_ev o p _ _) (fun _ _ => includeConstant_ev o q _ _)

variable (A : (point C).Lift)

structure FamilyEnhancement where
  point_coherent : A.Coherent (pointUnits C)
  point_rigid : A.Rigid
  enhancement (P : Topology.Prism) : (familySystem o P).Lift
  coherent (P : Topology.Prism) : (enhancement P).Coherent (familyUnits o P)
  access (P : Topology.Prism) : AdmitsLift (enhancement P) A (evalMap o P.point)

lemma exists_familyEnhancement (w : A.Coherent (pointUnits C)) (r : A.Rigid) :
    Nonempty (FamilyEnhancement o A) := by
  choose B t u using fun P : Topology.Prism =>
    pull_coherent (evalMap_preserves o P.point) (evalMap_fullyFaithful o P.point).full w
  exact ⟨⟨w, r, B, t, u⟩⟩

namespace FamilyEnhancement
variable {o A} (h : FamilyEnhancement o A)

lemma constantMap_admitsLift (P : Topology.Prism) :
    AdmitsLift A (h.enhancement P) (constantMap o P) :=
  (h.access P).post (evalMap_fullyFaithful o P.point).full
    ((AdmitsLift.identity A).congr (fun x y => (includeConstant_ev o P.point x y).symm))

lemma evalMap_admitsLift (p : P) : AdmitsLift (h.enhancement P) A (evalMap o p) :=
  .core (h.coherent P).associative h.point_coherent.associative
    (evalMap_preserves o p) (constantBoundary_core o P)
    ((h.constantMap_admitsLift P).localize.pre (fun _ _ => constantMap_fullyFaithful o P _ _)
      ((AdmitsLift.identity A).congr (fun x y => (includeConstant_ev o p x y).symm)))

lemma baseChange_admitsLift (r : Q ⟶ P) :
    AdmitsLift (h.enhancement P) (h.enhancement Q) (baseChange o r) :=
  (h.access Q).post (evalMap_fullyFaithful o Q.point).full
    ((h.evalMap_admitsLift (r Q.point)).congr (fun x y =>
      (o.eval_pull (pairColor x y) r Q.point).symm))

def includeConstants (P : Topology.Prism) := Classical.choice (h.constantMap_admitsLift P)

def evaluate (p : P) := Classical.choice (h.evalMap_admitsLift p)

def pull (r : Q ⟶ P) := Classical.choice (h.baseChange_admitsLift r)

lemma rigid (P : Topology.Prism) : (h.enhancement P).Rigid :=
  .of_core (constantBoundary_core o P)
    ((Rigid.fullyFaithful (h.includeConstants P).localize (constantMap_fullyFaithful o P)).mp
        h.point_rigid)

lemma evaluate_obj (p : P) (x y : VertexLabel P) (a : TangleFamily x y) :
    ((h.evaluate p).cell x y).obj a = a.get p :=
  congrFun ((h.evaluate p).over x y).obj a

lemma evaluate_dk (p : P) (x y : VertexLabel P) :
    MarkedDG.DKEquivalence ((h.evaluate p).cell x y) :=
  ((h.evaluate p).over x y).dk (evalMap_fullyFaithful o p x y)

lemma pull_obj (r : Q ⟶ P) (x y : VertexLabel P) (a : TangleFamily x y) :
    ((h.pull r).cell x y).obj a = a.pull r :=
  congrFun ((h.pull r).over x y).obj a

lemma pull_evaluate (r : Q ⟶ P) (q : Q) (x y : VertexLabel P) :
    (h.pull r).cell x y ≫ (h.evaluate q).cell (x.pull r) (y.pull r) =
      (h.evaluate (r q)).cell x y :=
  congrArg (fun k => k.cell x y)
    ((h.rigid P).unique (evalMap_fullyFaithful o (r q)).full
      (((h.pull r).seq (h.evaluate q)).read (fun x y => o.eval_pull (pairColor x y) r q))
      (h.evaluate (r q)))

lemma ext {x y : VertexLabel P} {Z : MarkedDG} {f g : Z ⟶ (h.enhancement P).cat x y}
    (e : ∀ p, f ≫ (h.evaluate p).cell x y = g ≫ (h.evaluate p).cell x y) :
    f = g := by
  refine (h.evaluate_dk P.point x y).qff.cancel (fun i => ObjectFamily.ext ?_) (e P.point)
  intro p
  exact (h.evaluate_obj p _ _ (f.obj i)).symm.trans
    ((congrArg (fun k => k.obj i) (e p)).trans (h.evaluate_obj p _ _ _))

lemma pull_id (x y : VertexLabel P) :
    (h.pull (𝟙 P)).cell x y = 𝟙 ((h.enhancement P).cat x y) := by
  apply h.ext
  intro p
  exact (h.pull_evaluate (𝟙 P) p x y).trans (id_comp _).symm

lemma pull_comp (r : Q ⟶ P) (s : R ⟶ Q) (x y : VertexLabel P) :
    (h.pull r).cell x y ≫ (h.pull s).cell (x.pull r) (y.pull r) =
      (h.pull (s ≫ r)).cell x y := by
  apply h.ext
  intro p
  erw [Category.assoc, h.pull_evaluate s, h.pull_evaluate r, h.pull_evaluate (s ≫ r)]
  rfl

end FamilyEnhancement

end

end OAI.Geometry.Skein.DiskEnhancement

/-! ## Spaced primitives -/

namespace OAI.Geometry.Skein.DiskEnhancement

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.CategoryTheory.DG
open _root_.CategoryTheory Category MonoidalCategory

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
open EnhancedSewing FramedFamily PhasedTangle Cylinder CylinderReparam CylinderMovie
open SpatialAlgebra
open CouponArray (VertexLabel)

open DGModel
variable [IntervalOperations] {C : CylinderAlgebra .bare}

section Point
variable (C) {x y z : FrameRow}

abbrev reparametrizationPath (a : Tangle x y) (g : Interval) :
    ObjectPath a (rescale a g) :=
  { rescalePath a 1 g with start := (rescalePath a 1 g).start.trans (rescale_one a) }

abbrev reparamTag (g : Interval) (a : Tangle x y) :=
  ArrowUnit.ofIso (C.iso (reparametrizationPath a g))

abbrev reparamArrow (x y : FrameRow) (g : Interval) :
    fiber C x y ⟶ fiber C x y :=
  C.unary (rescaleOp (boundaryPair x y) g)

private theorem reparam_id (a : Tangle x y) :
    rescaleOp (boundaryPair x y) 1 = selfOp (boundaryPair x y).signature := by
  refine Insertion.insertionSample_ext ?_ (fun _ => a) (rescale_one a)
  funext i
  have h {p q : Manifold.Collars.OrientedEmbedding Manifold.Collars.planeDisk.cylinder.inside
        Manifold.Collars.planeDisk.cylinder.inside}
      (e : p.f = q.f) : p = q := by cases p; cases q; cases e; rfl
  cases i
  apply h
  rw [(rescaleSpec ..).place]
  funext t
  exact Prod.ext rfl (Subtype.ext (LittleDisks.LittleDisk.one_f _))

lemma reparam_via (x y : FrameRow) (g : Interval) :
    CohomologyCat.Comparison (𝟙 (fiber C x y)) (reparamArrow C x y g)
      (fun a => reparamTag C g a) := by
  apply (CohomologyCat.comparison_ofIso ..).mpr
  intro a b f
  let j : OperationPath (selfOp (boundaryPair x y).signature) (rescaleOp (boundaryPair x y) g) :=
    { rescaleIsotopy _ 1 g with start := (rescaleIsotopy _ 1 g).start.trans (reparam_id a) }
  exact (congrArg ((C.iso (reparametrizationPath b g)).val ⋄ ·) (C.self f).symm).trans
    (C.natural j f)

end Point

section Change
omit [IntervalOperations]
variable {X Y X' Y' : CohomologyCat} {A : DGModel X} {B : DGModel Y}
variable {A' : DGModel X'} {B' : DGModel Y'}

structure ChangeLabel (A : DGModel X) (B : DGModel Y) (f : A.cat ⟶ B.cat) (φ : X ⟶ Y)
    (t : X.Obj → ArrowUnit Y.dg) where
  hom : A.cat ⟶ B.cat
  «over» : DGModel.Over A B hom φ
  via : LiftsComparison B f hom t

def ChangeLabel.of {f : A.cat ⟶ B.cat} {φ ψ : X ⟶ Y} {t}
    (e : DGModel.Over A B f φ) (h : CohomologyCat.Comparison φ ψ t) :
    ChangeLabel A B f ψ t :=
  Classical.choice (by
    obtain ⟨g, u, v⟩ := e.slide h
    exact ⟨⟨g, u, v⟩⟩)

lemma ChangeLabel.square {f f' φ φ' t t'}
    (g : ChangeLabel A B f φ t)
    (g' : ChangeLabel A' B' f' φ' t')
    {a b u v} (l : DGModel.Over A A' a u) (r : DGModel.Over B B' b v)
    (e : f ≫ b = a ≫ f')
    (d : ∀ i, v.arrowUnit (t i) = t' (u.obj i)) :
    g.hom ≫ b = a ≫ g'.hom := by
  have h := g.via.post r
  rw [e] at h
  exact h.eq ((g'.via.pre a).congr fun i => by rw [d, l.obj])

end Change

variable (A : (point C).Lift)

def pointReparam (x y : FrameRow) (g : Interval) :=
  ChangeLabel.of (over_id (A.cell x y)) (reparam_via C x y g)

def pointStack (x y z : FrameRow) (g : OrderedPair) :=
  ChangeLabel.of (A.mul_over x y z) (compose_via C x y z .half g)

section

variable {P : Topology.Prism} {x y : VertexLabel P} (o : PrismExtension C)

lemma commute_reparam (a : TangleFamily x y) (g : CouponArray.Height P) :
    LiftsPointwiseComparison o a (reparametrizeTangleFamily a g)
      (fun p => reparamTag C (g.get p) (a.get p)) :=
  liftsPointwiseComparison_iso o (reparametrizationHomotopy a 1 g) a (reparametrizeTangleFamily a g)
    (fun p => reparametrizationPath (a.get p) (g.get p)) (fun _ _ => rfl)

abbrev liftReparametrization (g : CouponArray.Height P) (a : TangleFamily x y) :=
  (commute_reparam o a g).choose

lemma ev_liftReparametrization (g : CouponArray.Height P) (a : TangleFamily x y) (p : P) :
    (ev o p x y).arrowUnit (liftReparametrization o g a) = reparamTag C (g.get p) (a.get p) :=
  (commute_reparam o a g).choose_spec.2 p

lemma reparametrize_via (x y : VertexLabel P) (g : CouponArray.Height P) :
    CohomologyCat.Comparison (𝟙 (familyCell o x y)) (o.unary (reparametrize x y g))
      (liftReparametrization o g) := by
  apply (ev_ff o P.point x y).comparison
  · exact fun a => (commute_reparam o a g).choose_spec.1
  unfold ev
  rw [o.eval_unary]
  have v := (reparam_via C (x.conf P.point) (y.conf P.point) (g.get P.point)).pre
    (ev o P.point x y)
  rw [comp_id] at v
  rw [id_comp]
  exact v.congr fun a => (ev_liftReparametrization o g a P.point).symm

namespace FamilyEnhancement

variable {o A} (E : FamilyEnhancement o A)

def reparam (x y : VertexLabel P) (g : CouponArray.Height P) :=
  ChangeLabel.of (over_id ((E.enhancement P).cell x y)) (reparametrize_via o x y g)

def stack (x y z : VertexLabel P) (g : SplitHeights P) :=
  ChangeLabel.of ((E.enhancement P).mul_over x y z) (stackFamilies_via o x y z .half g)

lemma reparam_evaluate (p : P) (x y : VertexLabel P) (g : CouponArray.Height P) :
    (E.reparam x y g).hom ≫ (E.evaluate p).cell x y =
      (E.evaluate p).cell x y ≫ (pointReparam A _ _ (g.get p)).hom :=
  ChangeLabel.square _ _ ((E.evaluate p).over ..) ((E.evaluate p).over ..)
    ((id_comp _).trans (comp_id _).symm)
    (fun i => ev_liftReparametrization o g i p)

lemma stack_evaluate (p : P) (x y z : VertexLabel P) (g : SplitHeights P) :
    (E.stack x y z g).hom ≫ (E.evaluate p).cell x z =
      ((E.evaluate p).cell x y ⊗ₘ (E.evaluate p).cell y z) ≫
        (pointStack A _ _ _ (g.get p)).hom :=
  ChangeLabel.square _ _ (((E.evaluate p).over ..).tensor ((E.evaluate p).over ..))
    ((E.evaluate p).over ..)
    ((E.evaluate p).mul ..)
    (fun i => ev_phase o p i.1 i.2 .half g)

end FamilyEnhancement
end

open OAI.CategoryTheory.DG.ArrowUnit

variable {x y z w : FrameRow}

def RealizesIsotopy (C : CylinderAlgebra .bare) (a b : Tangle x y)
    (r : ArrowUnit (fiber C x y).dg)
    (cost : RelativeMarks Manifold.Collars.planeDisk) (t u : Intervals) : Prop :=
  ∃ e : Morita.CohomologyIso (fiber C x y).dg a b, ofIso e = r ∧ C.VerticalTransport e.val cost t u

namespace RealizesIsotopy
variable {a b d : Tangle x y} {c : RelativeMarks Manifold.Collars.planeDisk} {t u v : Intervals}

omit [IntervalOperations] in
lemma refl (s : Realizes a c t) : RealizesIsotopy C a a 1 c t t :=
  ⟨.refl _ _, ofIso_refl _, C.verticalTransport_one s⟩

lemma trans {r p} :
    RealizesIsotopy C a b r c t u → RealizesIsotopy C b d p c u v →
      RealizesIsotopy C a d (r * p) c t v :=
  by
    rintro ⟨e, rfl, s⟩ ⟨f, rfl, h⟩
    exact ⟨e.trans f, ofIso_trans e f, CylinderAlgebra.VerticalTransport.after h s⟩

lemma symm {r} : RealizesIsotopy C a b r c t u → RealizesIsotopy C b a (r⁻¹) c u t := by
  rintro ⟨e, rfl, s⟩
  exact ⟨e.symm, rfl, CylinderAlgebra.VerticalTransport.back s⟩

omit [IntervalOperations] in
lemma unique {r p} :
    RealizesIsotopy C a b r c t u → RealizesIsotopy C a b p c t u → r = p := by
  rintro ⟨e, rfl, s⟩ ⟨f, rfl, h⟩
  exact Units.ext (congrArg ArrowMonoid.tag (s.unique h))

lemma stack {j k : Tangle y z} {r p} {c' : RelativeMarks Manifold.Collars.planeDisk}
    {t' u' : Intervals} (h : OrderedPair) :
    RealizesIsotopy C a b r c t u → RealizesIsotopy C j k p c' t' u' →
      RealizesIsotopy C (concat a j rfl h) (concat b k rfl h)
        ((compose C x y z h).arrowUnit (tensorCode a j r p))
        (c++c') (Intervals.orderedPair t t' h) (Intervals.orderedPair u u' h) := by
  rintro ⟨e, rfl, s⟩ ⟨f, rfl, g⟩
  rw [tensorCode_ofIso, CohomologyCat.Hom.arrowUnit_ofIso]
  refine ⟨_, rfl, ?_⟩
  have v := CylinderAlgebra.VerticalTransport.span s g rfl h
  erw [← compose_both C e.val f.val h] at v
  exact v

end RealizesIsotopy

variable (T : LabelFamily)

abbrev LabelledTangle (x y : FrameRow) := T.obj (A.cat x y)

structure GradedLabel (x y : FrameRow) where
  a : LabelledTangle A T x y
  intervals : Intervals
  relativeMarks : T.Parameters → RelativeMarks Manifold.Collars.planeDisk
  staged (i : T.Parameters) : Realizes (T.valueAt a i) (relativeMarks i) intervals

namespace GradedLabel

variable {A T}

def Along (a b : GradedLabel A T x y) :=
  a.relativeMarks = b.relativeMarks ∧
  ∃ r, (A.cell x y).RelatedBy T a.a b.a r ∧
    ∀ i, RealizesIsotopy C (T.valueAt a.a i) (T.valueAt b.a i) (r i) (a.relativeMarks i) a.intervals
      b.intervals

lemma Along.refl (a : GradedLabel A T x y) : a.Along a :=
  ⟨rfl, 1, RelatedBy.one.mpr rfl, fun i => .refl (a.staged i)⟩

lemma Along.symm {a b : GradedLabel A T x y} :
    a.Along b → b.Along a := by
  rintro ⟨e, r, w, c⟩
  exact ⟨e.symm, r⁻¹, w.symm, fun i => by rw [← e]; exact (c i).symm⟩

lemma Along.trans {a b d : GradedLabel A T x y} :
    a.Along b → b.Along d → a.Along d := by
  rintro ⟨e, r, w, c⟩ ⟨f, p, v, g⟩
  exact ⟨e.trans f, r*p, w.trans v, fun i => (c i).trans (by rw [e]; exact g i)⟩

lemma Along.eq {a b : GradedLabel A T x y} (e : a.Along b) (t : a.intervals = b.intervals) :
    a.a = b.a := by
  obtain ⟨d, r, w, c⟩ := e
  refine RelatedBy.one.mp (w.congr (fun i => (c i).unique ?_))
  rw [← (a.staged i).unique (x' := T.valueAt b.a i) (by rw [d, t]; exact b.staged i), ← t]
  exact .refl (a.staged i)

def elementary (a : LabelledTangle A T x y) : GradedLabel A T x y where
  a := a
  intervals := [1]
  relativeMarks i := [defect (T.valueAt a i)]
  staged _ := .singleton _

variable (A T) in
def identity (x : FrameRow) : GradedLabel A T x x where
  a := A.modelObject T.toLaxLabels (DiskEnhancement.idle x)
  intervals := []
  relativeMarks _ := []
  staged i := by rw [A.valueAt_modelObject]; exact .constantDecoration _

def seq (a : GradedLabel A T x y) (b : GradedLabel A T y z) : GradedLabel A T x z where
  a := A.stack T.toLaxLabels a.a b.a
  intervals := Intervals.orderedPair a.intervals b.intervals .half
  relativeMarks i := a.relativeMarks i ++ b.relativeMarks i
  staged i := by rw [A.valueAt_stack]; exact (a.staged i).concat (b.staged i) rfl .half

lemma seq_valueAt (a : GradedLabel A T x y) (b : GradedLabel A T y z) (i : T.Parameters) :
    T.valueAt (a.seq b).a i = concat (T.valueAt a.a i) (T.valueAt b.a i) rfl .half :=
  A.valueAt_stack ..

lemma Along.seq {a b : GradedLabel A T x y} {d e : GradedLabel A T y z} :
    a.Along b → d.Along e → (a.seq d).Along (b.seq e) := by
  rintro ⟨h, r, w, c⟩ ⟨k, p, v, g⟩
  refine ⟨?_, _, (w.pair v).post (A.mul_over ..), fun i => ?_⟩
  · dsimp only [GradedLabel.seq]; rw [h, k]
  · rw [seq_valueAt, seq_valueAt]
    exact RealizesIsotopy.stack .half (c i) (g i)

lemma seq_left (u : A.Unital (pointUnits C)) (a : GradedLabel A T x y) :
    ((identity A T x).seq a).Along a := by
  have h := (u.left x y).eval T a.a
  rw [A.laxLabels_prefix, LaxLabels.map_id] at h
  refine ⟨rfl, _, h, fun i => ?_⟩
  rw [seq_valueAt]
  dsimp only [seq, identity]
  rw [A.valueAt_modelObject]
  exact ⟨_, rfl, C.verticalTransport_leftUnit (a.staged i)⟩

lemma seq_right (u : A.Unital (pointUnits C)) (a : GradedLabel A T x y) :
    (a.seq (identity A T y)).Along a := by
  have h := (u.right x y).eval T a.a
  rw [A.laxLabels_append, LaxLabels.map_id] at h
  refine ⟨funext (fun _ => List.append_nil _), _, h, fun i => ?_⟩
  rw [seq_valueAt]
  dsimp only [seq, identity]
  rw [A.valueAt_modelObject, List.append_nil]
  exact ⟨_, rfl, C.verticalTransport_rightUnit (a.staged i)⟩

lemma seq_assoc (s : A.Associative)
    (a : GradedLabel A T x y) (b : GradedLabel A T y z) (d : GradedLabel A T z w) :
    ((a.seq b).seq d).Along (a.seq (b.seq d)) := by
  refine ⟨funext (fun _ => List.append_assoc ..), _, s.relatedBy a.a b.a d.a, fun i => ?_⟩
  simp only [seq_valueAt]
  exact ⟨_, rfl, C.verticalTransport_link (a.staged i) (b.staged i) (d.staged i) rfl rfl⟩

def transport (a : GradedLabel A T x y) (g : Interval) : GradedLabel A T x y where
  a := T.map (pointReparam A x y g).hom a.a
  intervals := Intervals.scale g a.intervals
  relativeMarks := a.relativeMarks
  staged i := by
    rw [(pointReparam A x y g).over.valueAt]
    exact (a.staged i).rescale g

def stack (a : GradedLabel A T x y) (b : GradedLabel A T y z) (g : OrderedPair) :
    GradedLabel A T x z where
  a := T.map (pointStack A x y z g).hom (T.pair a.a b.a)
  intervals := Intervals.orderedPair a.intervals b.intervals g
  relativeMarks i := a.relativeMarks i ++ b.relativeMarks i
  staged i := by
    rw [(pointStack A x y z g).over.valueAt, T.valueAt_pair]
    exact (a.staged i).concat (b.staged i) rfl g

lemma transport_along (a : GradedLabel A T x y) (g : Interval) :
    a.Along (a.transport g) := by
  have h := (pointReparam A x y g).via.eval T a.a
  rw [T.map_id] at h
  refine ⟨rfl, _, h, fun i => ?_⟩
  dsimp only [transport]
  rw [(pointReparam A x y g).over.valueAt]
  have v :=
    (C.verticalComposition (boundaryPair x y)).rescale_representsSlide_of_curve (a.staged i) 1 g
      (reparametrizationPath _ _) rfl
  rw [Intervals.scale_one] at v
  exact ⟨_, rfl, v⟩

lemma stack_along (a : GradedLabel A T x y) (b : GradedLabel A T y z) (g : OrderedPair) :
    (a.seq b).Along (a.stack b g) := by
  have h := (pointStack A x y z g).via.eval T (T.pair a.a b.a)
  simp only [T.valueAt_pair] at h
  refine ⟨rfl, _, h, fun i => ?_⟩
  rw [seq_valueAt]
  dsimp only [seq, stack]
  rw [(pointStack A x y z g).over.valueAt, T.valueAt_pair]
  exact ⟨_, rfl, C.verticalTransport_phase (a.staged i) (b.staged i) rfl .half g⟩

end GradedLabel

end

end OAI.Geometry.Skein.DiskEnhancement
