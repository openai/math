import OAI.CategoryTheory.GroupoidCoefficients.AcyclicExtensions
import OAI.CategoryTheory.GroupoidCoefficients.EvaluationOnFactors
import OAI.CategoryTheory.GroupoidCoefficients.ExcisionCriteria
import OAI.RepresentationTheory.Graded.MatrixShapiro

/-!
Adjoining a leaf gives fully faithful induction on coefficient categories. The generator filtration
controls the comparison with restriction.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}
variable {X Y Z T : PresentedGroupoid}

namespace LeafExtension
variable {F : X.V ⥤ Y.V} (l : LeafExtension F)

abbrev outer (a : l.L) := Y.src (l.newEdge a)

include l in
lemma inj : Function.Injective F.obj :=
  fun _ _ e => Sum.inl.inj (l.vertices.injective
    (a₁ := Sum.inl _) (a₂ := Sum.inl _) e)

lemma φ_inj : Function.Injective l.φ :=
  fun _ _ e => Sum.inl.inj (l.edges.injective
    (a₁ := Sum.inl _) (a₂ := Sum.inl _) e)

/-- Active vertices. -/
def activeVertices (s : Finset l.L) : Set Y.V := Set.range F.obj ∪ (l.outer '' s)

/-- Active generators. -/
def gens (s : Finset l.L) : Set Y.E := Set.range l.φ ∪ (l.newEdge '' s)

lemma activeVertices_mono : Monotone l.activeVertices :=
  fun _ _ h => Set.union_subset_union le_rfl (Set.image_mono h)

lemma gens_mono : Monotone l.gens :=
  fun _ _ h => Set.union_subset_union le_rfl (Set.image_mono h)

lemma activeVertices_cover (y) : ∃ s, y ∈ l.activeVertices s := by
  obtain ⟨x, rfl⟩ := l.vertices.surjective y
  cases x with
  | inl v => exact ⟨∅,.inl ⟨v,rfl⟩⟩
  | inr a => exact ⟨{a},.inr ⟨a,by simp,rfl⟩⟩

lemma gens_cover (e) : ∃ s, e ∈ l.gens s := by
  obtain ⟨x, rfl⟩ := l.edges.surjective e
  cases x with
  | inl v => exact ⟨∅,.inl ⟨v,rfl⟩⟩
  | inr a => exact ⟨{a},.inr ⟨a,by simp,rfl⟩⟩

lemma activeVertices_insert (a s) :
    l.activeVertices (insert a s) = insert (l.outer a) (l.activeVertices s) := by
  simp [activeVertices, Set.image_insert_eq, Set.union_insert]

lemma gens_insert (a s) : l.gens (insert a s) = insert (l.newEdge a) (l.gens s) := by
  simp [gens, Set.image_insert_eq, Set.union_insert]

lemma tgt_mem (a s) : Y.tgt (l.newEdge a) ∈ l.activeVertices s :=
  .inl ⟨_, (l.tgt a).symm⟩

lemma both (s) : ∀ e ∈ l.gens s, Y.src e ∈ l.activeVertices s ∧ Y.tgt e ∈ l.activeVertices s := by
  rintro _ (⟨e,rfl⟩|⟨a,ha,rfl⟩)
  · exact ⟨.inl ⟨_, l.preservesGenerators.src e⟩, .inl ⟨_, l.preservesGenerators.tgt e⟩⟩
  · exact ⟨.inr ⟨a, ha, rfl⟩, l.tgt_mem a s⟩

lemma src_not_mem {s : Finset l.L} {a} (ha : a ∉ s) : Y.src (l.newEdge a) ∉ l.activeVertices s := by
  rintro (⟨x,e⟩|⟨b,hb,e⟩)
  · cases l.vertices.injective (a₁ := .inl x) (a₂ := .inr a) e
  · cases l.vertices.injective (a₁ := .inr b) (a₂ := .inr a) e
    exact ha hb

end LeafExtension

lemma CoefficientSystem.FreeFactors.acyclicQuotient {O : GroupoidCoefficients.CoefficientSystem S}
    (L : O.FreeFactors) (B : GroupSplitting h S R)
    {F : X.V ⥤ Y.V} (l : LeafExtension F) :
    AcyclicQuotient (O.groupoidSystem.ceAlgebra B Y).dg.toComplex
      ((O.groupoidSystem.algebra Y).coefficientSpan (B.productGroup Y.V)
          (L.supportedOn Y (Set.range F.obj) (Set.range l.φ))) ⊤ := by
  refine GradedEquivariantDGA.acyclicQuotient_top_of_directedCover (B.productGroup Y.V) ?_
    (L.supportedOn_exhaust l.activeVertices_mono l.gens_mono l.activeVertices_cover l.gens_cover) ?_
  · exact fun _ _ h => L.supportedOn_mono (l.activeVertices_mono h) (l.gens_mono h)
  · intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [LeafExtension.activeVertices, LeafExtension.gens, Finset.coe_empty,
          Set.image_empty, Set.union_empty]
      exact AcyclicQuotient.refl ..
    | @insert a s ha ih =>
      rw [l.activeVertices_insert, l.gens_insert]
      have p := L.supportedOn_intermediateSubspace (l.both s) (l.src_not_mem ha) (l.tgt_mem a s)
      exact ih.trans (GradedEquivariantDGA.intermediateSubspace _ (L.supportedOn_gauge _ _)
          p).acyclicQuotient

namespace Restriction

variable {I J K : Type} {f : I → J} {g : J → K}
    {D : GradedEquivariantDGA (productGroup S I)} {E : GradedEquivariantDGA (productGroup S J)}
      {D' : GradedEquivariantDGA (productGroup S K)}
    (B : GroupSplitting h S R)

abbrev dgCategory (D : GradedEquivariantDGA (productGroup S I)) : DGCat :=
  (D.ceAlgebra (B.productGroup I)).dgCategory

abbrev induced (m : D.Map E (pullCoordinates f)) :
    dgCategory B D ⟶ dgCategory B E :=
  (m.cross ((GroupMap.id B).mapProduct f)).post

lemma induced_comp (m : D.Map E (pullCoordinates f)) (n : E.Map D' (pullCoordinates g))
    {k : I → K} (r : D.Map D' (pullCoordinates k)) (e : ∀ i, g (f i) = k i)
    (c : ∀ x, n.h (m.h x) = r.h x) :
    induced B m ≫ induced B n = induced B r := by
  obtain rfl : g ∘ f = k := funext e
  refine EquivariantDGA.Map.post_comp _ _ _ (fun _ => rfl) ?_
  intro a
  rw [GradedEquivariantDGA.Map.cross_cross]
  exact GradedEquivariantDGA.Map.cross_congr _ _ _ _ (fun _ => rfl) c a

lemma induced_retract (m : D.Map E (pullCoordinates f)) {g : J → I}
    (n : E.Map D (pullCoordinates g))
    (e : ∀ i, g (f i) = i) (c : ∀ x, n.h (m.h x) = x) :
    induced B m ≫ induced B n = 𝟙 _ := by
  rw [induced_comp B m n (k := id) (.id D) e c]
  exact EquivariantDGA.Map.post_id _ _ _ (fun _ => rfl)
    (GradedEquivariantDGA.Map.cross_self _ _ (fun _ => rfl) (fun _ => rfl))

lemma fullyFaithful_vertical {E : GradedEquivariantDGA (productGroup S I)} (m : D.Hom E)
    (q : QuasiIso (D.ceAlgebra (B.productGroup I)).dg.toComplex
        (E.ceAlgebra (B.productGroup I)).dg.toComplex
      (m.cross (.id (B.productGroup I))).h.toLinearMap) :
    DGCat.QuasiFullyFaithful (induced B (f := id) m) := by
  intro x y
  exact IdentifiesRep.quasi (l := (m.cross (.id (B.productGroup I))).h.toLinearMap)
    (LabelledWord.pushAlign x id) (LabelledWord.pushAlign y id)
    (D.ceAlgebra (B.productGroup I)).equivariantStructure.equivariantComplex (E.ceAlgebra (B.productGroup I)).equivariantStructure.equivariantComplex
    (m.cross (.id (B.productGroup I))).intertwine q.chainCompatible
    (B.productGroup I).reductive (B.productGroup I).reductive surjective_id q.quasi

end Restriction

open Restriction

namespace CoefficientSystem

variable (O : GroupoidCoefficients.CoefficientSystem S)

abbrev pullback (F : X.V ⥤ Y.V) : AlgebraFamily (Y.holonomySpace S) (O.family X).A :=
  (O.family X).algebraFamily.base (PresentedGroupoid.pullback S F) (pullCoordinates_arrow S F.obj)

def inducedBaseMap (F : X.V ⥤ Y.V) :
    (O.groupoidSystem.algebra X).Map (O.pullback F).gradedEquivariantDGA (pullCoordinates F.obj) :=
  ((O.family X).algebraFamily.toBase (PresentedGroupoid.pullback S F)
      (pullCoordinates_arrow S F.obj)).gradedEquivariantDGA

lemma eval_outward (F : X.V ⥤ Y.V) (y a) :
    (Y.holonomySpace S).evalTensor y ((O.inducedBaseMap F).h a) = O.evaluate X
      (PresentedGroupoid.pullback S F y) a :=
  ((O.family X).algebraFamily.toBase (PresentedGroupoid.pullback S F)
      (pullCoordinates_arrow S F.obj)).eval_take ..

def pulledMap (F : X.V ⥤ Y.V) :
    (O.pullback F).Hom (O.family Y).algebraFamily where
  val := (O.map F).val
  poly := (O.map F).poly
  scales := (O.map F).scales
  equiv := (O.map F).equiv
  comm := (O.map F).comm
  one := (O.map F).one
  mul := (O.map F).mul

abbrev inducedInclusion (F : X.V ⥤ Y.V) :
    (O.pullback F).gradedEquivariantDGA.Hom (O.groupoidSystem.algebra Y) :=
  (O.pulledMap F).gradedEquivariantDGA

lemma evaluate_inducedInclusion (F : X.V ⥤ Y.V) (y a) :
    O.evaluate Y y ((O.inducedInclusion F).h a) = (O.map F).val y
      ((Y.holonomySpace S).evalTensor y a) :=
  (O.pulledMap F).eval_take ..

lemma inducedInclusion_outward (F : X.V ⥤ Y.V) (a) :
    (O.inducedInclusion F).h ((O.inducedBaseMap F).h a) = (O.groupoidSystem.induced F).h a :=
  O.evaluate_ext fun y => by rw [O.evaluate_row,O.evaluate_inducedInclusion,O.eval_outward]

lemma inducedMap_send (B : GroupSplitting h S R) (F : X.V ⥤ Y.V) :
    induced B (O.inducedBaseMap F) ≫ induced B (f := id) (O.inducedInclusion F) =
      O.groupoidSystem.mapCategory B F :=
  induced_comp B (O.inducedBaseMap F) (g := id) (O.inducedInclusion F) (O.groupoidSystem.induced F)
    (fun _ => rfl) (O.inducedInclusion_outward F)

namespace FreeFactors

variable {O} (L : O.FreeFactors) (B : GroupSplitting h S R)
    {F : X.V ⥤ Y.V} (l : LeafExtension F)

include L l
lemma inducedInclusion_inj : Function.Injective (O.inducedInclusion F).h := by
  intro a b e
  refine (Y.holonomySpace S).evalTensor_ext (fun y => L.mapFactors_injective l.inj l.φ_inj ?_)
  rw [← L.map F l.φ l.preservesGenerators y, ← L.map F l.φ l.preservesGenerators y,
    ← O.evaluate_inducedInclusion, ← O.evaluate_inducedInclusion, e]

lemma inducedInclusion_range :
    (O.inducedInclusion F).h.toLinearMap.range = L.supportedOn Y (Set.range F.obj)
      (Set.range l.φ) := by
  apply le_antisymm
  · rintro _ ⟨a, rfl⟩
    refine L.mem_supportedOn.mpr (fun y => ?_)
    rw [AlgHom.toLinearMap_apply, O.evaluate_inducedInclusion, L.map F l.φ l.preservesGenerators,
        ← L.range_mapFactors]
    exact ⟨_, rfl⟩
  · intro a ha
    obtain ⟨r, h⟩ := (L.mapFactors F l.φ).lin.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (L.mapFactors_injective l.inj l.φ_inj))
    refine ⟨TensorProduct.map LinearMap.id r a, O.evaluate_ext fun y => ?_⟩
    rw [AlgHom.toLinearMap_apply, O.evaluate_inducedInclusion, L.map F l.φ l.preservesGenerators,
        ParameterSpace.evalTensor_map]
    obtain ⟨b, e⟩ := show O.evaluate Y y a ∈ (L.mapFactors F l.φ).lin.range from
      (L.range_mapFactors F l.φ).symm ▸ L.mem_supportedOn.mp ha y
    refine Eq.trans ?_ e
    exact congrArg (L.mapFactors F l.φ).lin
      ((congrArg r e.symm).trans (DFunLike.congr_fun h b))

lemma fullyFaithful_inducedInclusion :
    DGCat.QuasiFullyFaithful (induced B (f := id) (O.inducedInclusion F)) :=
  fullyFaithful_vertical B (O.inducedInclusion F)
    ((O.inducedInclusion F).crossing (B.productGroup Y.V) (L.inducedInclusion_inj l)
        (L.inducedInclusion_range l) (L.acyclicQuotient B l))

end FreeFactors
end CoefficientSystem

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  BigradedDG _root_.CategoryTheory DG OAI.Geometry.Skein.EnhancedSewing

variable {P N : Type} [Group P] [Group N]
variable {S : DilationGroup P} {R : DilationGroup N} {h : PhaseMode}

namespace Restriction
variable {P' N' : Type} [Group P'] [Group N'] {S' : DilationGroup P'} {R' : DilationGroup N'}
variable {X : ParameterSpace S} {Y : ParameterSpace S'} {p : P' →* P}

structure GaugeSection (q : Y.Map X p) (i : P →* P') where
  sectionMap : X.Map Y i
  cut (x) : q (sectionMap x) = x
  trim (t) : p (i t) = t
  gaugeCorrection : Y.X → P'
  reg : IsRegular Y.O S'.O gaugeCorrection
  level (y) : p (gaugeCorrection y) = 1
  turn (y) : Y.act (gaugeCorrection y) y = sectionMap (q y)
  gauge_recovery (x g) : i (p g) * gaugeCorrection (Y.act g⁻¹ (sectionMap x)) = g

namespace GaugeSection

variable {A : Type} [Ring A] [_root_.Algebra ℂ A]
variable {q : Y.Map X p} {i : P →* P'}
    (h : GaugeSection q i) (a : S'.DilationMap S p) (D : AlgebraFamily X A)

def sectionPullback : (D.base q a).Map D h.sectionMap where
  val _ := LinearMap.id
  poly _ := IsPolynomial.const _
  scales _ _ _ := rfl
  equiv g _ w := by
    change D.ρ g w = D.ρ (p (i g)) w
    rw [h.trim]
  comm x w := by
    change D.d x w = D.d (q (h.sectionMap x)) w
    rw [h.cut]
  one _ := rfl
  mul _ _ _ := rfl

lemma eval_inward (x z) :
    X.evalTensor x ((h.sectionPullback a D).take z) = Y.evalTensor (h.sectionMap x) z :=
  (h.sectionPullback a D).eval_take ..

lemma retract (z) :
    (h.sectionPullback a D).take ((D.toBase q a).take z) = z :=
  X.evalTensor_ext fun x => by
    rw [eval_inward, (D.toBase q a).eval_take, h.cut]
    rfl

lemma eval_gauged (x g z) :
    X.evalTensor x ((h.sectionPullback a D).take ((D.base q a).gradedEquivariantDGA.ρ g z)) =
      D.ρ (p g) (Y.evalTensor (Y.act g⁻¹ (h.sectionMap x)) z) := by
  rw [h.eval_inward]
  exact (D.base q a).toDifferentialFamily.eval_gauge ..

lemma induced
    (θ : P' → X.CoordinateRing ⊗[ℂ] A) (hp : IsPolynomial S'.O θ)
    (e : ∀ t g, θ (i t * g) = D.gradedEquivariantDGA.ρ t (θ g)) :
    ∃! z, ∀ g, (h.sectionPullback a D).take ((D.base q a).gradedEquivariantDGA.ρ g z) = θ g := by
  let f := fun y => X.evalTensor (q y) (θ (h.gaugeCorrection y))
  have hf : IsPolynomial Y.O f :=
    (hp.comp h.reg).app (l := fun y => X.evalTensor (q y))
      (fun v => (X.poly_evalTensor v).comp q.reg)
  refine ⟨Y.writeVector f, ?_, ?_⟩
  · intro g
    refine X.evalTensor_ext fun x => ?_
    rw [eval_gauged, Y.evalTensor_writeVector hf]
    unfold f
    have eq := e (p g) (h.gaugeCorrection (Y.act g⁻¹ (h.sectionMap x)))
    rw [h.gauge_recovery] at eq
    rw [q.act, h.cut, map_inv, eq]
    exact (D.toDifferentialFamily.eval_gauge ..).symm
  · intro z hz
    refine Y.evalTensor_ext fun y => ?_
    rw [Y.evalTensor_writeVector hf]
    unfold f
    rw [← hz, eval_gauged, h.level, RationalRep.one, ← h.turn,
        ← Y.act_mul, inv_mul_cancel, Y.act_one]

end GaugeSection

/-- The shadow hypothesis is automatic for a split inclusion. -/
lemma split_of_retraction {G G' : Type} [Group G] [Group G']
    {O : CoordinateRing G} {O' : CoordinateRing G'} {B : SemidirectProduct S R O}
      {B' : SemidirectProduct S' R' O'}
    (m : B.Map B') (a : S'.DilationMap S p) (r : ∀ x, p (m.p x) = x) :
    m.HasEquivariantProjection := by
  refine ⟨fun g => (B.tail (p g)⁻¹)⁻¹,
    R.regular.reg_inv.comp (B.reg_tail.comp (S.regular.reg_inv.comp a.reg)), ?_⟩
  intro n g
  dsimp only
  rw [map_mul, r, mul_inv_rev, ← map_inv B.inc, B.tail_mul_inc, mul_inv_rev, inv_inv]

variable {I J : Type} (B : GroupSplitting h S R)

lemma fullyFaithful_shapiro {D : GradedEquivariantDGA (productGroup S I)}
    {E : GradedEquivariantDGA (productGroup S J)}
    {π : J → I} (n : E.Map D (pullCoordinates π))
    (sh : ((GroupMap.id B).mapProduct π).HasEquivariantProjection)
    (bd : BoundedBelow D.dg.toComplex 0)
    (ind : ((GroupMap.id B).mapProduct π).Induced E.ρ D.ρ n.h.toLinearMap) :
    DGCat.QuasiFullyFaithful (induced B n) := by
  intro x y
  exact (SemidirectProduct.Map.matrix_shapiro (m := (GroupMap.id B).mapProduct π)
    (a := n.h.toLinearMap) (LabelledWord.pushAlign x π) (LabelledWord.pushAlign y π) sh
    E.compatibleAction.compatibleAction D.compatibleAction.compatibleAction bd n.intertwine n.dmap.chainCompatible ind).quasi

lemma fullyFaithful_gaugeSection {X : ParameterSpace (productGroup S I)}
    {Y : ParameterSpace (productGroup S J)}
    {f : I → J} {π : J → I} (e : ∀ i, π (f i) = i)
    {q : Y.Map X (pullCoordinates f)} (s : GaugeSection q (pullCoordinates π))
    {A : Type} [Ring A] [_root_.Algebra ℂ A] (D : AlgebraFamily X A)
      (bd : BoundedBelow D.dg.toComplex 0) :
    DGCat.QuasiFullyFaithful (induced B (D.toBase q
          (pullCoordinates_arrow S f)).gradedEquivariantDGA) := by
  let a := pullCoordinates_arrow S f
  let n := (s.sectionPullback a D).gradedEquivariantDGA
  have h : DGCat.QuasiFullyFaithful (induced B n) :=
    fullyFaithful_shapiro B n (split_of_retraction _ a s.trim) bd (s.induced a D)
  refine DGCat.QuasiFullyFaithful.left ?_ h
  rw [induced_retract _ _ _ e (s.retract a D)]
  exact (DGCat.dk_iso _).1

end Restriction

open Restriction

variable {X Y : PresentedGroupoid} {F : X.V ⥤ Y.V}

namespace LeafExtension

variable (l : LeafExtension F)

lemma cases_v (v : Y.V) : (∃ x, v = F.obj x) ∨ (∃ a, v = l.outer a) := by
  obtain ⟨x, rfl⟩ := l.vertices.surjective v
  cases x with
  | inl w => exact .inl ⟨w,rfl⟩
  | inr a => exact .inr ⟨a,rfl⟩

lemma cases_e (e : Y.E) : (∃ x, e = l.φ x) ∨ (∃ a, e = l.newEdge a) := by
  obtain ⟨x, rfl⟩ := l.edges.surjective e
  cases x with
  | inl w => exact .inl ⟨w,rfl⟩
  | inr a => exact .inr ⟨a,rfl⟩

/-- Vertex retraction. -/
def root : Y.V → X.V :=
  Sum.elim id l.inner ∘ (Equiv.ofBijective _ l.vertices).symm

lemma root_obj (v) : l.root (F.obj v) = v :=
  congrArg (Sum.elim id l.inner)
    ((Equiv.ofBijective _ l.vertices).symm_apply_apply (.inl v))

lemma root_outer (a) : l.root (l.outer a) = l.inner a :=
  congrArg (Sum.elim id l.inner)
    ((Equiv.ofBijective _ l.vertices).symm_apply_apply (.inr a))

variable (S)

def extendByOne (x : (X.holonomySpace S).X) : (Y.holonomySpace S).X :=
  Sum.elim x (fun _ => 1) ∘ (Equiv.ofBijective _ l.edges).symm

lemma extendByOne_old (x e) : l.extendByOne S x (l.φ e) = x e :=
  congrArg (Sum.elim x (fun _ => 1))
    ((Equiv.ofBijective _ l.edges).symm_apply_apply (.inl e))

lemma extendByOne_extra (x a) : l.extendByOne S x (l.newEdge a) = 1 :=
  congrArg (Sum.elim x (fun _ => 1))
    ((Equiv.ofBijective _ l.edges).symm_apply_apply (.inr a))

private lemma act (X : PresentedGroupoid) (g x e) :
    (X.holonomySpace S).act g x e = g (X.tgt e) * x e * (g (X.src e))⁻¹ := rfl

def sectionMap : (X.holonomySpace S).Map (Y.holonomySpace S) (pullCoordinates l.root) where
  toFun := l.extendByOne S
  reg := by
    refine IsRegular.pi ?_
    intro e
    rcases l.cases_e e with ⟨e,rfl⟩|⟨a,rfl⟩
    · simp only [extendByOne_old]
      exact IsRegular.eval (fun _ => S.O) e
    · simp only [extendByOne_extra]; exact IsRegular.const _
  dilate z x := by
    funext e
    change _ = S.dilate z (l.extendByOne S x e)
    rcases l.cases_e e with ⟨e,rfl⟩|⟨a,rfl⟩
    · rw [extendByOne_old, extendByOne_old]; rfl
    · rw [extendByOne_extra, extendByOne_extra, map_one]
  act g x := by
    funext e
    change _ = g (l.root (Y.tgt e)) * l.extendByOne S x e * (g (l.root (Y.src e)))⁻¹
    rcases l.cases_e e with ⟨e,rfl⟩|⟨a,rfl⟩
    · rw [extendByOne_old, extendByOne_old, ← l.preservesGenerators.src,
          ← l.preservesGenerators.tgt,
        l.root_obj, l.root_obj, act]
    · rw [extendByOne_extra, extendByOne_extra, l.tgt, l.root_obj,
        show Y.src (l.newEdge a) = l.outer a from rfl,
        l.root_outer, mul_one, mul_inv_cancel]

def gaugeCorrection (y : (Y.holonomySpace S).X) : Y.V → P :=
  Sum.elim (fun _ => 1) (fun a => y (l.newEdge a)) ∘ (Equiv.ofBijective _ l.vertices).symm

lemma gaugeCorrection_obj (y v) : l.gaugeCorrection S y (F.obj v) = 1 :=
  congrArg (Sum.elim (fun _ => 1) (fun a => y (l.newEdge a)))
    ((Equiv.ofBijective _ l.vertices).symm_apply_apply (.inl v))

lemma gaugeCorrection_outer (y a) : l.gaugeCorrection S y (l.outer a) = y (l.newEdge a) :=
  congrArg (Sum.elim (fun _ => 1) (fun a => y (l.newEdge a)))
    ((Equiv.ofBijective _ l.vertices).symm_apply_apply (.inr a))

def gaugeSection : GaugeSection (PresentedGroupoid.pullback S F) (pullCoordinates l.root) where
  sectionMap := l.sectionMap S
  cut x := funext fun e => (l.preservesGenerators.pullback_edge ..).trans (l.extendByOne_old S x e)
  trim g := funext fun v => congrArg g (l.root_obj v)
  gaugeCorrection := l.gaugeCorrection S
  reg := by
    refine IsRegular.pi ?_
    intro v
    rcases l.cases_v v with ⟨v,rfl⟩|⟨a,rfl⟩
    · simp only [gaugeCorrection_obj]; exact IsRegular.const _
    · simp only [gaugeCorrection_outer]; exact IsRegular.eval (fun _ => S.O) (l.newEdge a)
  level y := funext (l.gaugeCorrection_obj S y)
  turn y := by
    funext e
    change _ = l.extendByOne S (PresentedGroupoid.pullback S F y) e
    rcases l.cases_e e with ⟨e,rfl⟩|⟨a,rfl⟩
    · rw [extendByOne_old, l.preservesGenerators.pullback_edge, act, ← l.preservesGenerators.tgt,
          ← l.preservesGenerators.src,
        gaugeCorrection_obj, gaugeCorrection_obj, one_mul, inv_one, mul_one]
    · rw [extendByOne_extra, act, l.tgt, gaugeCorrection_obj, one_mul,
        show Y.src (l.newEdge a) = l.outer a from rfl, gaugeCorrection_outer, mul_inv_cancel]
  gauge_recovery x g := by
    funext v
    change g (F.obj (l.root v)) *
      l.gaugeCorrection S ((Y.holonomySpace S).act g⁻¹ (l.extendByOne S x)) v = g v
    rcases l.cases_v v with ⟨v,rfl⟩|⟨a,rfl⟩
    · rw [root_obj, gaugeCorrection_obj, mul_one]
    · rw [root_outer, gaugeCorrection_outer, act, extendByOne_extra, l.tgt, mul_one,
        Pi.inv_apply, Pi.inv_apply, inv_inv, mul_inv_cancel_left]

end LeafExtension

lemma WeightedFamily.section_floor {X : ParameterSpace S} (D : WeightedFamily X) :
    BoundedBelow D.algebraFamily.dg.toComplex 0 :=
  DifferentialFamily.within_levels (q := fun d => 0 ≤ d) D.weighted.within

lemma CoefficientSystem.fullyFaithful_outward (O : GroupoidCoefficients.CoefficientSystem S)
    (B : GroupSplitting h S R) (l : LeafExtension F) :
    DGCat.QuasiFullyFaithful (induced B (O.inducedBaseMap F)) :=
  fullyFaithful_gaugeSection B l.root_obj (l.gaugeSection S) (O.family X).algebraFamily
    (O.family X).section_floor

lemma CoefficientSystem.FreeFactors.fullyFaithful_leafExtension
    {O : GroupoidCoefficients.CoefficientSystem S} (L : O.FreeFactors) (B : GroupSplitting h S R)
    (l : LeafExtension F) : DGCat.QuasiFullyFaithful (O.groupoidSystem.mapCategory B F) := by
  rw [← O.inducedMap_send]
  exact (O.fullyFaithful_outward B l).comp (L.fullyFaithful_inducedInclusion B l)

end

end OAI.CategoryTheory.GroupoidCoefficients
