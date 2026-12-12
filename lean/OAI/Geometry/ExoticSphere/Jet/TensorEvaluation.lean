import OAI.CategoryTheory.BigradedDG.SquareZero.GradedLifts
import OAI.Geometry.ExoticSphere.Jet.CoefficientComparison
import OAI.Geometry.ExoticSphere.Jet.HomogeneousBounds
import OAI.RepresentationTheory.Graded.ConeAcyclicity
import OAI.RepresentationTheory.Graded.KoszulTransfer
import OAI.RepresentationTheory.Graded.MarkedClasses

/-!
The diagonal Chevalley–Eilenberg comparison on a marked object intertwines both tensor actions.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.RepresentationTheory.Graded.SemidirectProduct

variable {U : Type} [AddCommGroup U] [Module ℂ U] {C : Complex ℂ U}
    {ρ : RationalRep (S.O.prod S.O) U}
    {B : SemidirectProduct S R O} {h : (S.prod S).CompatibleAction C ρ}

structure TensorCalculation (B : SemidirectProduct S R O) (h : (S.prod S).CompatibleAction C ρ)
    (b : BimoduleActions (R.form True) ((B.prod B).fullCE h)) where
  action : DgAction ((R.prod R).form True) ((B.prod B).fullCE h)
  restrictsToBimodule : action.RestrictsToBimodule b
  hit_tmul (a c : (R.prod R).Form True) (x : U) :
    action.action a (c ⊗ₜ[ℂ] x) = (a * c) ⊗ₜ[ℂ] x

namespace TensorCalculation

variable {b : BimoduleActions (R.form True) ((B.prod B).fullCE h)}
    (r : TensorCalculation B h b)

section ball
variable {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {D : DGAlgebra ℂ A} {α : RationalRep S.O A}
    (γ : S.EquivariantAlgebra D α)
    (l : U →ₗ[ℂ] A)

abbrev tensorFunctional (B : SemidirectProduct S R O) (_γ : S.EquivariantAlgebra D α)
    (l : U →ₗ[ℂ] A) :
    (R.prod R).Form True ⊗[ℂ] U →ₗ[ℂ] FormsWithCoefficients R D :=
  (Map.diag B).raw l

private lemma map_left_action (p : (B.prod B).Map B) (hp : ∀ x, p.p (x, x) = x)
    (a z) :
    tensorFunctional B γ l (r.action.action (p.forms a) z) =
      GradedTensor.left _ _ a * tensorFunctional B γ l z := by
  have e : p.comp (Map.diag B) = Map.id B := Map.ext hp
  have E : (Map.diag B).forms (p.forms a) = a := by
    change ((Map.diag B).forms.comp p.forms) a = a
    rw [← Map.forms_comp, e, Map.forms_id]
    rfl
  induction z with
  | add => simp only [map_add, mul_add, *]
  | tmul c x =>
    rw [r.hit_tmul]
    change GradedTensor.tmul _ _ ((Map.diag B).forms (p.forms a * c)) (l x) =
      GradedTensor.left _ _ a * GradedTensor.tmul _ _ ((Map.diag B).forms c) (l x)
    rw [map_mul, E, GradedTensor.left_apply, GradedTensor.tmul_mul_left]

include r

lemma cut_left (a z) :
    tensorFunctional B γ l (b.left a z) =
      GradedTensor.left _ _ a * tensorFunctional B γ l z := by
  rw [← r.restrictsToBimodule.left]
  exact r.map_left_action γ l (Map.fst B B) (fun _ => rfl) a z

lemma cut_right (sup : (underlyingGrading D).Supercommutative)
    (gr : OAI.RepresentationTheory.Graded.PreservesDegree ((B.prod B).fullCE h).toGrading (B.coefficientDGA γ).toGrading
        (tensorFunctional B γ l))
    (z a) :
    tensorFunctional B γ l (b.right z a) =
      tensorFunctional B γ l z * GradedTensor.left _ _ a := by
  induction a using (R.formGrading True).induction with
  | A => simp only [map_add, mul_add, *]
  | H i a ha =>
    obtain ⟨u, rfl⟩ : ∃ u, scale ((B.prod B).fullCE h).toGrading (signElement i) u = z :=
      ⟨scale _ (signElement i) z, by rw [← RationalRep.mul, signElement_sq, RationalRep.one]⟩
    rw [← r.restrictsToBimodule.right ha]
    refine (r.map_left_action γ l (Map.snd B B) (fun _ => rfl) a u).trans ?_
    rw [gr.scale]
    exact (B.coefficientDGA_super γ sup).mul_eq_sign_swap ((B.coefficientDGA_left γ).graded ha) _

end ball

private def confluence (R : DilationGroup N) :
    ProductDiagram (R.prod R) R R where
  l := ⟨_, (DilationGroup.DilationMap.id R).pair (.one _ _)⟩
  r := ⟨_, (DilationGroup.DilationMap.one _ _).pair (.id R)⟩
  commute x y := by change (x,1) * (1,y) = (1,y) * (x,1); simp
  fst := ⟨_, .fst _ _⟩
  snd := ⟨_, .snd _ _⟩
  fst_l _ := rfl
  fst_r _ := rfl
  snd_l _ := rfl
  snd_r _ := rfl
  both x := by change (x.1,1) * (1,x.2) = x; simp

include r in
lemma span (p : (R.prod R).Form True ⊗[ℂ] U → Prop)
    (zero : p 0)
    (add : ∀ t u, p t → p u → p (t + u))
    (left : ∀ a t, p t → p (b.left a t))
    (right : ∀ t a, p t → p (b.right t a))
    (gen : ∀ x, p (1 ⊗ₜ[ℂ] x)) :
    ∀ z, p z := by
  intro z
  induction z with
  | add => apply add <;> assumption
  | tmul a x =>
    obtain ⟨y, rfl⟩ := (confluence R).externalTensor.surjective a
    rw [← mul_one ((confluence R).externalTensor y), ← r.hit_tmul]
    induction y using GradedTensor.induction_right with
    | zero => simpa using zero
    | add => rw [map_add, map_add, LinearMap.add_apply]; apply add <;> assumption

    | on i u v hv =>
      rw [ProductDiagram.externalTensor_tmul, r.action.mul]
      change p (r.action.action ((DilationGroup.DilationMap.fst R R).formMap id u)
        (r.action.action ((DilationGroup.DilationMap.snd R R).formMap id v) _))
      rw [r.restrictsToBimodule.left, r.restrictsToBimodule.right hv]
      apply left
      apply right
      rw [levels_fullCE, scale_tmul]
      rw [show scale ((R.prod R).formGrading True) (signElement i) 1 = 1 from
        ((R.prod R).algebraGrading True).scale_unit _]
      exact gen _

end TensorCalculation
end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

/-! The weighted chamber in the final model, on arbitrary finite locations. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J} {D : CoefficientModule S}

open OAI.CategoryTheory.FilteredDG

private lemma cell_lift
    {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    {α : RationalRep O V} {β : RationalRep O W}
    {X Y : MatrixModule O} {f : V →ₗ[ℂ] W}
    (maps : α.Intertwines β f) (inj : Function.Injective f)
    (M : X.hom Y β)
    (h : ∀ i j, ∃ v, f v = M.val i j) :
    ∃ m, X.coeff Y maps m = M := by
  choose v hv using h
  let A := Matrix.of v
  have e : Entry.map f A = M.val := Matrix.ext hv
  refine ⟨⟨A, fun g => ?_⟩, Subtype.ext e⟩
  have s : Entry.map f (X.conjugateAction Y α g A) = Entry.map f A := by
    rw [← X.conjugateAction_map Y maps, e, M.property]
  ext i j
  exact inj (congrArg (fun m => m i j) s)

variable (g : WeightedDiagramData D L) (B : SemidirectProduct S R O)
    (T : MatrixLabels L O) (x : J) [Finite (L.slotsAt x)]
    (i j : T.Label x) (n : ℕ)

omit [Finite (L.slotsAt x)] in
abbrev orderOneWeight := (((g.filteredBy B T).obj x).filtration i j).weight (1, n)

def homogeneousEntry :
    (T.matrixModule i).hom (T.matrixModule j) ((L.split B x).diagonalAction
        (homogeneousPart D L x n).ρ) →ₗ[ℂ]
      (orderOneWeight g B T x i j n).S :=
  ((T.matrixModule i).coeff (T.matrixModule j) ((L.split B x).diagonalAction_maps
        (coefficientInclusion_maps g x n))).codRestrict _
    (fun m => (g.weight_entries B T x i j _ _).mpr
      (fun a b => (coefficientInclusion_rotor g x n B).mem (m.val a b)))

lemma homogeneousEntry_crossing :
    QuasiIso ((T.matrixModule i).cx (T.matrixModule j) ((L.split B x).equivariantComplex
          (homogeneousPart D L x n).compatible_trivialDifferential))
      (orderOneWeight g B T x i j n).S.cx
      (homogeneousEntry g B T x i j n) := by
  apply QuasiIso.bij
  · exact (chainCompatible_map (orderOneWeight g B T x i j n).inclusion).cancel_left
      (orderOneWeight g B T x i j n).uniq
      ((T.matrixModule i).chainCompatible_coeff (T.matrixModule j) ((L.split B x).equivariantComplex (homogeneousPart D L x n).compatible_trivialDifferential)
        ((L.split B x).equivariantComplex (g.gauge.equivariantAlgebra x).compatibleAction)
        ((L.split B x).diagonalAction_maps (coefficientInclusion_maps g x n))
        ((L.split B x).fullCE_coeff (homogeneousPart D L x n).compatible_trivialDifferential (g.gauge.equivariantAlgebra x).compatibleAction
          (coefficientInclusion_maps g x n) (coefficientInclusion_link g x n)))
  constructor
  · intro m m' e
    refine Subtype.ext (Matrix.ext (fun a b => ?_))
    refine (coefficientInclusion_rotor g x n B).inj ?_
    exact congrArg (fun t => t.val.val a b) e
  · rintro ⟨m, hm⟩
    obtain ⟨u, e⟩ := cell_lift (X := T.matrixModule i) (Y := T.matrixModule j)
      ((L.split B x).diagonalAction_maps (coefficientInclusion_maps g x n)) (coefficientInclusion_rotor g x n B).inj m
      (fun a b => (coefficientInclusion_rotor g x n B).lift
        (((g.weight_entries B T x i j _ _).mp hm) a b))
    exact ⟨u, Subtype.ext e⟩

variable {U : Type} [AddCommGroup U] [Module ℂ U]
    {C : Complex ℂ U}
    {α : RationalRep ((L.dilationGroup S x).O.prod (L.dilationGroup S x).O) U}
    {l : U →ₗ[ℂ] (homogeneousPart D L x n).V}
    (h : ((L.dilationGroup S x).prod (L.dilationGroup S x)).CompatibleAction C α)
    (e : InducedAction α (homogeneousPart D L x n).ρ l)
    (lk : ChainCompatible C (homogeneousPart D L x n).diagonalComplex l)

def leadingMap (e : InducedAction α (homogeneousPart D L x n).ρ l) :
    (T.matrixModule i).toCol.hom (T.matrixModule j).toRow
      (((L.split B x).prod (L.split B x)).diagonalAction α) →ₗ[ℂ]
      (orderOneWeight g B T x i j n).S := by
  exact homogeneousEntry g B T x i j n ∘ₗ
    (T.matrixModule i).identifiesRepCol.map (T.matrixModule j).identifiesRepRow ((L.split B x).intertwinesAlong_diag e.intertwinesAlong)

include e lk in
lemma leadingMap_crossing :
    QuasiIso ((T.matrixModule i).toCol.cx (T.matrixModule j).toRow
        (((L.split B x).prod (L.split B x)).equivariantComplex h))
      (orderOneWeight g B T x i j n).S.cx
      (leadingMap g B T x i j n e) :=
  (homogeneousEntry_crossing g B T x i j n).comp
    ((L.split B x).diag_shapiro (T.matrixModule i) (T.matrixModule j) h
        (homogeneousPart D L x n).compatible_trivialDifferential e
        (homogeneousPart_lowerBound x n D) lk)

/-- Formula also after a coefficient precomposition. -/
lemma leadingMap_entry {U' : Type} [AddCommGroup U'] [Module ℂ U']
    (head : U' →ₗ[ℂ] U)
    (m : (T.matrixModule i).toCol.hom (T.matrixModule j).toRow
        (((L.split B x).prod (L.split B x)).diagonalAction α))
    (a b)
    (t : (((L.dilationGroup R x).prod (L.dilationGroup R x)).Form True) ⊗[ℂ] U')
    (mt : m.val a b = head.lTensor _ t) :
    (leadingMap g B T x i j n e m).val.val a b =
      (SemidirectProduct.Map.diag (L.split B x)).raw (coefficientInclusion g x n ∘ₗ l ∘ₗ head)
        t := by
  change (coefficientInclusion g x n).lTensor _
    ((SemidirectProduct.Map.diag (L.split B x)).raw l (m.val a b)) = _
  rw [mt]
  clear mt
  induction t with
  | add => simp only [map_add, *]
  | tmul => rfl

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J} {D : CoefficientModule S}

open OAI.CategoryTheory.BigradedDG.SquareZero OAI.CategoryTheory.FilteredDG

variable (g : WeightedDiagramData D L) (B : SemidirectProduct S R O) (T : MatrixLabels L O)

theorem baseEquivalence : BaseEquivalence (g.filterMap B T) where
  bij x i j := by
    have := g.filterMap_iso B T
    have : IsIso ((g.filterMap B T).app x) :=
      appIso (asIso (g.filterMap B T)) x
    exact (Chains.iso_iff _).mp
      (HomTransport.iso (f := asIso ((g.filterMap B T).app x))
        (HomTransport.refl ((g.filterMap B T).app x) i j))
  ess _ y := ⟨y, .refl _ _⟩
  weightZero x i j n := g.weight_tip B T x (Nat.succ_ne_zero n) i j

abbrev gradedExtension (n : ℕ) : Extension ((L.exteriorAction B).matrixDiagram T) :=
  ((baseEquivalence g B T).level n).homogeneousExtension

variable {B} in
abbrev CoefficientData (K : KernelSystem (L.exteriorAction B)) :=
  NaturalComparison (g.gauge.forms B).tensorCoefficients
    (g.gauge.reductiveAction B).tensorCoefficients K

theorem comparisonAt
    (n : ℕ) {K : KernelSystem (L.exteriorAction B)}
    (d : CoefficientData g K)
    (q : ∀ x i j,
      (K.matrixSystem T).component true x i j ⟶ (orderOneWeight g B T x i j n).S)
    (entry : ∀ x i j t a b,
      (q x i j t).val.val a b =
        d.coefficientMap x true (K.val T t a b)) :
    ∃ f : (K.matrixSystem T).Hom (gradedExtension g B T n),
      ∀ x i j, f.app true x i j = q x i j := by
  let m : Marking (baseMap (g.filterMap B T)) (K.matrixSystem T) :=
    d.entryComparison (g.gauge.equivariant_forms B)
      (g.weightAction.identifiesBase_base B T (fun x => (g.weightSplitting x).weighted.ground))
  have eq (x i j t) : m.realizeHom true x i j t = (q x i j t).val :=
    Subtype.ext (Matrix.ext (fun a b => (entry x i j t a b).symm))
  have h : m.HasWeight n := by
    intro x i j t
    rw [eq]
    exact (q x i j t).property
  refine ⟨m.transfer ((baseEquivalence g B T).level n) h, fun x i j => ?_⟩

  apply CochainMap.eq_of_apply_eq
  intro t
  apply Subtype.ext
  exact (DFunLike.congr_fun (m.projectedMap_includeWeight ((baseEquivalence g B T).level n) h true x
        i j) t).trans (eq x i j t)

end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false

open scoped TensorProduct Classical

namespace Jet.TransverseComparison
open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic

set_option backward.isDefEq.respectTransparency false

variable {P N G : Type} [Group P] [Group N] [Group G]
    {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}

open OAI.CategoryTheory.GroupoidCoefficients OAI.CategoryTheory.BigradedDG
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L : SlotSystem J}

open OAI.CategoryTheory.FilteredDG

variable [∀ x, Finite (L.slotsAt x)]
  {X : ChargedSystem.Doubled L S.O} {B : SemidirectProduct S R O}
    {K : KernelSystem (L.exteriorAction B)}

namespace LeadingTerms

open OAI.RepresentationTheory.Graded.ChargeTruncation
variable (r : KoszulTransfer L B) (s : UnmarkedCoordinates S X) (c : MarkedChart s)
  (v : KoszulComparison B X K)
  (g : WeightedDiagramData c.markedRep L)
  (T : MatrixLabels L O)
  (center : ∀ x φ, chainMap (K.eval x) (v.comparisonMap x false (s.coordinateMap x φ)) =
    ev 1 φ • (1 : (L.dilationGroup R x).Form True))
  (n : ℕ)

abbrev y : ChargedSystem.Doubled L S.O := truncateChart s.boundedSystem n

abbrev stage : KoszulComparison B (y s n) K :=
  v.pre (inclusion s.boundedSystem n) (boundedSystem_truncateChart s.boundedSystem
      n).compatibleAction

abbrev filteredStage : KernelSystem (L.exteriorAction B) := r.kernelSystem (stage s v n)

private abbrev generator (x : J) (d : Bool) :
    (y s n).obj x d →ₗ[ℂ] (filteredStage r s v n).obj x d :=
  (stage s v n).gen x d

private def tensorCalculation (x : J) :
    TensorCalculation (L.split B x) ((stage s v n).compatibleAction x true)
      ((filteredStage r s v n).bimoduleActions x true) where
  action := r.dgAction (stage s v n) x true
  restrictsToBimodule := r.«matches» (stage s v n) x true
  hit_tmul := r.actOn_tmul (stage s v n) x true

private def entryMap (x : J) : (y s n).obj x true →ₗ[ℂ] g.algebraDiagram.A x :=
  coefficientInclusion g x n ∘ₗ c.leadingMap x n

private lemma entryMap_along (x : J) :
    IntertwinesAlong (groupDiagonal _) ((y s n).act x true) (g.gauge.act x) (entryMap s c g n x) :=
  fun a u =>
    (congrArg (coefficientInclusion g x n) (c.leadingMap_intertwinesAlong x n a u)).trans
      (coefficientInclusion_maps g x n a _)

private abbrev coefficientMap (x : J) :
    (filteredStage r s v n).obj x true →ₗ[ℂ] (g.gauge.coefficientForms B).A x :=
  TensorCalculation.tensorFunctional (L.split B x) (g.gauge.equivariantAlgebra x)
    (entryMap s c g n x)

private lemma link (x : J) :
    ChainCompatible ((filteredStage r s v n).obj x true).cx
      ((g.gauge.coefficientForms B).dg x).toComplex
      (coefficientMap r s c v g n x) :=
  (SemidirectProduct.Map.diag (L.split B x)).raw_chainCompatible
    ((stage s v n).compatibleAction x true) (g.gauge.equivariantAlgebra x).compatibleAction
      (entryMap_along s c g n x)
    ((coefficientInclusion_link g x n).comp (c.leadingMap_chainCompatible x n))

private def comparison :
    CoefficientComparison (g.gauge.forms B).tensorCoefficients
      (g.gauge.reductiveAction B).tensorCoefficients (filteredStage r s v n) :=
  CoefficientComparison.ofCoefficientMap (g.gauge.equivariant_forms B) (coefficientMap r s c v g n)
    (link r s c v g n)
    (fun x => (L.split B x).intertwinesAlong_diag (entryMap_along s c g n x))
    (fun x => (tensorCalculation r s v n x).cut_left (g.gauge.equivariantAlgebra x)
        (entryMap s c g n x))
    (fun x => (tensorCalculation r s v n x).cut_right (g.gauge.equivariantAlgebra x)
        (entryMap s c g n x)
      (g.algebraDiagram.super x) (link r s c v g n x).grade)

private lemma comparison_generator (x : J) (u) :
    (comparison r s c v g n).coefficientMap x true (generator r s v n x true u) =
      homogeneousInclusion g B x n (c.leadingMap x n u) := by
  change (SemidirectProduct.Map.diag (L.split B x)).raw (entryMap s c g n x)
    (1 ⊗ₜ[ℂ] u) = _
  rw [SemidirectProduct.Map.raw_tmul, map_one]
  rfl

private lemma comparison_comp (x : J) :
    (comparison r s c v g n).coefficientMap x true ∘ₗ generator r s v n x true =
      homogeneousInclusion g B x n ∘ₗ c.leadingMap x n :=
  LinearMap.ext (comparison_generator r s c v g n x)

include center in
private lemma onScalars (x : J) (φ) :
    ((comparison r s c v g n).coefficientMap x false ∘ₗ generator r s v n x false) (s.coordinateMap x φ) =
      ev 1 φ • 1 := by
  rw [LinearMap.comp_apply, (comparison r s c v g n).null]
  erw [r.eval_gen (stage s v n)]
  change (g.gauge.forms B).tensorCoefficients.app x
    (chainMap (K.eval x) (v.comparisonMap x false (s.coordinateMap x φ))) = _
  rw [center, map_smul, map_one]

variable {x a b : J} {p : x ⟶ a} {q : x ⟶ b}

include center in
private lemma left (k : Cuts p q) (u) :
    (comparison r s c v g n).productMap k .left (generator r s v n x true u) =
      GradedTensor.left _ _ (homogeneousInclusion g B a n (pullIndices (L.sourceSlot k.fst)
            (c.leadingMap x n u))) := by
  rw [CoefficientComparison.productMap, LinearMap.comp_apply]
  erw [r.split_gen (stage s v n), TensorProduct.map_map]
  erw [comparison_comp r s c v g n]

  have e := congrArg (TensorProduct.map (homogeneousInclusion g B a n) LinearMap.id)
    (c.leadingMap_left n k _ _ (onScalars r s c v g center n b) u)
  rw [TensorProduct.map_map, TensorProduct.map_tmul] at e
  exact e

include center in
private lemma right (k : Cuts p q) (u) :
    (comparison r s c v g n).productMap k .right (generator r s v n x true u) =
      GradedTensor.right _ _ (homogeneousInclusion g B b n (pullIndices (L.sourceSlot k.snd)
            (c.leadingMap x n u))) := by
  rw [CoefficientComparison.productMap, LinearMap.comp_apply]
  erw [r.split_gen (stage s v n), TensorProduct.map_map]
  erw [comparison_comp r s c v g n]
  have e := congrArg (TensorProduct.map LinearMap.id (homogeneousInclusion g B b n))
    (c.leadingMap_right n k _ _ (onScalars r s c v g center n a) u)
  rw [TensorProduct.map_map, TensorProduct.map_tmul] at e
  exact e

private def comparisonOnSpan : CoefficientData g (filteredStage r s v n) :=
  (comparison r s c v g n).close (fun x t => ∃ u, generator r s v n x true u = t)
    (fun x p z plus l rr gen =>
      (tensorCalculation r s v n x).span p z plus l rr (fun u => gen _ ⟨u, rfl⟩))
    (by
      rintro x z f hf _ ⟨u, rfl⟩
      rw [comparison_generator]
      erw [r.map_gen (stage s v n) hf true u]
      refine (homogeneousInclusion_map g B hf n (c.leadingMap x n u)).trans ?_
      refine Eq.trans ?_ (comparison_generator r s c v g n z _).symm
      exact congrArg (homogeneousInclusion g B z n) (c.leadingMap_natural n hf u).symm)
    (by
      rintro x a b p q k _ ⟨u, rfl⟩
      rw [left r s c v g center, right r s c v g center, comparison_generator]
      exact homogeneousInclusion_split g B k n _)

/-- Associated graded cell at n, for the doubled coefficients. -/
abbrev segment (B : SemidirectProduct S R O) (s : UnmarkedCoordinates S X) (T : MatrixLabels L O)
    (n : ℕ) (x : J) (i j : T.Label x) :=
  ConeAcyclicity.cell (L.split2 B x) (T.matrixModule i).toCol (T.matrixModule j).toRow
    (cohomologyLayerCompatibleAction (s.boundedSystem.compatibleAction x true) n)

abbrev leadingEntry (x : J) (i j : T.Label x) :
    ((filteredStage r s v n).matrixSystem T).component true x i j ⟶ segment B s T n x i j :=
  ConeAcyclicity.headCell (L.split2 B x) (T.matrixModule i).toCol (T.matrixModule j).toRow
    (s.boundedSystem.compatibleAction x true) n

include center in

theorem axis :
    ∃ e : ((filteredStage r s v n).matrixSystem T).Hom (gradedExtension g B T n),
      ∀ x i j, ∃ q : segment B s T n x i j ⟶ (gradedExtension g B T n).component true x i j,
        q.QuasiIso ∧ e.app true x i j = leadingEntry r s v T n x i j ≫ q := by
  have h := fun x i j =>
    leadingMap_crossing g B T x i j n (cohomologyLayerCompatibleAction (s.boundedSystem.compatibleAction x true) n)
      (c.readLayer_inducedAction x n) (c.readLayer_chainCompatible x n)
  let q := fun x i j =>
    (show segment B s T n x i j ⟶ (orderOneWeight g B T x i j n).S from
      (h x i j).chainCompatible.map)

  obtain ⟨e, eq⟩ := comparisonAt g B T n (comparisonOnSpan r s c v g center n)
    (fun x i j => leadingEntry r s v T n x i j ≫ q x i j)
    (fun x i j t a b =>
      leadingMap_entry g B T x i j n (c.readLayer_inducedAction x n)
        (ChargeTruncation.topClass (X.obj x true).cx n) (leadingEntry r s v T n x i j t)
        a b ((filteredStage r s v n).val T t a b) rfl)
  exact ⟨e, fun x i j => ⟨q x i j, (h x i j).quasi, eq x i j⟩⟩

end LeadingTerms
end Jet.TransverseComparison

end

end OAI.Geometry.ExoticSphere
