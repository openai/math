import OAI.CategoryTheory.GroupoidCoefficients.GroupoidSystems
import OAI.CategoryTheory.GroupoidCoefficients.WeightFiltration
import OAI.CategoryTheory.GroupoidCoefficients.WeightedDiagrams

/-!
Tensor products of graded scaling actions and the induced maps between filtered eigenspace diagrams.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  _root_.CategoryTheory DG FilteredDG

variable {G H : Type} [Group G] [Group H]
  {O : CoordinateRing G} {P : CoordinateRing H}
  {A B V W : Type}
  [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false

section Entries

variable {ρ : RationalRep O V} {d : V →ₗ[ℂ] V} (p : ρ.Intertwines ρ d)
  (x y : MatrixModule O)

lemma mem_eigenspace_coeff (u : x.hom y ρ) (w : Weight) :
    u ∈ GroupoidCoefficients.eigenspace (x.coeff y p) w ↔ ∀ i j, u.val i j ∈
      GroupoidCoefficients.eigenspace d w := by
  simp only [GroupoidCoefficients.mem_eigenspace]
  exact ⟨fun e i j => congrArg (fun v : x.hom y ρ => v.val i j) e,
    fun h => Subtype.ext (Matrix.ext h)⟩

lemma Diagonalizable.entries (k : Diagonalizable d) {I J : Type} [Finite I] [Finite J] :
    Diagonalizable (Entry.map (I := I) (J := J) d) := by
  refine .of_span fun M => ?_
  induction M using Matrix.induction_on' with
  | h_zero => exact zero_mem _
  | h_add => exact add_mem ‹_› ‹_›
  | h_std_basis i j u =>
    induction u using k.induction with
    | zero => simp
    | add => rw [Matrix.single_add]; exact add_mem ‹_› ‹_›
    | weight w u h =>
      refine span_eigenspace (b := w) (GroupoidCoefficients.mem_eigenspace.mpr ?_)
      ext
      simp only [Entry.map_apply, Matrix.smul_apply, Matrix.single_apply]
      split
      · exact GroupoidCoefficients.mem_eigenspace.mp h
      · simp

lemma Diagonalizable.coeff (k : Diagonalizable d) :
    Diagonalizable (x.coeff y p) :=
  k.entries.reflect (x.hom y ρ).subtype (fun _ => rfl) Subtype.val_injective

lemma IdentifiesEigenspace.coeff {σ : RationalRep O W} {f : W →ₗ[ℂ] V} (q : σ.Intertwines ρ f)
    {w} (h : IdentifiesEigenspace d w f) :
    IdentifiesEigenspace (x.coeff y p) w (x.coeff y q) := by
  have inj : Injective (Entry.map (I := y.indices) (J := x.indices) f) :=
    fun _ _ e => Matrix.ext fun _ _ =>
      h.inj (Matrix.ext_iff.mpr e _ _)
  refine ⟨fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e)),
    le_antisymm ?_ ?_⟩
  · rintro _ ⟨u, rfl⟩
    exact (mem_eigenspace_coeff ..).mpr fun _ _ => h.mem _
  intro u hu
  choose v hv using fun i j => h.lift ((mem_eigenspace_coeff ..).mp hu i j)
  have e : Entry.map f (Matrix.of v) = u.val := Matrix.ext hv
  refine ⟨⟨Matrix.of v, fun g => inj ?_⟩, Subtype.ext e⟩
  rw [← x.conjugateAction_map y q, e]
  exact u.property g

end Entries

structure WeightEndomorphism (D : DGAlgebra ℂ A) (ρ : RationalRep O A) where
  operator : A →ₐ[ℂ] A
  dmap : IsDGMap D D operator
  equiv : ρ.Intertwines ρ operator.toLinearMap
  diagonalizable : Diagonalizable operator.toLinearMap

namespace WeightEndomorphism

variable {I J : Type} {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B} {ρ : RationalRep O A}
  (r : OAI.RepresentationTheory.Graded.EquivariantDGA D ρ) (S : I → MatrixModule O)
  (p : WeightEndomorphism D ρ)

abbrev weightOperator : (r.homCategory S).toCategory ⟶ (r.homCategory S).toCategory :=
  r.coeff r S p.dmap p.equiv

lemma weightedEndomorphism : WeightedEndomorphism (p.weightOperator r S) :=
  ⟨fun _ => rfl, fun i j => p.diagonalizable.coeff p.equiv (S i) (S j)⟩

def filteredCategory : FilteredCat GradingBounds.bigraded :=
  (p.weightedEndomorphism r S).filteredCategory

lemma mem (i j : I) (u : (S i).hom (S j) ρ) (w) :
    u ∈ ((p.filteredCategory r S).filtration i j).weightSpace w ↔
    ∀ a b, u.val a b ∈ GroupoidCoefficients.eigenspace p.operator.toLinearMap w :=
  mem_eigenspace_coeff p.equiv _ _ u w

lemma capturesBase {σ : RationalRep O B} (s : OAI.RepresentationTheory.Graded.EquivariantDGA E σ)
    {f : B →ₐ[ℂ] A} (hf : IsDGMap E D f) (hf' : σ.Intertwines ρ f.toLinearMap)
    (k : IdentifiesEigenspace p.operator.toLinearMap 0 f.toLinearMap) :
    (p.weightedEndomorphism r S).CapturesBase (s.coeff r S hf hf') :=
  ⟨bijective_id, fun i j => k.coeff p.equiv (S i) (S j) hf'⟩

end WeightEndomorphism

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
  {L M : SlotSystem J} {D E : TensorCoefficients J} {O' : CoordinateRing G}

structure GradedWeightAction (α : D.Action L O) where
  operator : D.Hom D
  app_diagonalizable : operator.Equivariant L.id α α
  diagonalizable : ∀ x, Diagonalizable (operator.app x).toLinearMap

namespace GradedWeightAction

variable {α : D.Action L O} (m : GradedWeightAction α) (R : MatrixLabels L O)

def weightEndomorphism (x : J) : WeightEndomorphism (D.dg x) (α.act x) where
  operator := m.operator.app x
  dmap := m.operator.dmap x
  equiv := m.operator.intertwinesAlong m.app_diagonalizable x
  diagonalizable := m.diagonalizable x

def weightOperator : α.matrixDiagram R ⟶ α.matrixDiagram R :=
  m.operator.matrixDiagram R.id m.app_diagonalizable

lemma weightedDiagram : WeightedDiagram (m.weightOperator R) :=
  fun x => (m.weightEndomorphism x).weightedEndomorphism (α.equivariantDGA x) (R.matrixModules x)

def filteredDiagram : SplitDiagram J (FilteredCat GradingBounds.bigraded) :=
  (m.weightedDiagram R).filteredDiagram

lemma mem (x) (i j : R.Label x) (u : α.hom R i j) (w) :
    u ∈ (((m.filteredDiagram R).obj x).filtration i j).weightSpace w ↔
    ∀ a b, u.val a b ∈ GroupoidCoefficients.eigenspace (m.operator.app x).toLinearMap w :=
  (m.weightEndomorphism x).mem (α.equivariantDGA x) (R.matrixModules x) i j u w

lemma identifiesBase {β : E.Action L O} (f : E.Hom D) (hf : f.Equivariant L.id β α)
    (k : ∀ x, IdentifiesEigenspace (m.operator.app x).toLinearMap 0 (f.app x).toLinearMap) :
    (m.weightedDiagram R).IdentifiesBase (f.matrixDiagram R.id hf) :=
  fun x => (m.weightEndomorphism x).capturesBase (α.equivariantDGA x) (R.matrixModules x)
    (β.equivariantDGA x)
    (f.dmap x) (f.intertwinesAlong hf x) (k x)

end GradedWeightAction

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  _root_.CategoryTheory DG FilteredDG
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

section Tensor

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

private lemma eq_tensor {f : W →ₗ[ℂ] V}
    {F : U ⊗[ℂ] W →ₗ[ℂ] U ⊗[ℂ] V}
    (hf : ∀ u w, F (u ⊗ₜ[ℂ] w) = u ⊗ₜ[ℂ] f w) :
    F = TensorProduct.map LinearMap.id f :=
  LinearMap.ext fun t => by
    induction t with
    | add => simp [*]
    | tmul => exact hf _ _

variable {d : V →ₗ[ℂ] V}

lemma Diagonalizable.tensor_of (k : Diagonalizable d) {D : U ⊗[ℂ] V →ₗ[ℂ] U ⊗[ℂ] V}
    (h : ∀ u v, D (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] d v) : Diagonalizable D :=
  eq_tensor h ▸ Diagonalizable.tensor .id k

lemma IdentifiesEigenspace.tensor_of {b} {f : W →ₗ[ℂ] V}
    (m : IdentifiesEigenspace d b f) (k : Diagonalizable d)
    {D : U ⊗[ℂ] V →ₗ[ℂ] U ⊗[ℂ] V}
    {F : U ⊗[ℂ] W →ₗ[ℂ] U ⊗[ℂ] V}
    (h : ∀ u v, D (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] d v)
    (hf : ∀ u w, F (u ⊗ₜ[ℂ] w) = u ⊗ₜ[ℂ] f w) :
    IdentifiesEigenspace D b F := by
  rw [eq_tensor h, eq_tensor hf]
  exact m.tensor k

end Tensor

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {N N' G P P' : Type} [Group N] [Group N'] [Group G]
    [Group P] [Group P']
    {R : DilationGroup N} {R' : DilationGroup N'} {O O' : CoordinateRing G}
    {S : DilationGroup P} {S' : DilationGroup P'}
variable {L M : SlotSystem J} {T T' : DilationCharacter J} {D E : CommutativeCoefficients J}

structure WeightAction (α : D.SplitAction L T S) where
  operator : D.Hom D
  gauged : operator.SplitEquivariant (fun _ v => v) α α
  diagonalizable : ∀ x, Diagonalizable (operator.app x).toLinearMap

namespace WeightAction

variable {α : D.SplitAction L T S} (b : WeightAction α) (s : SemidirectProduct S R O)

def weightAction := b.operator.coefficientFormsCoeff s b.gauged

lemma graded : (b.weightAction s).Equivariant L.id (α.reductiveAction s) (α.reductiveAction s) :=
  b.operator.equivariant_coefficientFormsCoeff s b.gauged

lemma weightAction_formTensor (x u v) :
    (b.weightAction s).app x (α.pureTensor s x u v) =
      α.pureTensor s x u (b.operator.app x v) :=
  b.operator.coefficientFormsCoeff_pureTensor s b.gauged _ _

def gradedWeightAction : GradedWeightAction (α.reductiveAction s).tensorCoefficients where
  operator := (b.weightAction s).tensorCoefficients
  app_diagonalizable := b.graded s
  diagonalizable x :=
    (b.diagonalizable x).tensor_of (U := (L.dilationGroup R x).Form True) (b.weightAction_formTensor s x)

end WeightAction

end

end OAI.CategoryTheory.GroupoidCoefficients

namespace OAI.CategoryTheory.GroupoidCoefficients

noncomputable section

set_option genInjectivity false

open scoped Classical
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
  _root_.CategoryTheory DG FilteredDG OAI.Geometry.Skein.EnhancedSewing
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

section Tensor

variable {U V W : Type} [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma IdentifiesEigenspace.pre {d : V →ₗ[ℂ] V} {b} {f : W →ₗ[ℂ] V}
    (m : IdentifiesEigenspace d b f) (e : U →ₗ[ℂ] W) (he : Bijective e)
    {g : U →ₗ[ℂ] V} (p : ∀ u, g u = f (e u)) :
    IdentifiesEigenspace d b g where
  inj _ _ h := he.1 (m.inj ((p _).symm.trans (h.trans (p _))))
  range := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩; rw [p]; exact m.mem _
    · intro v hv
      obtain ⟨w, rfl⟩ := m.lift hv
      obtain ⟨u, rfl⟩ := he.2 w
      exact ⟨u, p u⟩

lemma Diagonalizable.tensor_eigenspace_eq_bot {d : V →ₗ[ℂ] V} (k : Diagonalizable d)
    {D : U ⊗[ℂ] V →ₗ[ℂ] U ⊗[ℂ] V}
    (h : ∀ u v, D (u ⊗ₜ[ℂ] v) = u ⊗ₜ[ℂ] d v)
    {b} (l : GroupoidCoefficients.eigenspace d b = ⊥) : GroupoidCoefficients.eigenspace D b =
      ⊥ := by
  have a : IdentifiesEigenspace d b (GroupoidCoefficients.eigenspace d b).subtype := .subtype
  rw [← (a.tensor_of k h (F := TensorProduct.map LinearMap.id _) (fun _ _ => rfl)).range, l]

  apply bot_unique
  rintro _ ⟨x, rfl⟩
  rw [show x = 0 from Subsingleton.elim .., map_zero]
  exact zero_mem _

end Tensor

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {P N G : Type} [Group P] [Group N] [Group G]
variable {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
variable {h : PhaseMode} {L : SlotSystem J} {T : DilationCharacter J}

namespace WeightAction
variable {D : CommutativeCoefficients J} {α : D.SplitAction L T S}
  (b : WeightAction α) (s : SemidirectProduct S R O)

lemma initialEigenspace_zero {x w} (l : GroupoidCoefficients.eigenspace
      (b.operator.app x).toLinearMap w = ⊥) :
    GroupoidCoefficients.eigenspace ((b.weightAction s).app x).toLinearMap w = ⊥ :=
  (b.diagonalizable x).tensor_eigenspace_eq_bot (U := (L.dilationGroup R x).Form True)
    (b.weightAction_formTensor s x) l

lemma initialLayer_zero (p : MatrixLabels L O) {x w} (l : GroupoidCoefficients.eigenspace
      (b.operator.app x).toLinearMap w = ⊥)
    (i j : p.Label x) :
    ((((b.gradedWeightAction s).filteredDiagram p).obj x).filtration i j).weightSpace w = ⊥ := by
  refine bot_unique fun u hu => ?_
  change u = 0
  apply Subtype.ext
  refine Matrix.ext fun a c => ?_
  have m := ((b.gradedWeightAction s).mem p x i j u w).mp hu a c
  exact (b.initialEigenspace_zero s l).le m

lemma identifiesEigenspace_base (x)
    (m : IdentifiesEigenspace (b.operator.app x).toLinearMap 0 (Algebra.linearMap ℂ (D.A x))) :
    IdentifiesEigenspace ((b.weightAction s).app x).toLinearMap 0
      ((α.forms s).app x).toLinearMap := by
  let F := (L.dilationGroup R x).Form True
  let e := (TensorProduct.rid ℂ F).symm
  have c := m.tensor_of (b.diagonalizable x) (U := F) (D := ((b.weightAction s).app x).toLinearMap)
    (b.weightAction_formTensor s x) (F := TensorProduct.map LinearMap.id _) (fun _ _ => rfl)
  refine c.pre e.toLinearMap e.bijective ?_
  intro u
  change α.pureTensor s x u 1 = α.pureTensor s x u (algebraMap ℂ (D.A x) 1)
  rw [map_one (algebraMap ℂ (D.A x))]

lemma identifiesBase_base (p : MatrixLabels L O)
    (m : ∀ x, IdentifiesEigenspace (b.operator.app x).toLinearMap 0 (Algebra.linearMap ℂ (D.A x))) :
    ((b.gradedWeightAction s).weightedDiagram p).IdentifiesBase
      ((α.forms s).matrixDiagram p.id (α.equivariant_forms s)) :=
  (b.gradedWeightAction s).identifiesBase p _ _ (fun x => b.identifiesEigenspace_base s x (m x))

end WeightAction

variable {D : CoefficientModule S}

namespace WeightedDiagramData

variable (g : WeightedDiagramData D L) (s : SemidirectProduct S R O) (p : MatrixLabels L O)

def weightAction : WeightAction g.gauge where
  operator := g.operator
  gauged := g.inclusion_generator
  diagonalizable x := (g.weightSplitting x).weighted.diagonalizable

def filteredBy : SplitDiagram J (FilteredCat GradingBounds.bigraded) :=
  (g.weightAction.gradedWeightAction s).filteredDiagram p

abbrev filterMap :
    (L.formsCommutativeCoefficientsAction s.reductiveAction (.none J)).matrixDiagram p ⟶
      (g.filteredBy s p).postObj (FilteredCat.weightZero _) :=
  (g.weightAction.identifiesBase_base s p (fun x => (g.weightSplitting x).weighted.ground)).toBase

lemma filterMap_iso : IsIso (g.filterMap s p) :=
  (g.weightAction.identifiesBase_base s p
      (fun x => (g.weightSplitting x).weighted.ground)).toBase_iso

lemma weight_tip (x) {n : ℕ} (hn : n ≠ 0) (i j : p.Label x) :
    (((g.filteredBy s p).obj x).filtration i j).weightSpace (0, n) = ⊥ :=
  g.weightAction.initialLayer_zero s p ((g.weightSplitting x).weighted.initialEigenspace_zero hn) i
    j

lemma weight_entries (x) (i j : p.Label x)
    (u : (g.gauge.reductiveAction s).tensorCoefficients.hom p i j) (w) :
    u ∈ (((g.filteredBy s p).obj x).filtration i j).weightSpace w ↔
    ∀ a b, u.val a b ∈ GroupoidCoefficients.eigenspace ((g.weightAction.weightAction s).app
        x).toLinearMap w :=
  (g.weightAction.gradedWeightAction s).mem p x i j u w

variable (B : GroupSplitting h S R)

abbrev filteredDiagram : SplitDiagram J (FilteredCat GradingBounds.bigraded) :=
  g.filteredBy B (LabelledWord.wordRepresentations h L)

def includeBase :
    coefficientDiagram B L (DilationCharacter.none J) ⟶ (g.filteredDiagram B).postObj
      (FilteredCat.weightZero _) :=
  g.filterMap B _

instance includeBase_iso : IsIso (g.includeBase B) :=
  g.filterMap_iso B _

end WeightedDiagramData

def downBase {c : GradingBounds} {X Y : SplitDiagram J (FilteredCat c)} (f : X ⟶ Y) :
    X.postObj (FilteredCat.weightZero c) ⟶ Y.postObj (FilteredCat.weightZero c) :=
  (SplitDiagram.post J (FilteredCat.weightZero c)).map f

namespace WeightedDiagram

variable {X Y A B : SplitDiagram J DG.DGCat} {d : X ⟶ X} {e : Y ⟶ Y}
    {h : WeightedDiagram d} {k : WeightedDiagram e} {f : A ⟶ X} {g : B ⟶ Y}

lemma toBase_square (r : h.IdentifiesBase f) (s : k.IdentifiesBase g)
    (i : A ⟶ B) (j : h.filteredDiagram ⟶ k.filteredDiagram)
    (hj : ∀ x, f.app x ≫ (j.app x).underlying = i.app x ≫ g.app x) :
    r.toBase ≫ downBase j = i ≫ s.toBase := by
  apply SplitDiagram.Hom.ext
  funext x
  have := HomRestriction.mono_incl (HomSubcategory.weightZero _) (k.filteredDiagram.obj x)
  exact (cancel_mono ((HomSubcategory.weightZero _).incl.app (k.filteredDiagram.obj x))).mp (hj x)

end WeightedDiagram

end

end OAI.CategoryTheory.GroupoidCoefficients
