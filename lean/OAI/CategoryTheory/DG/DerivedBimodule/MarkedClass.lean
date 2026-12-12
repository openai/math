import OAI.CategoryTheory.BigradedDG.EvenSource
import OAI.CategoryTheory.DG.DerivedBimodules

/-!
Derived algebra maps give quasi-functor classes. Pointed bimodules modulo marked equivalence admit
composition and tensor products.
-/

/-! A strict map gives a `Morita.AlgebraMorphism`. -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG
open BigradedDG.Morita.AlgebraMorphismClass

variable {A B C : Morita.DGAlgebra}

structure QuasiFunctorCat where
  of ::
  alg : Morita.DGAlgebra

instance : Category QuasiFunctorCat where
  Hom x y := Morita.AlgebraMorphismClass x.alg y.alg
  id x := id x.alg
  comp f g := comp f g
  id_comp f := id_comp f
  comp_id f := comp_id f
  assoc f g h := assoc f g h

lemma iso_iff_equiv (f : QuasiFunctorCat.of A ⟶ QuasiFunctorCat.of B) : _root_.CategoryTheory.IsIso f ↔ Morita.AlgebraMorphismClass.IsIso f :=
  ⟨fun h => (isIso_iff _).mpr h.out, fun h => ⟨(isIso_iff _).mp h⟩⟩

def strictToQuasiFunctor : Morita.DGAlgebra ⥤ QuasiFunctorCat where
  obj := QuasiFunctorCat.of
  map f := ofFunctor f
  map_id _ := ofFunctor_id
  map_comp f g := ofFunctor_comp f g

def derivedQuasiFunctor : Ho Morita.DGAlgebra ⥤ QuasiFunctorCat :=
  Ho.ext strictToQuasiFunctor (fun _ _ f w => (iso_iff_equiv _).mpr ((ofFunctor_isIso f).mpr w))

def quasiFunctorClass (f : DerivedHom A B) : Morita.AlgebraMorphismClass A B :=
  derivedQuasiFunctor.map f

lemma quasiFunctorClass_ho (f : A ⟶ B) : quasiFunctorClass (ho f) = ofFunctor f :=
  Ho.ext_map_ho _ _ _

lemma quasiFunctorClass_id : quasiFunctorClass (𝟙 (Ho.of A)) = Morita.AlgebraMorphismClass.id A :=
  derivedQuasiFunctor.map_id _

lemma quasiFunctorClass_comp (f : DerivedHom A B) (g : DerivedHom B C) :
    quasiFunctorClass (f ≫ g) = quasiFunctorClass f ≫ₜ quasiFunctorClass g :=
  derivedQuasiFunctor.map_comp _ _

lemma quasiFunctorClass_iso (f : DerivedHom A B) [IsIso f] : IsIso (quasiFunctorClass f) :=
  (iso_iff_equiv _).mp (inferInstanceAs (_root_.CategoryTheory.IsIso (derivedQuasiFunctor.map f)))

/-- d has representative F. -/
def Represents (d : DerivedHom A B) (F : Morita.AlgebraMorphism A B) : Prop :=
  F.algebraClass = quasiFunctorClass d

def representative (d : DerivedHom A B) : Morita.AlgebraMorphism A B :=
  (quasiFunctorClass d).representative

namespace Represents

variable {f : DerivedHom A B} {g : DerivedHom B C} {F : Morita.AlgebraMorphism A B}
  {G : Morita.AlgebraMorphism B C}

lemma representative (f : DerivedHom A B) : Represents f (DerivedBimodule.representative f) :=
  ofMorphism_representative _

lemma ho (s : A ⟶ B) : Represents (DG.ho s) (Morita.toQuasiFunctor s) :=
  (quasiFunctorClass_ho _).symm

lemma id (A : Morita.DGAlgebra) : Represents (𝟙 (Ho.of A)) A.identity := quasiFunctorClass_id.symm

lemma comp (h : Represents f F) (k : Represents g G) :
    Represents (f ≫ g) (F.compose G) := by
  rw [Represents, ofMorphism_comp, quasiFunctorClass_comp, h, k]

lemma qff [IsIso f] (h : Represents f F) : F.FullyFaithful := by
  rw [← ofMorphism_isIso, h]
  exact quasiFunctorClass_iso _

lemma iff_path (h : Represents f F) (K : Morita.AlgebraMorphism A B) :
    Represents f K ↔ Nonempty (K.MarkedIso F) := by rw [Represents, ← h, ofMorphism_eq]

lemma path {K : Morita.AlgebraMorphism A B} (h : Represents f F) (k : Represents f K) :
    Nonempty (F.MarkedIso K) :=
  (k.iff_path _).mp h

lemma hmap (h : Represents f F) : F.mapCohomology = (quasiFunctorClass f).onCohomology :=
  congrArg onCohomology h

lemma ring (h : Represents f F) : F.ring = (quasiFunctorClass f).algebraMap :=
  congrArg algebraMap h

end Represents

end

end OAI.CategoryTheory.DG.DerivedBimodule

/-! A bookkeeping simplification used in vertical module arguments. -/

namespace OAI.CategoryTheory

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function DG.DerivedBimodule

private def DG.DerivedBimodule.rel (A B : Morita.DGAlgebra) :
    Setoid (Morita.PointedBimodule A B () ()) where
  r P Q := Nonempty (Morita.PointedEquivalence P Q)
  iseqv := ⟨fun P => ⟨.refl P⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,
    fun ⟨e⟩ ⟨d⟩ => ⟨e.trans d⟩⟩

def DG.DerivedBimodule.MarkedClass (A B : Morita.DGAlgebra) := Quotient (rel A B)

variable {A B C D : Morita.DGAlgebra}

def BigradedDG.Morita.PointedBimodule.toPointedAlgebraHom (P : Morita.PointedBimodule A B () ()) :
    MarkedClass A B :=
  Quotient.mk _ P

def BigradedDG.Morita.Bimodule.zeroMark (M : Morita.Bimodule A B) : MarkedClass A B :=
  Morita.PointedBimodule.toPointedAlgebraHom ⟨M, 0, Morita.Homogeneous.zero⟩

namespace DG.DerivedBimodule.MarkedClass

def rep (x : MarkedClass A B) : Morita.PointedBimodule A B () () := Quotient.out x

lemma rep_eq (x : MarkedClass A B) : x.rep.toPointedAlgebraHom = x := Quotient.out_eq _

@[elab_as_elim] lemma ind {motive : MarkedClass A B → Prop}
    (mk : ∀ P, motive (Morita.PointedBimodule.toPointedAlgebraHom P))
    (x : MarkedClass A B) : motive x := by rw [← x.rep_eq]; exact mk _

lemma eq_iff {P Q : Morita.PointedBimodule A B () ()} :
    P.toPointedAlgebraHom = Q.toPointedAlgebraHom ↔ Nonempty (Morita.PointedEquivalence P Q) :=
  ⟨Quotient.exact, by intro h; apply Quotient.sound; exact h⟩

lemma eq_of {P Q : Morita.PointedBimodule A B () ()} (e : Morita.PointedEquivalence P Q) :
    P.toPointedAlgebraHom = Q.toPointedAlgebraHom :=
  eq_iff.mpr ⟨e⟩

lemma zero_iff {M N : Morita.Bimodule A B} :
    M.zeroMark = N.zeroMark ↔ Nonempty (Morita.DerivedEquivalence M N) := by
  rw [Morita.Bimodule.zeroMark, Morita.Bimodule.zeroMark, eq_iff]
  refine ⟨fun ⟨p⟩ => ⟨p.map⟩, fun ⟨z⟩ => ⟨z, ?_⟩⟩
  exact map_zero _

def unit (A : Morita.DGAlgebra) : MarkedClass A A := A.identity.pointedBimodule.toPointedAlgebraHom

def compose (x : MarkedClass A B) (y : MarkedClass B C) : MarkedClass A C :=
  Quotient.lift₂ (fun P Q => (P.comp Q).toPointedAlgebraHom)
    (by rintro _ _ _ _ ⟨e⟩ ⟨d⟩; exact eq_of ((e.append _).trans (d.prepend _))) x y

def tensor (x : MarkedClass A B) (y : MarkedClass C D) : MarkedClass (A ▪ C) (B ▪ D) :=
  (x.rep.tensor y.rep).toPointedAlgebraHom

end DG.DerivedBimodule.MarkedClass

scoped infixr:80 " ⋈ₘ " => DG.DerivedBimodule.MarkedClass.compose

namespace DG.DerivedBimodule.MarkedClass

lemma comp_eq (P : Morita.PointedBimodule A B () ()) (Q : Morita.PointedBimodule B C () ()) :
    (P.comp Q).toPointedAlgebraHom = P.toPointedAlgebraHom ⋈ₘ Q.toPointedAlgebraHom := rfl

lemma assoc (x : MarkedClass A B) (y : MarkedClass B C) (z : MarkedClass C D) :
    (x ⋈ₘ y) ⋈ₘ z = x ⋈ₘ y ⋈ₘ z := by
  rw [← x.rep_eq, ← y.rep_eq, ← z.rep_eq]
  exact eq_of ((Morita.PointedZigzag.associator ..).symm)

lemma unit_compose (x : MarkedClass A B) : unit A ⋈ₘ x = x := by
  induction x using ind with |mk P =>
  rw [unit, ← comp_eq]
  exact eq_of ⟨P.bimodule.leftUnit, (P.bimodule.leftUnit_barPairing ..).trans
      (Morita.one_leftAction _)⟩

lemma compose_unit (x : MarkedClass A B) : x ⋈ₘ unit B = x := by
  induction x using ind with |mk P =>
  rw [unit, ← comp_eq]
  exact eq_of ⟨P.bimodule.rightUnit, (P.bimodule.rightUnit_barPairing ..).trans
      (Morita.rightAction_one _)⟩

instance : Preorder (MarkedClass A B) where
  le x y := Nonempty (Morita.PointedMap x.rep y.rep)
  le_refl _ := ⟨.refl _⟩
  le_trans _ _ _ := fun ⟨p⟩ ⟨q⟩ => ⟨p.trans q⟩

lemma le_iff {P Q : Morita.PointedBimodule A B () ()} :
    P.toPointedAlgebraHom ≤ Q.toPointedAlgebraHom ↔ Nonempty (Morita.PointedMap P Q) := by
  obtain ⟨e⟩ := eq_iff.mp P.toPointedAlgebraHom.rep_eq
  obtain ⟨d⟩ := eq_iff.mp Q.toPointedAlgebraHom.rep_eq
  exact ⟨fun ⟨p⟩ => ⟨(e.symm.toPointedMap.trans p).trans d.toPointedMap⟩,
    fun ⟨p⟩ => ⟨(e.toPointedMap.trans p).trans d.symm.toPointedMap⟩⟩

lemma mono {x x' : MarkedClass A B} {y y' : MarkedClass B C} (hx : x ≤ x') (hy : y ≤ y') :
    x ⋈ₘ y ≤ x' ⋈ₘ y' := by
  rw [← x.rep_eq, ← y.rep_eq, ← x'.rep_eq, ← y'.rep_eq,
    ← comp_eq, ← comp_eq, le_iff]
  rcases hx with ⟨p⟩
  rcases hy with ⟨q⟩
  exact ⟨(p.append _).trans (q.prepend _)⟩

def Corepresentable (x : MarkedClass A B) : Prop :=
  ∃ P : Morita.PointedBimodule A B () (), P.toPointedAlgebraHom = x ∧
    Morita.Bimodule.RepresentsColumn P.point

lemma Corepresentable.unit (A : Morita.DGAlgebra) : Corepresentable (MarkedClass.unit A) := by
  refine ⟨_, rfl, A.identity.pointedBimodule.point_degree, ?_⟩
  rintro ⟨⟩
  change Bijective fun x : A.cohomHom () () => (show A.cohomHom () () from x ⋄ A.one ())
  rw [funext (Morita.cohomComp_id (A := A) (i := ()) (j := ()))]
  exact bijective_id

lemma Corepresentable.eq_of_le {x y : MarkedClass A B} (hx : Corepresentable x)
    (hy : Corepresentable y) (l : x ≤ y) :
    x = y := by
  obtain ⟨P, rfl, hx⟩ := hx
  obtain ⟨Q, rfl, hy⟩ := hy
  obtain ⟨p⟩ := le_iff.mp l
  have h (i j : Unit) : Bijective (p.map.cohomMap (i := i) (j := j)) := by
    cases i; cases j
    apply (Bijective.of_comp_iff _ (hx.bij ())).mp
    simp only [Function.comp_def, Morita.Zigzag.leftAction, p.map_point]
    exact hy.bij ()
  exact eq_of ⟨p.map.upgrade h, by rw [Morita.Zigzag.upgrade_cohomMap, p.map_point]⟩

lemma Corepresentable.compose {x : MarkedClass A B} {y : MarkedClass B C} (hx : Corepresentable x)
    (hy : Corepresentable y) :
    Corepresentable (x ⋈ₘ y) := by
  obtain ⟨P, rfl, hx⟩ := hx
  obtain ⟨Q, rfl, hy⟩ := hy
  refine ⟨P.comp Q, rfl, (P.comp Q).point_degree, fun i => ?_⟩
  dsimp only [Morita.PointedBimodule.comp]
  simp only [Morita.barPairing_leftAction]
  exact (hy.barPairing_bij P.bimodule i).comp (hx.bij i)

end DG.DerivedBimodule.MarkedClass

open _root_.CategoryTheory

def DG.DerivedBimodule.graphClass (f : DG.DerivedHom A B) : MarkedClass A B :=
  (representative f).pointedBimodule.toPointedAlgebraHom

def DG.DerivedBimodule.adjointClass (f : DG.DerivedHom A B) : MarkedClass B A :=
  (representative f).rightAdjointData.pointedBimodule.toPointedAlgebraHom

lemma DG.DerivedBimodule.Represents.graphClass {f : DG.DerivedHom A B}
    {F : Morita.AlgebraMorphism A B} (h : Represents f F) :
    DG.DerivedBimodule.graphClass f = F.pointedBimodule.toPointedAlgebraHom :=
  DG.DerivedBimodule.MarkedClass.eq_of (((DG.DerivedBimodule.Represents.representative f).path
        h).some.pointedBimodule ())

lemma DG.DerivedBimodule.represents_iff (f : DG.DerivedHom A B) (F : Morita.AlgebraMorphism A B) :
    Represents f F ↔ graphClass f = F.pointedBimodule.toPointedAlgebraHom := by
  refine ⟨DG.DerivedBimodule.Represents.graphClass, fun h => ?_⟩
  obtain ⟨p⟩ := DG.DerivedBimodule.MarkedClass.eq_iff.mp h.symm
  exact ((DG.DerivedBimodule.Represents.representative f).iff_path F).mpr ⟨p.map, fun | () => p.map_point⟩

lemma DG.DerivedBimodule.graphClass_ho (s : A ⟶ B) :
    graphClass (DG.ho s) = (Morita.toQuasiFunctor s).pointedBimodule.toPointedAlgebraHom :=
  (DG.DerivedBimodule.Represents.ho s).graphClass

lemma DG.DerivedBimodule.graphClass_id (A : Morita.DGAlgebra) :
    graphClass (𝟙 (DG.Ho.of A)) = DG.DerivedBimodule.MarkedClass.unit A :=
  (DG.DerivedBimodule.Represents.id A).graphClass

lemma DG.DerivedBimodule.graphClass_comp (f : DG.DerivedHom A B) (g : DG.DerivedHom B C) :
    graphClass (f ≫ g) = graphClass f ⋈ₘ graphClass g :=
  ((DG.DerivedBimodule.Represents.representative f).comp
      (DG.DerivedBimodule.Represents.representative g)).graphClass

lemma DG.DerivedBimodule.corepresentable_adjointClass (f : DG.DerivedHom A B) :
    (adjointClass f).Corepresentable :=
  ⟨_, rfl, (representative f).rightAdjointData.generator_corepresentable ()⟩

lemma DG.DerivedBimodule.adjunction_inequalities {F : Morita.AlgebraMorphism A B}
    (r : Morita.RightAdjoint F) :
    DG.DerivedBimodule.MarkedClass.unit A ≤ F.pointedBimodule.toPointedAlgebraHom ⋈ₘ
      r.pointedBimodule.toPointedAlgebraHom ∧
      r.pointedBimodule.toPointedAlgebraHom ⋈ₘ F.pointedBimodule.toPointedAlgebraHom ≤
        DG.DerivedBimodule.MarkedClass.unit B := by
  rw [DG.DerivedBimodule.MarkedClass.unit, DG.DerivedBimodule.MarkedClass.unit,
      ← DG.DerivedBimodule.MarkedClass.comp_eq, ← DG.DerivedBimodule.MarkedClass.comp_eq,
      DG.DerivedBimodule.MarkedClass.le_iff, DG.DerivedBimodule.MarkedClass.le_iff]
  exact ⟨⟨r.unit, r.unit_point ()⟩, ⟨r.counit, r.generator_contract ()⟩⟩

lemma DG.DerivedBimodule.eta (f : DG.DerivedHom A B) :
    DG.DerivedBimodule.MarkedClass.unit A ≤ graphClass f ⋈ₘ adjointClass f :=
  (adjunction_inequalities (representative f).rightAdjointData).1

lemma DG.DerivedBimodule.epsilon (f : DG.DerivedHom A B) :
    adjointClass f ⋈ₘ graphClass f ≤ DG.DerivedBimodule.MarkedClass.unit B :=
  (adjunction_inequalities (representative f).rightAdjointData).2

lemma DG.DerivedBimodule.adjointClass_eq (f : DG.DerivedHom A B) (x : MarkedClass B A)
    (h : x.Corepresentable)
    (u : x ⋈ₘ graphClass f ≤ DG.DerivedBimodule.MarkedClass.unit B) :
    adjointClass f = x := by
  symm
  apply h.eq_of_le (corepresentable_adjointClass _)
  calc
    x = x ⋈ₘ DG.DerivedBimodule.MarkedClass.unit _ := (DG.DerivedBimodule.MarkedClass.compose_unit _).symm
    _ ≤ x ⋈ₘ graphClass f ⋈ₘ adjointClass f := DG.DerivedBimodule.MarkedClass.mono le_rfl (eta f)
    _ ≤ DG.DerivedBimodule.MarkedClass.unit _ ⋈ₘ adjointClass f := by rw [← DG.DerivedBimodule.MarkedClass.assoc]; exact DG.DerivedBimodule.MarkedClass.mono u le_rfl
    _ = adjointClass f := DG.DerivedBimodule.MarkedClass.unit_compose _

lemma DG.DerivedBimodule.Represents.adjointClass {f : DG.DerivedHom A B}
    {F : Morita.AlgebraMorphism A B} (h : Represents f F) (r : Morita.RightAdjoint F) :
    DG.DerivedBimodule.adjointClass f = r.pointedBimodule.toPointedAlgebraHom := by
  refine adjointClass_eq f _ ⟨_, rfl, r.generator_corepresentable ()⟩ ?_
  rw [h.graphClass, ← DG.DerivedBimodule.MarkedClass.comp_eq, DG.DerivedBimodule.MarkedClass.unit,
      DG.DerivedBimodule.MarkedClass.le_iff]
  exact ⟨r.counit, r.generator_contract ()⟩

lemma DG.DerivedBimodule.adjointClass_id (A : Morita.DGAlgebra) :
    adjointClass (𝟙 (DG.Ho.of A)) = DG.DerivedBimodule.MarkedClass.unit A :=
  adjointClass_eq _ _ (.unit _) (by rw [graphClass_id, DG.DerivedBimodule.MarkedClass.unit_compose])

lemma DG.DerivedBimodule.adjointClass_comp (f : DG.DerivedHom A B) (g : DG.DerivedHom B C) :
    adjointClass (f ≫ g) = adjointClass g ⋈ₘ adjointClass f := by
  refine adjointClass_eq _ _ ((corepresentable_adjointClass _).compose
      (corepresentable_adjointClass _)) ?_
  rw [graphClass_comp, DG.DerivedBimodule.MarkedClass.assoc, ← DG.DerivedBimodule.MarkedClass.assoc
      (adjointClass f)]
  calc
    _ ≤ adjointClass g ⋈ₘ DG.DerivedBimodule.MarkedClass.unit B ⋈ₘ graphClass g := DG.DerivedBimodule.MarkedClass.mono le_rfl (DG.DerivedBimodule.MarkedClass.mono (epsilon f) le_rfl)
    _ ≤ DG.DerivedBimodule.MarkedClass.unit C := by rw [DG.DerivedBimodule.MarkedClass.unit_compose]; exact epsilon g

lemma DG.DerivedBimodule.iso_adjointClass (f : DG.DerivedHom A B) [IsIso f] :
    adjointClass f = graphClass (inv f) := by
  refine adjointClass_eq _ _ ⟨_, rfl, (DG.DerivedBimodule.Represents.representative
        (inv f)).qff.corep ()⟩ ?_
  rw [← graphClass_comp, IsIso.inv_hom_id, graphClass_id]

lemma DG.DerivedBimodule.graph_adjoint_of_iso (f : DG.DerivedHom A B) [IsIso f] :
    graphClass f ⋈ₘ adjointClass f = DG.DerivedBimodule.MarkedClass.unit A := by
  rw [iso_adjointClass, ← graphClass_comp, IsIso.hom_inv_id, graphClass_id]

lemma DG.DerivedBimodule.adjoint_graph_of_iso (f : DG.DerivedHom A B) [IsIso f] :
    adjointClass f ⋈ₘ graphClass f = DG.DerivedBimodule.MarkedClass.unit B := by
  rw [iso_adjointClass, ← graphClass_comp, IsIso.inv_hom_id, graphClass_id]

end

end OAI.CategoryTheory

/-! The derived discrete-reduction lemma. -/

namespace OAI.CategoryTheory

noncomputable section

set_option genInjectivity false

open _root_.CategoryTheory Category OAI.Algebra.BigradedComplex DG BigradedDG
open Function (Injective Bijective)

namespace DG.DerivedBimodule

/-- Underlying class map. -/
abbrev mapAlgebraH {A B : Morita.DGAlgebra} (f : DerivedHom A B) :
    Morita.CohomologyMap A.complex B.complex :=
  (quasiFunctorClass f).onCohomology

variable {A B C : Morita.DGAlgebra}

lemma mapAlgebraH_ho (f : A ⟶ B) :
    mapAlgebraH (ho f) = Morita.CohomologyMap.ofMap (Morita.DGAlgebra.chainMap f) := by
  rw [mapAlgebraH, quasiFunctorClass_ho, Morita.AlgebraMorphismClass.ofFunctor_onCohomology]

lemma mapAlgebraH_id : mapAlgebraH (𝟙 (Ho.of A)) = Morita.CohomologyMap.id _ := by
  rw [mapAlgebraH, quasiFunctorClass_id]
  exact DFunLike.ext _ _ fun x => Morita.AlgebraMorphismClass.id_onCohomology _

lemma mapAlgebraH_comp (f : DerivedHom A B) (g : DerivedHom B C) (x) :
    mapAlgebraH (f ≫ g) x = mapAlgebraH g (mapAlgebraH f x) := by
  rw [mapAlgebraH, quasiFunctorClass_comp, Morita.AlgebraMorphismClass.comp_onCohomology]

lemma mapAlgebraH_bij (f : DerivedHom A B) [IsIso f] : Bijective (mapAlgebraH f) :=
  (quasiFunctorClass_iso f).bijective

end DG.DerivedBimodule

namespace DG.Height

open DerivedBimodule

variable (h : Height) {X Y : Cochain}

lemma cut_onto {k : ℤ} (f : Hom X Y) {x} (hx : x ∈ (h.cut k X).sub) :
    f x ∈ (h.cut k Y).sub := by
  have l : ∀ z ∈ h.low k X, f z ∈ h.low k Y := by
    apply h.low_ind
    · rw [CochainMap.map_zero]; exact Submodule.zero_mem _
    · intro a b u v; rw [CochainMap.map_add]; exact Submodule.add_mem _ u v
    · intro d hd x g; exact h.low_mem (f.preservesDegree g) hd
  exact ⟨l x hx.1, show Y.d (f x) ∈ h.low k Y by rw [←show f (X.d x) = Y.d (f x) from f.comm x]; exact l _ hx.2⟩

variable {A B : Morita.DGAlgebra}

abbrev reduced (A : Morita.DGAlgebra) : Morita.DGAlgebra := h.truncateCategory A

abbrev truncationFunctor : Morita.DGAlgebra ⥤ Morita.DGAlgebra where
  obj := h.reduced
  map {A B} f := {
    obj := id
    map := fun _ _ => (h.cut 0 B.complex).lift
      ((Morita.DGAlgebra.chainMap f).comp (h.cut 0 A.complex).inc)
      (fun x => h.cut_onto (Morita.DGAlgebra.chainMap f) (Subtype.property x))
    map_comp := fun _ _ => Subtype.ext (f.map_comp ..)
    map_unit := fun _ => Subtype.ext (f.map_unit _) }
  map_id _ := Morita.DGAlgebra.hom_ext fun _ => rfl
  map_comp _ _ := Morita.DGAlgebra.hom_ext fun _ => rfl

abbrev truncationIncl (A : Morita.DGAlgebra) : h.reduced A ⟶ A := h.incl A

lemma truncationIncl_natural (f : A ⟶ B) :
    h.truncationFunctor.map f ≫ h.truncationIncl B = h.truncationIncl A ≫ f :=
  Morita.DGAlgebra.hom_ext fun _ => rfl

lemma truncationFunctor_derives : Homotopical h.truncationFunctor := by
  intro A B f w
  rw [weakEq_alg, quasi_iff_total] at w ⊢
  exact EvenSource.reflect_bij h (Morita.CohomologyMap.ofMap (Morita.DGAlgebra.chainMap f))
    (Morita.CohomologyMap.ofMap (Morita.DGAlgebra.chainMap (h.truncationFunctor.map f)))
    (by
      intro x
      obtain ⟨x, c, rfl⟩ := (h.cut 0 A.complex).c.surj x; rfl) w

abbrev truncateLocalizedMap (f : DerivedHom A B) : DerivedHom (h.reduced A) (h.reduced B) :=
  h.truncationFunctor_derives.map f

lemma truncationIncl_naturalLocalizedMap (f : DerivedHom A B) :
    h.truncateLocalizedMap f ≫ ho (h.truncationIncl B) = ho (h.truncationIncl A) ≫ f := by
  refine Ho.naturality h.truncationFunctor_derives.lift (𝟭 _) (fun X => ho (h.truncationIncl X)) ?_
    f
  intro A B g
  change h.truncationFunctor_derives.map (ho g) ≫ ho (h.truncationIncl B) = _ ≫ ho g
  rw [Homotopical.map_ho, ←ho_comp, truncationIncl_natural, ho_comp]

lemma truncationIncl_inj :
    Injective (mapAlgebraH (ho (h.truncationIncl A))) := by
  rw [mapAlgebraH_ho]
  exact h.class_injective

lemma reduced_small : h.NonpositiveSupport (h.reduced A).complex := h.nonpositiveSupport_cut _

lemma BoundedCohomologyAbove.truncationIncl_we {h : Height}
    (s : h.BoundedCohomologyAbove A.complex) :
    WeakEq (h.truncationIncl A) :=
  (quasi_iff_total _).mpr (h.class_bij s)

variable {h}

abbrev liftCohomologyMap (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (f : Morita.GradedAlgebraMap A B) :
    A ⟶ B.cohomologyCategory :=
  toCohomology s t f

lemma liftCohomologyMap_h (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (f : Morita.GradedAlgebraMap A B) (x) :
    mapAlgebraH (ho (liftCohomologyMap s t f)) x = Morita.CohomologyMap.iteratedCohomology _
      (f.toCohomologyMap x) := by
  rw [mapAlgebraH_ho]
  exact toCohomology_h s t f x

abbrev cohomologyProjection (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow A.complex) :
    A ⟶ A.cohomologyCategory :=
  project s t

lemma cohomologyProjection_we (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow A.complex) :
    WeakEq (cohomologyProjection s t) := project_quasi s t

lemma cohomologyProjection_h (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow A.complex) :
    mapAlgebraH (ho (cohomologyProjection s t)) = Morita.CohomologyMap.iteratedCohomology
      A.complex := by
  rw [mapAlgebraH_ho]
  exact project_h s t

lemma liftCohomologyMap_eq (s : h.NonpositiveSupport A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (f : Morita.GradedAlgebraMap A B)
    (k : A ⟶ B.cohomologyCategory) (hk : ∀ x, mapAlgebraH (ho k) x =
        Morita.CohomologyMap.iteratedCohomology _ (f.toCohomologyMap x)) :
    k = liftCohomologyMap s t f := by
  rw [mapAlgebraH_ho] at hk
  exact Morita.DGAlgebra.hom_ext (liftToCohomology_eq s t (Morita.DGAlgebra.chainMap k)
      f.toCohomologyMap hk)

section
variable {T : Morita.DGAlgebra} (u : h.NonpositiveSupport T.complex)
  (t : h.BoundedCohomologyBelow T.complex)

/-- Projection is strictly representable. -/
private def HasRepresentative (g : DerivedHom A T) : Prop :=
  ∃ k : A ⟶ T.cohomologyCategory, ho k = g ≫ ho (cohomologyProjection u t)

private lemma push_hasRepresentative (g : DerivedHom B T) (p : A ⟶ B) :
    HasRepresentative u t g → HasRepresentative u t (ho p ≫ g) := by
  rintro ⟨k, e⟩
  exact ⟨p ≫ k, by rw [ho_comp, e, assoc]⟩

private lemma pull_hasRepresentative (a : h.NonpositiveSupport A.complex)
    (b : h.NonpositiveSupport B.complex)
    (g : DerivedHom B T) (p : A ⟶ B) (w : WeakEq p) :
    HasRepresentative u t (ho p ≫ g) → HasRepresentative u t g := by
  rintro ⟨k, e⟩
  let l := liftCohomologyMap b t (EvenSource.cohomologyHom (quasiFunctorClass g))
  let i := EvenSource.cohomologyHom (quasiFunctorClass (ho p ≫ g))
  have ep : p ≫ l = liftCohomologyMap a t i := by
    refine liftCohomologyMap_eq a t i _ (fun x => ?_)
    change _ = Morita.CohomologyMap.iteratedCohomology _ (mapAlgebraH (ho p ≫ g) x)
    rw [ho_comp, mapAlgebraH_comp, mapAlgebraH_comp]
    exact liftCohomologyMap_h ..
  have ek : k = liftCohomologyMap a t i := by
    refine liftCohomologyMap_eq a t i _ (fun x => ?_)
    rw [e, mapAlgebraH_comp, cohomologyProjection_h]; rfl
  have := w.isIso
  exact ⟨l, (cancel_epi (ho p)).mp (by rw [←ho_comp, ep, ←ek, e, assoc])⟩

private lemma carry_hasRepresentative (p : DerivedHom A B) (g : DerivedHom (h.reduced B) T) :
    HasRepresentative u t g → HasRepresentative u t (h.truncateLocalizedMap p ≫ g) := by
  induction p using DerivedHom.induct with
  | arr f =>
    rw [truncateLocalizedMap, Homotopical.map_ho]
    exact push_hasRepresentative u t g _
  | @rev A B f w =>
    intro hg
    refine pull_hasRepresentative u t h.reduced_small h.reduced_small _
      (h.truncationFunctor.map f) (h.truncationFunctor_derives w) ?_
    rw [←assoc, truncateLocalizedMap, ←h.truncationFunctor_derives.map_ho,
      ←Homotopical.map_comp, ←w.isoHo_hom, Iso.hom_inv_id,
      Homotopical.map_id, id_comp]
    exact hg
  | comp p q hp hq =>
    rw [truncateLocalizedMap, Homotopical.map_comp, assoc]
    exact fun a => hp _ (hq _ a)

private lemma hasRepresentative_h (s : h.NonpositiveSupport A.complex) (g : DerivedHom A T)
    (q : Morita.GradedAlgebraMap A T)
    (b : HasRepresentative u t g) (e : ∀ x, mapAlgebraH g x = q.toCohomologyMap x) :
    g ≫ ho (cohomologyProjection u t) = ho (liftCohomologyMap s t q) := by
  obtain ⟨k, hk⟩ := b
  rw [←hk, liftCohomologyMap_eq s t q k (fun x => by rw [hk, mapAlgebraH_comp, cohomologyProjection_h, e];rfl)]

private lemma hasRepresentative_unique (s : h.NonpositiveSupport A.complex) (f g : DerivedHom A T)
    (bf : HasRepresentative u t f) (bg : HasRepresentative u t g) (e : ∀ x, mapAlgebraH f x =
        mapAlgebraH g x) :
    f = g := by
  have := (cohomologyProjection_we u t).isIso
  apply (cancel_mono (ho (cohomologyProjection u t))).mp
  rw [hasRepresentative_h u t s _ (EvenSource.cohomologyHom (quasiFunctorClass g)) bf e]
  exact (hasRepresentative_h u t s _ _ bg (fun _ => rfl)).symm

include u t in
lemma exists_localizedMap_of_nonpositive (s : h.NonpositiveSupport A.complex)
    (q : Morita.GradedAlgebraMap A T) :
    ∃ g : DerivedHom A T, mapAlgebraH g = q.toCohomologyMap := by
  have := (cohomologyProjection_we u t).isIso
  refine ⟨ho (liftCohomologyMap s t q) ≫ inv (ho (cohomologyProjection u t)),
    DFunLike.ext _ _ fun x => (mapAlgebraH_bij (ho (cohomologyProjection u t))).injective ?_⟩
  rw [←mapAlgebraH_comp, assoc, IsIso.inv_hom_id, comp_id, liftCohomologyMap_h,
      cohomologyProjection_h]
  rfl

end

private lemma reduced_hasRepresentative (t : h.BoundedCohomologyBelow B.complex)
    (p : DerivedHom A B) :
    HasRepresentative h.reduced_small t.cut (h.truncateLocalizedMap p) := by
  rw [←comp_id (h.truncateLocalizedMap p)]
  apply carry_hasRepresentative
  exact ⟨_, (id_comp _).symm⟩

/-- Across the discrete diagonal, detected by classes. -/
lemma localizedMap_ext (s : h.BoundedCohomologyAbove A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (f g : DerivedHom A B)
    (e : ∀ x, mapAlgebraH f x = mapAlgebraH g x) : f = g := by
  have := s.truncationIncl_we.isIso
  have eq : h.truncateLocalizedMap f = h.truncateLocalizedMap g := by
    apply hasRepresentative_unique h.reduced_small t.cut h.reduced_small _ _
      (reduced_hasRepresentative t f) (reduced_hasRepresentative t g)
    intro x
    apply h.truncationIncl_inj
    rw [←mapAlgebraH_comp, ←mapAlgebraH_comp, h.truncationIncl_naturalLocalizedMap,
        h.truncationIncl_naturalLocalizedMap, mapAlgebraH_comp, mapAlgebraH_comp, e]
  rw [←cancel_epi (ho (h.truncationIncl A)), ←truncationIncl_naturalLocalizedMap,
      ←truncationIncl_naturalLocalizedMap, eq]

open BigradedDG.EvenSource (compCohomologyHom cohomologyHom)

lemma exists_localizedMap (s : h.BoundedCohomologyAbove A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (q : Morita.GradedAlgebraMap A B) :
    ∃ g : DerivedHom A B, mapAlgebraH g = q.toCohomologyMap := by
  obtain ⟨q', e⟩ := BigradedDG.EvenSource.lift_through_truncation h s q
  have r :
      ∀ x, mapAlgebraH (ho (h.truncationIncl B)) (q'.toCohomologyMap x) = q.toCohomologyMap x := by
    intro x
    rw [mapAlgebraH, DerivedBimodule.quasiFunctorClass_ho]; exact e x
  obtain ⟨f, u⟩ := exists_localizedMap_of_nonpositive h.reduced_small (T := h.reduced B)
    t.cut h.reduced_small (compCohomologyHom (cohomologyHom (quasiFunctorClass (ho (h.truncationIncl A)))) q')
  have := s.truncationIncl_we.isIso
  refine ⟨inv (ho (h.truncationIncl A)) ≫ f ≫ ho (h.truncationIncl B),
    DFunLike.ext _ _ fun x => ?_⟩
  rw [mapAlgebraH_comp, mapAlgebraH_comp, u]
  change mapAlgebraH (ho (h.truncationIncl B)) (q'.toCohomologyMap
      (mapAlgebraH (ho (h.truncationIncl A)) _)) = _
  rw [r, ←mapAlgebraH_comp, IsIso.inv_hom_id, mapAlgebraH_id]; rfl

lemma cohomologyMap_bijective (s : h.BoundedCohomologyAbove A.complex)
    (t : h.BoundedCohomologyBelow B.complex) :
    Bijective (quasiFunctorClass : DerivedHom A B → _) := by
  constructor
  · intro f g e
    exact localizedMap_ext s t f g (fun x => by unfold mapAlgebraH; rw [e])
  · intro r
    obtain ⟨f, u⟩ := exists_localizedMap s t (cohomologyHom r)
    exact ⟨f, BigradedDG.EvenSource.path_of_eq_cohomology h s t (fun x => DFunLike.congr_fun u x)⟩

lemma denotes_exists (s : h.BoundedCohomologyAbove A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (F : Morita.AlgebraMorphism A B) :
    ∃ g : DerivedHom A B, DerivedBimodule.Represents g F := by
  obtain ⟨g, e⟩ := (cohomologyMap_bijective s t).2 F.algebraClass
  exact ⟨g, e.symm⟩

lemma BoundedCohomologyAbove.of_injective {f : Morita.CohomologyMap X Y}
    (s : h.BoundedCohomologyAbove Y) (w : Injective f) :
    h.BoundedCohomologyAbove X :=
  fun d hd _ g => w ((s d hd _ (f.map_degree g)).trans (map_zero f).symm)

lemma BoundedCohomologyBelow.of_injective {f : Morita.CohomologyMap X Y}
    (s : h.BoundedCohomologyBelow Y) (w : Injective f) :
    h.BoundedCohomologyBelow X :=
  fun d hd _ g => w ((s d hd _ (f.map_degree g)).trans (map_zero f).symm)

lemma isIso_localizedMap (s : h.BoundedCohomologyAbove A.complex)
    (t : h.BoundedCohomologyBelow B.complex) (f : DerivedHom A B)
    (w : Bijective (mapAlgebraH f)) : IsIso f := by
  have p : Morita.AlgebraMorphismClass.IsIso (quasiFunctorClass f) := w
  have s' : h.BoundedCohomologyAbove B.complex := s.of_injective p.inv_isIso.bijective.injective
  have t' : h.BoundedCohomologyBelow A.complex := t.of_injective w.injective
  obtain ⟨g, e⟩ := (cohomologyMap_bijective s' t').2 p.inv
  exact ⟨g,
    (cohomologyMap_bijective s t').1 (by rw [quasiFunctorClass_comp, e, p.left, quasiFunctorClass_id]),
    (cohomologyMap_bijective s' t).1 (by rw [quasiFunctorClass_comp,e,p.right,quasiFunctorClass_id])⟩

end DG.Height

lemma BigradedDG.Morita.CommutativeAntidiagonal.upper {A} (s : Morita.CommutativeAntidiagonal A) :
    EvenSource.deltaHeight.BoundedCohomologyAbove A.complex := by
  intro d b x g
  by_contra n
  obtain ⟨m, rfl⟩ := s.supported g n
  change 0 < -2*m+2*m at b
  omega

end

end OAI.CategoryTheory
