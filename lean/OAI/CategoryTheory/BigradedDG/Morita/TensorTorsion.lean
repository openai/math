import OAI.CategoryTheory.BigradedDG.Morita.CompositionEquivalence
import OAI.CategoryTheory.BigradedDG.Morita.EndAlgebraReduction

/-!
Tensoring two point maps combines their denominator sets. Products of denominators annihilate the
kernel in the lowest degree.
-/

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

namespace Morita.TensorTorsion

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
variable {i : I} {j : J} {k : K}

def EvenAntidiagonal {X : Cochain} (x : Cohomology X) : Prop := ∃ n : ℤ, Homogeneous (2*n, -(2*n)) x

lemma EvenAntidiagonal.one (A : IndexedCategory I) (i) : EvenAntidiagonal (A.one i) :=
  ⟨0, by rw [mul_zero, neg_zero]; exact A.one_degree i⟩

lemma EvenAntidiagonal.mul {x y : A.cohomHom i i} (h : EvenAntidiagonal x)
    (g : EvenAntidiagonal y) :
    EvenAntidiagonal (x ⋄ y) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := g
  refine ⟨n+m, ?_⟩
  have h : ((2*n, -(2*n)) : Degree) + (2*m, -(2*m)) = (2*(n+m), -(2*(n+m))) := by
    rw [mul_add, neg_add]; rfl
  exact h ▸ Homogeneous.mul hn hm

def ColumnTorsionBound (P : PointedBimodule A B i j) (S : Set (A.cohomHom i i)) : Prop :=
  ∀ ⦃M : Morita.RightModule A⦄ ⦃s⦄, M.VanishesBelow s →
    VanishesBelow ((M ⊚ P.bimodule).c () j) s ∧
    (∀ {g} (_ : totalDegree g ≤ s) {x : M.cohomology () i}, Homogeneous g x → x ⋈ P.point = 0 →
      ∃ a ∈ S, EvenAntidiagonal a ∧ x ◁ a = 0)

lemma columnTorsionBound_iff {A : Morita.DGAlgebra} (P : PointedLeftModule A ())
    (S : Set (AlgebraCohomology A)) :
    ColumnTorsionBound P S ↔ TorsionBound P S :=
  ⟨fun h =>
    ⟨fun _ _ low _ _ => by rw [add_zero]; exact (h low).1,
     fun low => (h low).2⟩,
   fun h _ _ low => ⟨h.relativeBound.apply_zero low () (), h.kernel_torsion low⟩⟩

variable {P P' : PointedBimodule A B i j} {Q : PointedBimodule B C j k}
variable {S S' : Set (A.cohomHom i i)} {T : Set (B.cohomHom j j)}

namespace ColumnTorsionBound

lemma equiv (p : ColumnTorsionBound P S) (e : PointedEquivalence P P') :
    ColumnTorsionBound P' S := by
  intro M s low
  have b := (e.map.prepend M).bijective () j
  refine ⟨(ConeBound.of_bij b).vanishesBelow (p low).1, ?_⟩
  intro g l x hx z
  exact (p low).2 l hx (b.injective (by rw [Zigzag.prepend_barPairing, e.map_point, z, map_zero]))

lemma comp [Subsingleton J] (p : ColumnTorsionBound P S) (q : ColumnTorsionBound Q T)
    (lift : ∀ b ∈ T, EvenAntidiagonal b → ∃ a : A.cohomHom i i, EvenAntidiagonal a ∧ a ▷ P.point =
        P.point ◁ b ∧
      ∀ x ∈ S, a ⋄ x ∈ S') :
    ColumnTorsionBound (P.comp Q) S' := by
  intro M s low

  have low' : (M ⊚ P.bimodule).VanishesBelow s := by
    intro _ j'
    rw [Subsingleton.elim j' j]
    exact (p low).1
  let e := barAssociator M P.bimodule Q.bimodule
  refine ⟨VanishesBelow.of_inj (q low').1 (e.bijective () k).injective, ?_⟩
  intro g l x hx z
  change x ⋈ P.point ⋈ Q.point = 0 at z
  have y : Homogeneous g (x ⋈ P.point) := (P.pairRight M).map_degree hx
  obtain ⟨b, hb, be, z⟩ := (q low').2 l y (by rw [←barAssociator_pair, z, map_zero])
  obtain ⟨a, ae, slidePoint, inS⟩ := lift b hb be
  have enter : (x ◁ a) ⋈ P.point = 0 := by
    rw [barPairing_balance, slidePoint, ← barPairing_rightAction]
    exact z
  obtain ⟨n, an⟩ := ae
  have l' : totalDegree (g + (2*n, -(2*n))) ≤ s := by
    change g.1 + g.2 ≤ s at l
    change g.1 + 2*n + (g.2 + -(2*n)) ≤ s
    omega
  obtain ⟨c, hc, ce, e⟩ := (p low).2 l' (hx.rightAction an) enter
  exact ⟨a ⋄ c, inS _ hc, EvenAntidiagonal.mul ⟨n, an⟩ ce, (rightAction_assoc ..).symm.trans e⟩

lemma one (p : P.CofiberBound 0) : ColumnTorsionBound P {A.one i} := by
  intro M s low
  refine ⟨(p.zero low).vanishesBelow (low ..), ?_⟩
  intro g l x hx z
  exact ⟨A.one _, rfl, EvenAntidiagonal.one .., (rightAction_one x).trans ((p.zero low).inj l hx z)⟩

lemma after [Subsingleton J] (p : P.CofiberBound 0) (q : ColumnTorsionBound Q T)
    (lift : ∀ b ∈ T, EvenAntidiagonal b → ∃ a ∈ S, EvenAntidiagonal a ∧ a ▷ P.point = P.point ◁ b) :
    ColumnTorsionBound (P.comp Q) S := by
  apply (one p).comp q
  intro b hb be
  obtain ⟨a, ha, ae, he⟩ := lift b hb be
  exact ⟨a, ae, he, by rintro _ rfl; rwa [cohomComp_id]⟩

lemma restrictL [Subsingleton J] (F : DGFunctor A B)
    (ff : (toQuasiFunctor F).FullyFaithful) {Q : PointedBimodule B C (F.obj i) k} {T}
    (q : ColumnTorsionBound Q T) (lift : ∀ b ∈ T, EvenAntidiagonal b →
      ∃ a ∈ S, EvenAntidiagonal a ∧ mapH (F.map i i) a = b) :
    ColumnTorsionBound (Q.restrict F (.id _) i k) S := by
  let f := toQuasiFunctor F
  have g : ((f.pointedAt i)).CofiberBound 0 :=
    PointedBimodule.cofiberBound_corepresentable (ff.corep _)
  refine (after g q ?_).equiv (PointedBimodule.asRestriction F i Q).symm
  intro b hb be
  obtain ⟨a, ha, ae, rfl⟩ := lift b hb be
  rw [← toQuasiFunctor_cohomology]
  exact ⟨a, ha, ae, (f.lift_mark a).symm⟩

end ColumnTorsionBound

def includeLeft (S : Set (A.cohomHom i i)) (B : IndexedCategory J) (j : J) :
    Set ((A ⊠ B).cohomHom (i, j) (i, j)) :=
  { y | ∃ x ∈ S, EvenAntidiagonal x ∧ crossProduct x (B.one j) = y }

def includeRight (A : IndexedCategory I) (i : I) (T : Set (B.cohomHom j j)) :
    Set ((A ⊠ B).cohomHom (i, j) (i, j)) :=
  { y | ∃ x ∈ T, EvenAntidiagonal x ∧ crossProduct (A.one i) x = y }

lemma EvenAntidiagonal.includeLeft {x : A.cohomHom i i} (ex : EvenAntidiagonal x)
    (B : IndexedCategory J) (j : J) :
    EvenAntidiagonal (crossProduct x (B.one j)) := by
  obtain ⟨n, g⟩ := ex
  exact ⟨n, by simpa only [add_zero] using g.crossProduct (B.one_degree j)⟩

lemma EvenAntidiagonal.includeRight {x : B.cohomHom j j} (ex : EvenAntidiagonal x)
    (A : IndexedCategory I) (i : I) :
    EvenAntidiagonal (crossProduct (A.one i) x) := by
  obtain ⟨n, g⟩ := ex
  exact ⟨n, by simpa only [zero_add] using (A.one_degree i).crossProduct g⟩

namespace ColumnTorsionBound

open DGCat.TensorUnit

lemma restrict {M : Type} {D : IndexedCategory M} [Subsingleton J] (F : DGFunctor A B)
    (G : DGFunctor D C) (i z)
    (ff : (toQuasiFunctor F).FullyFaithful) {Q : PointedBimodule B C (F.obj i) (G.obj z)} {T}
    (q : ColumnTorsionBound Q T) {S}
    (lift : ∀ b ∈ T, EvenAntidiagonal b →
      ∃ a ∈ S, EvenAntidiagonal a ∧ mapH (F.map i i) a = b) :
    ColumnTorsionBound (Q.restrict F G i z) S := by
  have h : ColumnTorsionBound (Q.restrict (.id _) G (F.obj i) z) T := q
  exact h.restrictL F ff lift

lemma tensorScalarR [Subsingleton I] (p : ColumnTorsionBound P S) :
    ColumnTorsionBound (P.externalTensor (scalarAlgebra.identity.pointedAt ()))
      (TensorTorsion.includeLeft S scalarAlgebra ()) := by
  refine (p.restrict A.rightUnitor B.rightUnitor (i, ()) (j, ())
    (toQuasiFunctor_fullyFaithful _ fun _ _ => (rightUnitorIso _).quasiIso) ?_).equiv P.rightUnitor.symm
  intro x hx xe
  exact ⟨_, ⟨x, hx, xe, rfl⟩, xe.includeLeft .., A.diagonal.removeUnitRight_h (i := i) (j := i) x⟩

lemma tensorScalarL [Subsingleton I] (p : ColumnTorsionBound P S) :
    ColumnTorsionBound ((scalarAlgebra.identity.pointedAt ()).externalTensor P)
      (TensorTorsion.includeRight scalarAlgebra () S) := by
  refine (p.restrict A.leftUnitor B.leftUnitor ((), i) ((), j)
    (toQuasiFunctor_fullyFaithful _ fun _ _ => (leftUnitorIso _).quasiIso) ?_).equiv P.leftUnitor.symm
  intro x hx xe
  exact ⟨_, ⟨x, hx, xe, rfl⟩, xe.includeRight .., A.diagonal.removeUnitLeft_h (i := i) (j := i) x⟩

end ColumnTorsionBound

lemma outer_zero_right {X Y Z X' Y' Z' : Cochain} (p : Pairing X Y Z) (q : Pairing X' Y' Z')
    (x x') {y} (g : Homogeneous 0 y) (y') :
    (Tensor.pair p q).H.e (crossProduct x x') (crossProduct y y') = crossProduct (p.H.e x y)
      (q.H.e x' y') := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := X'.surj x'
  obtain ⟨_, _, rfl⟩ := Y'.surj y'
  rw [← g.representative.class_eq]
  exact Cochain.cl_congr _ (tensorPair_of_degree_zero_right _ _ _ _ g.representative.degree _)

lemma tensor_action_eq {L : Type} {D : IndexedCategory L} {l : L} {R : PointedBimodule C D k l}
    {x : A.cohomHom i i} {y : B.cohomHom j j} {z : C.cohomHom k k} {w : D.cohomHom l l}
    (p : x ▷ P.point = P.point ◁ y) (r : z ▷ R.point = R.point ◁ w) :
    (P.externalTensor R).bimodule.leftAction (i := (i, k)) (i' := (i, k)) (crossProduct x z)
      (P.externalTensor R).point =
    (P.externalTensor R).bimodule.rightAction (j' := (j, l)) (P.externalTensor R).point
      (crossProduct y w) :=
  (outer_zero_right _ _ x z P.point_degree R.point).trans
    ((congrArg₂ (fun a b => crossProduct a b) p r).trans
      (crossProduct_pair_of_degree_zero _ _ P.point R.point_degree _ _).symm)

lemma unit_action_eq (P : PointedBimodule A B i j) :
    A.one i ▷ P.point = P.point ◁ B.one j := by simp

lemma identity_action_eq (x : A.cohomHom i i) :
    x ▷ (A.identity.pointedAt i).point = (A.identity.pointedAt i).point ◁ x :=
  (cohomComp_id x).trans (id_cohomComp x).symm

lemma ColumnTorsionBound.tensorIdL [Subsingleton J] (q : ColumnTorsionBound Q T)
    (A : IndexedCategory I) (i : I) :
    ColumnTorsionBound ((A.identity.pointedAt i).externalTensor Q)
      (TensorTorsion.includeRight A i T) := by
  let W : PointedBimodule A scalarAlgebra i () :=
    (A.identity.pointedAt i).restrict (.id _) (A.scalar i) i ()
  have hp : (W.externalTensor (B.identity.pointedAt j)).CofiberBound 0 := by
    have hw : W.CofiberBound 0 :=
      show (A.identity.pointedAt i).CofiberBound 0 from cofiberBound_pointedCorepresentable A i 0
    exact hw.tensorIdRight ..
  show ColumnTorsionBound (W.externalTensor Q) _
  refine (after hp q.tensorScalarL ?_).equiv
    ((PointedBimodule.CompositionEquivalence.right W).tensor (PointedBimodule.CompositionEquivalence.left Q)).toEquivalence
  rintro _ ⟨x, hx, xe, rfl⟩ _
  exact ⟨_, ⟨x, hx, xe, rfl⟩, xe.includeRight .., tensor_action_eq (unit_action_eq W)
      (identity_action_eq x)⟩

lemma columnBound_tensor {A B : Morita.DGAlgebra} {S : Set (AlgebraCohomology A)}
    {T : Set (AlgebraCohomology B)}
    {P : PointedLeftModule A ()} {Q : PointedLeftModule B ()} (p : ColumnTorsionBound P S)
      (q : ColumnTorsionBound Q T) :
    ColumnTorsionBound (P.externalTensor Q) (tensorDenominators S T) := by
  refine ((q.tensorIdL A ()).comp p.tensorScalarR ?_).equiv
    ((PointedBimodule.CompositionEquivalence.left P).tensor (PointedBimodule.CompositionEquivalence.right Q)).toEquivalence
  rintro _ ⟨a, ha, ae, rfl⟩ _
  refine ⟨_, ae.includeLeft B (), tensor_action_eq (identity_action_eq a) (unit_action_eq Q), ?_⟩
  rintro _ ⟨b, hb, -, rfl⟩
  exact ⟨a, ha, b, hb, by erw [includeLeft_apply, includeRight_apply]; rfl⟩

lemma ColumnTorsionBound.restrictR (F : DGFunctor C B) (k) {P : PointedBimodule A B i (F.obj k)}
    (p : ColumnTorsionBound P S) :
    ColumnTorsionBound (P.restrict (.id _) F i k) S := p

lemma ColumnTorsionBound.left_torsionBound {A B : Morita.DGAlgebra} {P : PointedBimodule A B () ()}
    {S : Set (AlgebraCohomology A)}
    (p : ColumnTorsionBound P S) : TorsionBound P.left S :=
  (columnTorsionBound_iff P.left S).mp (p.restrictR (B.scalar ()) ())

lemma inclusion_apply (f : I → J) (B : IndexedCategory J) (i : I) (x : B.cohomHom (f i) (f i)) :
    mapH ((B.inclusionFunctor f).map i i) x = x := by
  show mapH (B.homComplex (f i) (f i)).id x = x
  rw [mapH_id]
  rfl

end Morita.TensorTorsion

open Morita.TensorTorsion

theorem tensor_denominator_bound : Morita.TensorTorsionBound := by
  intro A B S T P Q p q
  let f : Unit → Unit × Unit := fun _ => ((), ())
  have h :=
    columnBound_tensor ((columnTorsionBound_iff P S).mpr p) ((columnTorsionBound_iff Q T).mpr q)
  have hp : ColumnTorsionBound (P.tensor Q) (Morita.tensorDenominators S T) :=
    h.restrict ((A ⊠ B).inclusionFunctor f) ((Morita.scalarAlgebra ⊠ Morita.scalarAlgebra).inclusionFunctor f) () ()
      (Morita.toQuasiFunctor_fullyFaithful _ fun _ _ => CochainMap.quasiIso_id _)
      (fun x hx xe => ⟨x, hx, xe, inclusion_apply _ _ _ _⟩)
  exact hp.left_torsionBound

end

end OAI.CategoryTheory.BigradedDG
