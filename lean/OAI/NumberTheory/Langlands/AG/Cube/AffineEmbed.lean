module

public import OAI.NumberTheory.Langlands.AG.LineFacts
public import OAI.NumberTheory.Langlands.AG.Immersion

import OAI.NumberTheory.Langlands.AG.Finite

/-! # Embedding affine schemes into cubes -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Cube

open Space

variable {k : Type} [CommRing k] {X Y : Space k}

public lemma chart [LynFacts] (n : ℕ) (X : Space k) :
    ∃ j : AffSpace X (Fin n) ⟶ Cube n X, OpenImm j ∧ j ≫ π n X = AffSpace.π _ _ := by
  induction n with
  | zero =>
    have : IsIso (AffSpace.π X (Fin 0)) :=
      (Space.isIso_iff_bijective _).mpr fun _ =>
        ⟨fun _ _ h => Prod.ext h (funext (fun i => i.elim0)), fun x => ⟨(x,Fin.elim0),rfl⟩⟩
    exact ⟨_, OpenImm.of_isIso (AffSpace.π X (Fin 0)), rfl⟩
  | succ n ih =>
    obtain ⟨j,hj,ej⟩ := ih
    let Y := AffSpace X (Fin n)
    let r : AffSpace X (Fin (n+1)) ⟶ Bar Y :=
      ⟨fun x => ((x.1,fun i => x.2 i.succ),fun _ => x.2 0), fun _ _ => rfl⟩
    have : IsIso r := (Space.isIso_iff_bijective _).mpr fun _ => by
      constructor
      · intro x y e
        refine Prod.ext (congrArg (·.1.1) e) (funext (Fin.cases ?_ ?_))
        · exact congrArg (·.2 ()) e
        · exact fun i => congrArg (·.1.2 i) e
      · intro z
        exact ⟨(z.1.1,Fin.cons (z.2 ()) z.1.2), Prod.ext
          (Prod.ext rfl rfl) rfl⟩
    refine ⟨r ≫ Lyn.chart Y 0 ≫ Lyn.map j, (OpenImm.of_isIso _).comp
      (((Lyn.facts Y).chart_open 0).comp (hj.base (Lyn.pullback j).flip)), ?_⟩
    exact congrArg (fun g => r ≫ Bar.π Y ≫ g) ej

public lemma embed [LynFacts] (hy : IsAffine Y) (hx : IsAffine X)
    {f : X ⟶ Y} (hf : FiniteType f) :
    ∃ (n : ℕ) (i : X ⟶ Cube n Y), Immersion i ∧ i ≫ π n Y = f := by
  obtain ⟨A,⟨a⟩⟩ := hy
  obtain ⟨B,⟨b⟩⟩ := hx
  obtain ⟨φ,e⟩ := Spec.map_surjective (b.hom ≫ f ≫ a.inv)
  let := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r =>
    (φ.hom.commutes r).symm
  have fg : Algebra.FiniteType A B := (finiteType_spec φ).mp
    (e.symm ▸ (FiniteType.of_isIso _).comp (hf.comp (.of_isIso _)))
  obtain ⟨n,s,hs⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp fg
  let q : AffSpace.Poly A (Fin n) ⟶ B := CommAlgCat.ofHom (s.restrictScalars k)
  have hq : AffSpace.polyMap A (Fin n) ≫ q = φ :=
    ConcreteCategory.hom_ext _ _ (fun x => s.commutes x)
  obtain ⟨j,hj,ej⟩ := chart n Y
  refine ⟨n,b.inv ≫ Spec.map q ≫ AffSpace.ofSpec A _ ≫ AffSpace.map a.hom _ ≫ j,
    (Immersion.of_isIso _).comp ((((closedImm_spec q).mpr hs).immersion).comp
      ((Immersion.of_isIso _).comp
        (((Immersion.of_isIso _).base (AffSpace.isPullback a.hom _).flip).comp hj.immersion))), ?_⟩
  simp only [Category.assoc, ej, AffSpace.map_π]
  rw [← Category.assoc (AffSpace.ofSpec ..), AffSpace.ofSpec_π,
      ← Category.assoc (Spec.map q), ← Spec.map_comp, hq, e]
  simp

end OAI.NumberTheory.Langlands.AG.Cube
