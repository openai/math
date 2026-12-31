module

public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
public import OAI.NumberTheory.Langlands.AG.SpacePoint
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.CategoryTheory.Functor.OfSequence
import OAI.NumberTheory.Langlands.AG.AlgebraColim.Algebra
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! Countable iteration of faithfully flat ring extensions. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {k : Type} [CommRing k] {A B C : CommAlgCat.{0} k}

structure Shower (f : A ⟶ B) : Prop where
  flat : f.hom.toRingHom.Flat
  surj : Function.Surjective (primeMap f)

lemma Shower.comp {f : A ⟶ B} {g : B ⟶ C} (h : Shower f) (m : Shower g) : Shower (f ≫ g) :=
  ⟨h.flat.comp m.flat,h.surj.comp m.surj⟩

private lemma criterion (f : A ⟶ B) :
    f.hom.toRingHom.Flat ↔ ∀ {n : ℕ} (r : Fin n → A) (x : Fin n → B),
      ∑ i, f (r i) * x i = 0 → ∃ (m : ℕ) (s : Fin n → Fin m → A) (y : Fin m → B),
        (∀ i, x i = ∑ j, f (s i j) * y j) ∧ ∀ j, ∑ i, r i * s i j = 0 := by
  let := f.hom.toRingHom.toAlgebra
  exact ⟨fun h {_} _ _ => Module.Flat.iff_forall_isTrivialRelation.mp
    (show Module.Flat A B from h), fun h =>
      show Module.Flat A B from Module.Flat.iff_forall_isTrivialRelation.mpr fun {_ _ _} => h _ _⟩



namespace AlgebraColim
variable {D : ℕ ⥤ CommAlgCat.{0} k} {c : Cocone D}

private lemma cascade_flat (hc : IsColimit c)
    (h : ∀ ⦃i j⦄ (a : i ⟶ j), Shower (D.map a)) (i) :
    (c.ι.app i).hom.toRingHom.Flat := by
  rw [criterion]
  intro n r x e
  obtain ⟨j,a,y,hy⟩ := lift_family hc i x
  have e' : c.ι.app j (∑ z, D.map (homOfLE a) (r z) * y z) = c.ι.app j 0 := by
    simpa only [map_sum,map_mul,w_apply,hy,map_zero] using! e
  obtain ⟨l,b,g⟩ := eq_stage hc e'
  have u z : D.map (homOfLE b) (D.map (homOfLE a) (r z)) =
      D.map (homOfLE (a.trans b)) (r z) :=
    ConcreteCategory.congr_hom (D.map_comp (homOfLE a) (homOfLE b)).symm _
  simp only [map_sum,map_mul,u,map_zero] at g
  obtain ⟨m,s,v,hv,H⟩ := (criterion _).mp (h _).flat _ _ g
  refine ⟨m,s,fun z => c.ι.app l (v z),fun z => ?_, H⟩
  simpa only [map_sum,map_mul,w_apply,hy] using! congrArg (c.ι.app l) (hv z)

private lemma shower (hc : IsColimit c)
    (h : ∀ ⦃i j⦄ (a : i ⟶ j), Shower (D.map a)) (i) : Shower (c.ι.app i) := by
  have f := cascade_flat hc h i
  refine ⟨f,fun x => ?_⟩
  by_contra w
  have hm : primeMap (c.ι.app i) ⁻¹' (closure {x})ᶜ = Set.univ := by
    refine Set.eq_univ_of_forall fun y e => w ?_
    obtain ⟨z,-,rfl⟩ := f.generalizingMap_comap (specializes_iff_mem_closure.mpr e)
    exact ⟨z,rfl⟩
  obtain ⟨j, a, m⟩ := lands_open hc isClosed_closure.isOpen_compl hm
  obtain ⟨z,rfl⟩ := (h (homOfLE a)).surj x
  exact Set.eq_univ_iff_forall.mp m z (subset_closure rfl)

private lemma perfect (hc : IsColimit c) (p : ℕ) (h : ∀ i, PerfectRing (D.obj i) p) :
    PerfectRing c.pt p := by
  refine ⟨?_, ?_⟩
  · intro x y e
    obtain ⟨i,-,w,g⟩ := lift_family hc 0 (fun b : Bool => bif b then x else y)
    have eq : c.ι.app i ((w true)^p) = c.ι.app i ((w false)^p) := by rw [map_pow,map_pow,g,g]; exact e
    obtain ⟨j,a,f⟩ := eq_stage hc eq
    rw [map_pow,map_pow] at f
    have := congrArg (c.ι.app j) (PerfectRing.bijective_frobenius.injective f)
    rwa [w_apply,w_apply,g,g] at this
  · intro x
    obtain ⟨i,y,rfl⟩ := lift hc x
    obtain ⟨z,rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective y
    exact ⟨_,(map_pow _ z p).symm⟩

end AlgebraColim

lemma shower_sequence {R : ℕ → CommAlgCat.{0} k} (d : ∀ n, R n ⟶ R (n+1))
    (h : ∀ n, Shower (d n)) (p : ℕ) (hp : ∀ n, PerfectRing (R n) p) :
    ∃ (B : CommAlgCat.{0} k) (f : ∀ n, R n ⟶ B),
      PerfectRing B p ∧ (∀ n, Shower (f n)) ∧ (∀ n, d n ≫ f (n+1) = f n) := by
  let D := Functor.ofSequence d
  have g : ∀ ⦃i j⦄ (a : i ⟶ j), Shower (D.map a) := by
    rintro i j a
    induction leOfHom a with
    | refl =>
      rw [Subsingleton.elim a (𝟙 _),D.map_id]
      exact ⟨RingHom.Flat.id _, fun x => ⟨x,rfl⟩⟩
    | @step k e ih =>
      rw [Subsingleton.elim a (homOfLE e ≫ homOfLE k.le_succ),D.map_comp]
      exact (ih _).comp (by simpa [D] using! h k)
  have hc := colimit.isColimit D
  refine ⟨_, colimit.ι D, AlgebraColim.perfect hc p hp,AlgebraColim.shower hc g,fun n => ?_⟩
  simpa [D] using! colimit.w D (homOfLE n.le_succ)

end OAI.NumberTheory.Langlands.AG
