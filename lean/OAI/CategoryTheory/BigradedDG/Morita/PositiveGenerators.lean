import Mathlib.LinearAlgebra.Dual.Lemmas
import OAI.CategoryTheory.BigradedDG.Morita.PerfectExtensions

/-!
Tensor products and transport of positive families of generators.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false

open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function

namespace CategoryTheory.BigradedDG.Morita

variable {I J : Type} {S T U : BundledCategory}

/-- `PositiveGenerators` on a possibly non-`IsComplete` category, without generation. -/
structure BundledCategory.PositiveFamily (S : BundledCategory) (x : I → S) : Prop where
  diagonal (i j d) (a : S.cohomology (x i) (x j)) :
    Homogeneous d a → a ≠ 0 → d.1 ≤ 0 ∧ (0 < totalDegree d ∨ (d = 0 ∧ i = j))
  nonzero (i) : S.one (x i) ≠ 0
  scalar (i) (a : S.cohomology (x i) (x i)) : Homogeneous 0 a → ∃ c : ℂ, a = c • S.one _

variable {x : I → S}

lemma BundledCategory.PositiveGenerators.positiveFamily (l : S.PositiveGenerators x) :
    S.PositiveFamily x :=
  ⟨l.diagonal, l.nonzero, l.scalar⟩

lemma BundledCategory.PositiveFamily.positiveGenerators (d : S.IsComplete) (g : S.Generates x)
    (r : S.PositiveFamily x) :
    S.PositiveGenerators x :=
  ⟨d, g, r.diagonal, r.nonzero, r.scalar⟩

lemma BundledCategory.PositiveFamily.of_image (r : S.PositiveFamily x) {z : I → T}
    (f : ∀ i j, CohomologyMap (S.homComplex (x i) (x j)) (T.homComplex (z i) (z j)))
    (b : ∀ i j, Bijective (f i j))
    (id : ∀ i, f i i (S.one _) = T.one _) :
    T.PositiveFamily z where
  diagonal i j d a g nz := by
    obtain ⟨a, rfl⟩ := (b i j).surjective a
    refine r.diagonal _ _ _ a ((f i j).reflects_degree (b i j).injective g) ?_
    rintro rfl; exact nz (map_zero _)
  nonzero i e := r.nonzero i ((b i i).injective (by rw [map_zero, id, e]))
  scalar i a g := by
    obtain ⟨a, rfl⟩ := (b i i).surjective a
    obtain ⟨c, rfl⟩ := r.scalar i a ((f i i).reflects_degree (b i i).injective g)
    exact ⟨c, by rw [map_smul, id]⟩

lemma BundledCategory.PositiveFamily.along (r : S.PositiveFamily x) (e : J → I) (k : Injective e) :
    S.PositiveFamily (x ∘ e) where
  diagonal i j d a g nz := by
    have h := r.diagonal (e i) (e j) d a g nz
    rw [k.eq_iff] at h
    exact h
  nonzero i := r.nonzero (e i)
  scalar i := r.scalar (e i)

lemma BundledCategory.PositiveFamily.of_isomorphic (r : S.PositiveFamily x) {y : I → S}
    (v : ∀ i, S.Isomorphic (x i) (y i)) :
    S.PositiveFamily y :=
  r.of_image (fun i j => (v i).some.transportHom (v j).some)
    (fun _ _ => CohomologyIso.transportHom_bijective ..) (fun _ => CohomologyIso.transportHom_one _)

lemma BundledCategory.Generates.substituteIsomorphic (h : S.Generates x) (z : J → S)
    (v : ∀ i, ∃ j, S.Isomorphic (x i) (z j)) :
    S.Generates z :=
  generates_iff.mpr fun u => (h.builtFrom u).bind (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, b⟩ := v i
    exact (BundledCategory.BuiltFrom.of (Set.mem_range_self j)).isomorphic b.symm)

lemma BundledCategory.PositiveGenerators.relabel (l : S.PositiveGenerators x) (e : J → I)
    (b : Bijective e)
    {z : J → S} (v : ∀ j, S.Isomorphic (x (e j)) (z j)) :
    S.PositiveGenerators z :=
  let h : S.Generates z := l.generates.substituteIsomorphic _ fun i =>
    let ⟨j, h⟩ := b.surjective i
    ⟨j, h ▸ v j⟩
  ((l.positiveFamily.along e b.injective).of_isomorphic v).positiveGenerators l.isComplete h

lemma BundledCategory.tensorProduct_generates {y : J → T} (h : S.Generates x) (k : T.Generates y) :
    (S.tensorProduct T).Generates (Prod.map x y) := by
  apply generates_iff.mpr
  rintro ⟨a, b⟩
  refine (h.builtFrom a).map ((S.tensorProduct T).identity.left b) ?_
  rintro _ ⟨i, rfl⟩
  refine (k.builtFrom b).map ((S.tensorProduct T).identity.right (x i)) ?_
  rintro _ ⟨j, rfl⟩
  exact .of ⟨(i, j), rfl⟩

open scoped TensorProduct in
lemma Kunneth.crossProduct_ne_zero_iff {X Y : Cochain} {x : Cohomology X} {y : Cohomology Y} :
    crossProduct x y ≠ 0 ↔ x ≠ 0 ∧ y ≠ 0 := by
  constructor
  · intro h
    constructor <;> rintro rfl <;> simp at h
  · rintro ⟨h, k⟩ e
    have t : x ⊗ₜ[ℂ] y = 0 :=
      (Kunneth.tensorComparison_bijective (X := X) (Y := Y)).injective (e.trans (by simp))
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ h
    let f : Cohomology X →ₗ[ℂ] Cohomology Y →ₗ[ℂ] Cohomology Y := φ.smulRight LinearMap.id
    have p := congrArg (TensorProduct.lift f) t
    rw [TensorProduct.lift.tmul, map_zero] at p
    change φ x • y = 0 at p
    rw [hφ, one_smul] at p
    exact k p

lemma BundledCategory.PositiveFamily.tensorProduct {y : J → T} (sx : S.PositiveFamily x)
    (sy : T.PositiveFamily y) :
    (S.tensorProduct T).PositiveFamily (Prod.map x y) where
  diagonal := by
    rintro ⟨i, j⟩ ⟨k, l⟩ g z hz
    refine Kunneth.fixedDegree_induction (X := S.homComplex (x i) (x k))
      (Y := T.homComplex (y j) (y l))
      (fun z => z ≠ 0 → _) (fun h => (h rfl).elim) ?_ ?_ z hz
    · intro a b _ _ ha hb ne
      by_cases h : a = 0
      · subst a
        rw [zero_add] at ne; exact hb ne
      · exact ha h
    · rintro d e a b ha hb rfl ne
      obtain ⟨na, nb⟩ := Kunneth.crossProduct_ne_zero_iff.mp ne
      obtain ⟨u, r⟩ := sx.diagonal _ _ d a ha na
      obtain ⟨v, s⟩ := sy.diagonal _ _ e b hb nb
      refine ⟨add_nonpos u v, ?_⟩
      rcases r with r|⟨rfl,rfl⟩ <;> rcases s with s|⟨rfl,rfl⟩
      · left; simp only [totalDegree, Prod.snd_add, Prod.fst_add] at *; omega
      · left; rwa [add_zero]
      · left; rwa [zero_add]
      · exact .inr ⟨add_zero _, rfl⟩
  nonzero p := Kunneth.crossProduct_ne_zero_iff.mpr ⟨sx.nonzero p.1, sy.nonzero p.2⟩
  scalar := by
    rintro ⟨i, j⟩ z hz
    refine Kunneth.fixedDegree_induction
      (fun z => ∃ c : ℂ, z = c • crossProduct (S.one (x i)) (T.one (y j)))
      ⟨0, (zero_smul ..).symm⟩ ?_ ?_ z hz
    · rintro _ _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a+b, (add_smul ..).symm⟩
    · intro d e a b ha hb h
      by_cases n : crossProduct a b = 0
      · exact ⟨0, by rw [n, zero_smul]⟩
      obtain ⟨na, nb⟩ := Kunneth.crossProduct_ne_zero_iff.mp n
      have hd := (sx.diagonal _ _ d a ha na).2
      have he := (sy.diagonal _ _ e b hb nb).2
      have : d = 0 := by
        rcases hd with hd|⟨rfl,_⟩
        · rcases he with he|⟨rfl,_⟩
          · have t : 0 < totalDegree (d+e) := by simp only [totalDegree,Prod.fst_add,Prod.snd_add] at *; omega
            simp [← h, totalDegree] at t
          · exact (add_zero d).symm.trans h.symm
        · rfl
      subst d
      rw [zero_add] at h; subst e
      obtain ⟨c, rfl⟩ := sx.scalar i a ha
      obtain ⟨r, rfl⟩ := sy.scalar j b hb
      exact ⟨r*c, by rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul]⟩

lemma BundledCategory.PositiveGenerators.bi {y : J → T} (sx : S.PositiveGenerators x)
    (sy : T.PositiveGenerators y)
    (f : Bifunctor S T U) (ff : f.underlying.FullyFaithful) (g : U.Generates f.obj)
      (d : U.IsComplete) :
    U.PositiveGenerators (fun p : I × J => f.obj₂ (x p.1) (y p.2)) :=
  ((sx.positiveFamily.tensorProduct sy.positiveFamily).of_image (z := f.obj ∘ Prod.map x y)
      (fun _ _ => f.mapCohomology)
    (fun _ _ => ff _ _) (fun _ => f.h_one _)).positiveGenerators d
      ((tensorProduct_generates sx.generates sy.generates).transOp f g)

lemma BundledCategory.PositiveFamily.point (I : Type) [Subsingleton I] (u : S)
    (s : Bijective (fun c : ℂ => c • S.one u)) :
    S.PositiveFamily (fun _ : I => u) where
  nonzero _ h := one_ne_zero (s.injective (a₁ := 1) (a₂ := 0) (by simp [h]))
  scalar _ a _ := by obtain ⟨c,rfl⟩ := s.surjective a; exact ⟨c,rfl⟩
  diagonal i j d a g n := by
    have g0 : Homogeneous 0 a := by
      obtain ⟨c, rfl⟩ := s.surjective a
      exact Homogeneous.smul c (S.underlying.one_degree u)
    by_cases e : d = 0
    · subst d; exact ⟨le_rfl, .inr ⟨rfl, Subsingleton.elim ..⟩⟩
    let L := (S.homComplex u u).coh.cx.toGrading
    exact (n ((L.mem_component.mp g).symm.trans (L.proj_eq_zero_of_ne e g0))).elim

end CategoryTheory.BigradedDG.Morita

end

end OAI
