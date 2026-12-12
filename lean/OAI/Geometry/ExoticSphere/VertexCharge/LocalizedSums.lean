import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization

/-!
A direct sum of morphism spaces can be tested for bijectivity after localization.
-/

/-! `DirectSumDecomposition` means total arrow is an isomorphism from the direct sum, in
finite-use form (independence and additive span). -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace VertexCharge
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG Function

section Linear

variable {I : Type} {A : I → Type} {B : Type}
  [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
  [AddCommGroup B] [Module ℂ B]

structure DirectSumDecomposition (f : ∀ i, A i →ₗ[ℂ] B) : Prop where
  alone (s : Finset I) (v : ∀ i, A i) :
    ∑ i ∈ s, f i (v i) = 0 → ∀ i ∈ s, v i = 0
  span (P : B → Prop) (atom : ∀ i a, P (f i a))
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b)) (b : B) : P b

variable {f : ∀ i, A i →ₗ[ℂ] B}

lemma DirectSumDecomposition.inj (h : DirectSumDecomposition f) (i) : Injective (f i) := by
  classical
  intro x y e
  let v := Pi.single (M := A) i (x-y)
  have u : v i = x-y := Pi.single_eq_same ..
  have p := h.alone {i} v (by rw [Finset.sum_singleton, u, map_sub, e, sub_self]) i (by simp)
  rwa [u, sub_eq_zero] at p

open DirectSum in
lemma directSumDecomposition_directSum [DecidableEq I]
    (h : Bijective (DirectSum.toModule ℂ I B f)) : DirectSumDecomposition f where
  alone s v e i hi := by
    have k : ∑ j ∈ s, (DirectSum.lof ℂ I A j) (v j) = 0 := by
      apply h.injective
      simpa only [map_sum, map_zero, DirectSum.toModule_lof] using e
    have q := congrArg (DirectSum.component ℂ I A i) k
    rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi] at q
    · simpa using q
    · intro j hj n; rw [component.of, dite_eq_right n]
  span P atom zero add b := by
    obtain ⟨a, rfl⟩ := h.surjective b
    induction a using DirectSum.induction_on with
    | zero => rwa [map_zero]
    | of i a =>
      change P (DirectSum.toModule ℂ I B f (lof ℂ I A i a))
      rw [DirectSum.toModule_lof]
      exact atom i a
    | add _ _ ha hb => rw [map_add]; exact add _ _ ha hb

lemma DirectSumDecomposition.of_post {C : Type} [AddCommGroup C] [Module ℂ C] (p : B →ₗ[ℂ] C)
    (i : Injective p) {g : ∀ i, A i →ₗ[ℂ] C}
    (k : ∀ j a, p (f j a) = g j a) (h : DirectSumDecomposition g) : DirectSumDecomposition f where
  alone s v e := h.alone s v <| by
    simp_rw [← k]
    rw [← map_sum, e, map_zero]
  span P atom zero add b := by
    obtain ⟨a, e, ha⟩ := h.span (fun c => ∃ b, p b = c ∧ P b)
      (fun j a => ⟨_, k j a, atom j a⟩) ⟨0, map_zero _, zero⟩
      (by
        rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
        exact ⟨x+y, map_add .., add _ _ hx hy⟩) (p b)
    exact i e ▸ ha

lemma DirectSumDecomposition.moves (h : DirectSumDecomposition f)
    (g : B →ₗ[ℂ] B) (ig : Injective g)
    (p : I → I) (ip : Injective p)
    (go : ∀ i a, g (f i a) ∈ Set.range (f (p i))) (i) (b) :
    g b ∈ Set.range (f (p i)) ↔ b ∈ Set.range (f i) := by
  classical
  refine ⟨?_, by rintro ⟨a, rfl⟩; exact go i a⟩

  have iso : Bijective (DirectSum.toModule ℂ I B f) := by
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro a e
      rw [← DirectSum.sum_support_of a] at e ⊢
      simp only [map_sum, ← DirectSum.lof_eq_of ℂ, DirectSum.toModule_lof] at e
      refine Finset.sum_eq_zero ?_
      intro j m; rw [h.alone _ _ e j m, map_zero]
    · exact h.span _ (fun j x => ⟨_, DirectSum.toModule_lof ℂ j x⟩)
        ⟨_, map_zero _⟩ (by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, map_add ..⟩)
  let c (j : I) : B →ₗ[ℂ] A j :=
    (DirectSum.component ℂ I A j).comp
      (LinearEquiv.ofBijective _ iso).symm.toLinearMap
  have pin (j k : I) (a : A k) :
      f j (c j (f k a)) = if k = j then f k a else 0 := by
    have e :
        (LinearEquiv.ofBijective _ iso).symm.toLinearMap (f k a) = DirectSum.lof ℂ I A k a := by
      rw [← DirectSum.toModule_lof ℂ k a (φ := f)]
      exact (LinearEquiv.ofBijective _ iso).symm_apply_apply _
    unfold c
    rw [LinearMap.comp_apply, e, DirectSum.component.of]
    by_cases t : k = j
    · subst k; simp
    · simp [t]
  have square : g (f i (c i b)) = f (p i) (c (p i) (g b)) := by
    refine h.span (fun b => g (f i (c i b)) = f (p i) (c (p i) (g b))) ?_ ?_ ?_ b
    · intro j a
      obtain ⟨x, e⟩ := go j a
      rw [pin, ← e, pin, ip.eq_iff]
      split
      · exact e.symm
      rw [map_zero]
    · simp only [map_zero]
    · intro x y hx hy; simp only [map_add, hx, hy]
  rintro ⟨a, e⟩
  exact ⟨c i b, ig (by rw [square, ← e, pin, ite_eq_left rfl])⟩

end Linear

namespace Localization
variable {I X L : Type} {A : Morita.IndexedCategory X} {D : Set (Morita.PolynomialRing L)}
    (t : Morita.PolynomialLocalization A D)

abbrev localizationMap {x y} : A.cohomHom x y →ₗ[ℂ] t.target.cohomHom x y :=
  t.map.mapCohomology.toLinearMap

abbrev pre (p : Morita.PolynomialRing L) {x y} : A.cohomHom x y →ₗ[ℂ] A.cohomHom x y :=
  A.mul (t.eval y p).val

abbrev denominatorAction (p : Morita.PolynomialRing L) {x y} :
    t.target.cohomHom x y →ₗ[ℂ] t.target.cohomHom x y :=
  t.target.mul (t.localizedEval y p).val

lemma denominatorAction_pre (p) {x y} (v : A.cohomHom x y) :
    denominatorAction t p (localizationMap t v) = localizationMap t (pre t p v) :=
  (t.map.mapCohomology_mul _ _).symm

lemma denominatorAction_one {x y} (v : t.target.cohomHom x y) : denominatorAction t 1 v = v := by
  rw [denominatorAction, map_one]; exact Morita.id_cohomComp _

lemma denominatorAction_mul (p q) {x y} (v : t.target.cohomHom x y) :
    denominatorAction t (p*q) v = denominatorAction t p (denominatorAction t q v) := by
  rw [denominatorAction, map_mul]
  exact Morita.cohomComp_assoc ..

lemma unit {p} (hp : p ∈ D) {x y} :
    Bijective (denominatorAction t p (x := x) (y := y)) :=
  (t.isLocalization.post x y).action_bijective (fun i => t.eval i p) ⟨p, hp, rfl⟩

lemma ker {x y} (v : A.cohomHom x y) (e : localizationMap t v = 0) : ∃ p ∈ D, pre t p v = 0 := by
  obtain ⟨_, ⟨p, hp, rfl⟩, k⟩ := (t.isLocalization.post _ _).kernel_torsion v e
  exact ⟨p, hp, k⟩

lemma sur {x y} (v : t.target.cohomHom x y) :
    ∃ p ∈ D, ∃ a, denominatorAction t p v = localizationMap t a := by
  obtain ⟨_, ⟨p, hp, rfl⟩, a, k⟩ := (t.isLocalization.post _ _).clearsDenominators v
  exact ⟨p, hp, a, k⟩

lemma common {x y : I → X} (s : Finset I) (v : ∀ i, t.target.cohomHom (x i) (y i)) :
    ∃ p, (∀ a b, Injective (denominatorAction t p (x := a) (y := b))) ∧
      ∀ i ∈ s, ∃ u, denominatorAction t p (v i) = localizationMap t u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1, ?_, by simp⟩
    intro a b u u' e
    rwa [denominatorAction_one, denominatorAction_one] at e
  | insert i s _ ih =>
    obtain ⟨p, hp, k⟩ := ih
    obtain ⟨q, hq, u, hu⟩ := sur t (denominatorAction t p (v i))
    refine ⟨q*p, ?_, ?_⟩
    · intro a b v w e
      rw [denominatorAction_mul, denominatorAction_mul] at e
      exact hp _ _ ((unit t hq).1 e)
    · intro j m
      rw [denominatorAction_mul]
      rcases Finset.mem_insert.mp m with rfl|m
      · exact ⟨u, hu⟩
      obtain ⟨a, ea⟩ := k j m
      rw [ea, denominatorAction_pre]
      exact ⟨_, rfl⟩

end Localization

open _root_.OAI.Geometry.ExoticSphere.VertexCharge.Localization

lemma DirectSumDecomposition.localize {I X Y L : Type} {A : Morita.IndexedCategory X}
    {B : Morita.IndexedCategory Y} {D : Set (Morita.PolynomialRing L)}
    (s : Morita.PolynomialLocalization A D) (t : Morita.PolynomialLocalization B D) {x y : I → X}
      {u v : Y}
    {f : ∀ i, A.cohomHom (x i) (y i) →ₗ[ℂ] B.cohomHom u v}
    {g : ∀ i, s.target.cohomHom (x i) (y i) →ₗ[ℂ] t.target.cohomHom u v}
    (h : DirectSumDecomposition f)
    (cross : ∀ i a, g i (localizationMap s a) = localizationMap t (f i a))
    (base : ∀ p i a, pre t p (f i a) = f i (pre s p a))
    (den : ∀ p i a, denominatorAction t p (g i a) = g i (denominatorAction s p a)) :
    DirectSumDecomposition g where
  alone l a e j m := by
    obtain ⟨p, ip, k⟩ := common s l a
    choose! b hb using k
    have r : localizationMap t (∑ i ∈ l, f i (b i)) = 0 := calc
      _ = denominatorAction t p (∑ i ∈ l, g i (a i)) := by
        simp only [map_sum, den]; refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hb i hi, cross]
      _ = 0 := by rw [e,map_zero]
    obtain ⟨q, hq, r⟩ := ker t _ r
    simp only [map_sum, base] at r
    have n := h.alone _ _ r j m
    apply ip _ _
    apply (unit s hq).1
    rw [hb j m, denominatorAction_pre, n, map_zero, map_zero, map_zero]
  span P atom zero add a := by
    obtain ⟨p, hp, b, e⟩ := sur t a
    obtain ⟨c, k, m⟩ := h.span (fun b => ∃ c, localizationMap t b = denominatorAction t p c ∧ P c)
      (by
        intro i d
        obtain ⟨d', q⟩ := (unit s hp).2 (localizationMap s d)
        exact ⟨g i d', by rw [den,q,cross], atom _ _⟩)
      ⟨0, by rw [map_zero, map_zero], zero⟩
      (by
        rintro _ _ ⟨c, k, m⟩ ⟨d, r, n⟩
        exact ⟨c+d, by rw [map_add,map_add,k,r], add _ _ m n⟩) b
    exact (unit t hp).1 (k.symm.trans e.symm) ▸ m

end VertexCharge

end

end OAI.Geometry.ExoticSphere
