module
public import OAI.NumberTheory.BSD.AG.End.FLFMap
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.BSD.AG.Space.Affine

/-!
# More on finite locally free morphisms

Base change, composition, products. Positive rank implies surjective
on geometric points.
-/

public section
noncomputable section
set_option autoImplicit false

namespace RingHom.FLF

theorem retraction {K A : Type*} [Field K] [IsAlgClosed K] [CommRing A]
    {f : K →+* A} {n : ℕ} (hf : f.FLF n) (pos : 0 < n) :
    ∃ g : A →+* K, g.comp f = RingHom.id _ := by
  let := f.toAlgebra
  have : Nontrivial A := (hf.injective pos).nontrivial
  have : Module.Finite K A := hf.finite
  obtain ⟨I,hI⟩ := Ideal.exists_maximal A
  let q : (A ⧸ I) →ₐ[K] K := IsAlgClosed.lift
  let g := q.comp (Ideal.Quotient.mkₐ K I)
  exact ⟨g.toRingHom,RingHom.ext g.commutes⟩

end RingHom.FLF

namespace OAI.NumberTheory.BSD.AG

variable {W P Q X Y Z : Space} {f : Hom X Y} {m n : ℕ}

theorem Cart.flf {a : Hom P Q} {b : Hom P X} {c : Hom Q Y}
    (e : Cart a b c f) (hf : f.FLF n) : a.FLF n := by
  intro _ _ _ _ _ c' hA
  exact hf (c'.flip.paste e.flip).flip hA

namespace Hom

theorem IsIso.flf (hf : f.IsIso) : f.FLF 1 := by
  intro P Q a b c e hQ
  have ha := e.isIso hf
  exact ⟨ha.affine_iff.mpr hQ,.of_bijective ha.bijective_reg⟩

theorem flf_id (X : Space) : (Hom.id X).FLF 1 :=
  (isIso_id X).flf

namespace FLF

theorem comp {g : Hom Y Z} (hg : g.FLF n) (hf : f.FLF m) :
    (g.comp f).FLF (n * m) := by
  intro P Q a b c e hQ
  obtain ⟨k,rfl,h⟩ := e.factor (FP.cart c g)
  have hg' := hg (FP.cart c g) hQ
  have hf' := hf h hg'.1
  exact ⟨hf'.1,hf'.2.comp hg'.2⟩

theorem of_tests (h : ∀ {A : Type} [CommRing A] (c : Hom (Spec A) Y),
    ∃ (P : Space) (a : Hom P (Spec A)) (b : Hom P X),
      Cart a b c f ∧ Affine P ∧ (AG.fromSpec a).FLF n) :
    f.FLF n := by
  intro P Q a b c e hQ
  obtain ⟨A,_,i,hi⟩ := hQ.witness
  obtain ⟨P',a',b',e',hP',ha'⟩ := h (c.comp i)
  have e'' : Cart (i.comp a') b' c f := e'.transport hi rfl
  obtain ⟨j,hj,rfl,-⟩ := e.unique_iso e''
  have ha : a'.reg.FLF n := (RingHom.flf_comp_right_iff Spec.scalar_bijective).mp ha'
  exact ⟨hj.affine_iff.mpr hP',
    (ha.comp_of_bijective hi.bijective_reg).of_bijective_comp hj.bijective_reg⟩

theorem section_spec {K : Type} [Field K] [IsAlgClosed K]
    {f : Hom X (Spec K)} (hf : f.FLF n) (pos : 0 < n) :
    ∃ g, f.comp g = Hom.id _ := by
  have := hf.affine
  obtain ⟨e,he⟩ := hf.fromSpec.retraction pos
  obtain ⟨g,rfl⟩ := Affine.eval_surjective e
  exact ⟨g,ring_injective (he.trans (ring_map (RingHom.id K)).symm)⟩

theorem surjective (hf : f.FLF n) (pos : 0 < n)
    (K : Type) [Field K] [IsAlgClosed K] :
    Function.Surjective (f.app (R := .of K)) := by
  intro y
  have c := FP.cart (test y) f
  obtain ⟨g,hg⟩ := (c.flf hf).section_spec pos
  refine ⟨FP.snd _ _ (g (RingHom.id K)),?_⟩
  rw [← c.comm_apply, show FP.fst _ _ (g (RingHom.id K)) = RingHom.id _ from congr_app hg _]
  exact test_id _

section Pi

variable {ι : Type} (S : Space) {T : ι → Space}

/-- Endomorphism acting on selected factors. -/
private def applyOn [DecidableEq ι] (s : Finset ι) (g : ∀ i, Hom (T i) (T i)) :
    Hom (S.prod (Space.pi T)) (S.prod (Space.pi T)) :=
  (Hom.id S).prod (pi fun i => (if i ∈ s then g i else Hom.id _).comp (proj T i))

private theorem applyOn_apply [DecidableEq ι] (s : Finset ι) (g : ∀ i, Hom (T i) (T i))
    {R : LR} (p : S.prod (Space.pi T) R) (i : ι) :
    (applyOn S s g p).2 i = if i ∈ s then g i (p.2 i) else p.2 i := by
  change (if _ then _ else _ : Hom _ _) _ = _
  split <;> rfl

private theorem applyOn_insert [DecidableEq ι] (g : ∀ i, Hom (T i) (T i))
    {s : Finset ι} {i : ι} (hi : i ∉ s) :
    applyOn S (insert i s) g = (applyOn S {i} g).comp (applyOn S s g) := by
  refine Hom.ext _ _ fun p => Prod.ext rfl (funext fun j => ?_)
  simp only [comp_apply, applyOn_apply, Finset.mem_insert, Finset.mem_singleton]
  by_cases h : j = i
  · subst j
    simp [hi]
  · simp [h]

private theorem cart_applyOn [DecidableEq ι] (i : ι) (g : ∀ i, Hom (T i) (T i)) :
    Cart (applyOn S {i} g) ((Hom.id S).prod (proj T i))
      ((Hom.id S).prod (proj T i)) ((Hom.id S).prod (g i)) := by
  apply Cart.of_point
  · refine Hom.ext _ _ fun p => Prod.ext rfl ?_
    simp only [comp_apply, prod_apply, proj_apply, applyOn_apply, Finset.mem_singleton, ite_true]
  · intro R p q h
    have hi : p.2 i = g i q.2 := congrArg Prod.snd h
    have fst := congrArg Prod.fst h
    refine ⟨(p.1, Function.update p.2 i q.2),
      Prod.ext rfl (funext fun j => ?_),
      Prod.ext fst (Function.update_self _ _ _)⟩
    rw [applyOn_apply]
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [hj]
  · intro R p q h h'
    have fst := congrArg Prod.fst h
    refine Prod.ext fst (funext fun j => ?_)
    by_cases hj : j = i
    · subst j; exact congrArg Prod.snd h'
    · simpa only [applyOn_apply, Finset.mem_singleton, ite_eq_right hj]
        using congrFun (congrArg Prod.snd h) j
  · intro A _ p hp hp'
    refine ⟨hp.1, fun j => ?_⟩
    by_cases hj : j = i
    · subst j; exact hp'.2
    · simpa only [applyOn_apply, Finset.mem_singleton, ite_eq_right hj] using hp.2 j

/-- Finite products, for base-changed endomorphisms. -/
theorem pi_endo [Fintype ι] {g : ∀ i, Hom (T i) (T i)} {d : ι → ℕ}
    (hg : ∀ i, ((Hom.id S).prod (g i)).FLF (d i)) :
    ((Hom.id S).prod (pi fun i => (g i).comp (proj T i))).FLF (∏ i, d i) := by
  classical
  suffices h : ∀ s : Finset ι, (applyOn S s g).FLF (∏ i ∈ s, d i) by
    simpa only [applyOn, Finset.mem_univ, ite_true] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [applyOn, Finset.notMem_empty, ite_false, Finset.prod_empty]
    exact flf_id _
  | @insert i s hi ih =>
    rw [applyOn_insert S g hi, Finset.prod_insert hi]
    exact ((cart_applyOn S i g).flf (hg i)).comp ih

end Pi

end FLF
end Hom
end OAI.NumberTheory.BSD.AG
