module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Model
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Refinements

/-!
# Two-step dimension shift, chain version

Suppose δ is an endomorphism of a contractible nonnegative complex K.
Suppose δ is split epic in positive degrees. Then
the positive-degree kernel complex is modelled by δ₀ (as a two-term
complex in degrees 1,2). We give an explicit quasi-isomorphism q from
the model. It depends only on the section at δ₁, and is equivariant for
operators respecting this section; no equivariant contraction needed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta

open _root_.CategoryTheory CategoryTheory Limits

open HomologicalComplex Preadditive

variable {C : Type*} [Category* C] [Abelian C]
  {Y K : CochainComplex C ℤ} {X A : C}

structure ImageStep (Y K : CochainComplex C ℤ) (D : A ⟶ A) where
  δ : K ⟶ K
  base : K.X 0 ≅ A
  substD : δ.f 0 ≫ base.hom = base.hom ≫ D
  s (n : ℤ) : K.X n ⟶ K.X n
  section_ {n} : 0 < n → s n ≫ δ.f n = 𝟙 _
  contract : Nonempty (Homotopy (𝟙 K) 0)
  vanish : IsZero (K.X (-1))
  j : Y ⟶ K
  mono (n) : Mono (j.f n)
  zero (n) : j.f n ≫ δ.f n = 0
  small (n : ℤ) : n ≤ 0 → IsZero (Y.X n)
  kernel {n : ℤ} (hn : 0 < n) {X} (x : X ⟶ K.X n) :
    x ≫ δ.f n = 0 → ∃ y, y ≫ j.f n = x

namespace ImageStep

variable {D : A ⟶ A} (I : ImageStep Y K D)

attribute [reassoc] section_ zero

attribute [local instance] mono
include I in
private lemma fill (i j k : ℤ) (h : i+1 = j) (g : j+1 = k)
    (x : X ⟶ K.X j) (hx : x ≫ K.d j k = 0) :
    ∃ t, t ≫ K.d i j = x := by
  obtain ⟨c⟩ := I.contract
  obtain rfl : i = (ComplexShape.up ℤ).prev j := by simp; omega
  obtain rfl : k = (ComplexShape.up ℤ).next j := by simp [g]
  have H := congrArg (x ≫ ·) (c.comm j)
  refine ⟨x ≫ c.hom j _, ?_⟩
  simpa [dNext, prevD, comp_add, ← Category.assoc, hx] using H.symm

/-- Augmentation differential in the new coordinates. -/
def a : A ⟶ K.X 1 := I.base.inv ≫ K.d 0 1

@[reassoc]
lemma a_d : I.a ≫ K.d 1 2 = 0 := by
  rw [a, Category.assoc, d_comp_d, comp_zero]

lemma fill_one (x : X ⟶ K.X 1) (hx : x ≫ K.d 1 2 = 0) :
    ∃ t, t ≫ I.a = x := by
  obtain ⟨t, ht⟩ := I.fill 0 1 2 rfl rfl x hx
  exact ⟨t ≫ I.base.hom, by rw [a, Category.assoc, Iso.hom_inv_id_assoc, ht]⟩

instance : Mono I.a := by
  have h : Mono (K.d 0 1) := by
    refine Preadditive.mono_of_cancel_zero _ (fun x hx => ?_)
    obtain ⟨t, ht⟩ := I.fill (-1) 0 1 rfl rfl x hx
    rw [← ht, I.vanish.eq_of_tgt t 0, zero_comp]
  unfold a
  infer_instance

@[reassoc]
lemma a_map (b : K ⟶ K) (c : A ⟶ A)
    (w : b.f 0 ≫ I.base.hom = I.base.hom ≫ c) :
    I.a ≫ b.f 1 = c ≫ I.a := by
  rw [← cancel_epi I.base.hom, a, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← w, Category.assoc, Iso.hom_inv_id_assoc, b.comm]

@[reassoc]
lemma a_δ : I.a ≫ I.δ.f 1 = D ≫ I.a :=
  I.a_map _ _ I.substD

/-- Section applied to the augmentation differential. -/
def u : A ⟶ K.X 1 := I.a ≫ I.s 1

@[reassoc]
lemma u_δ : I.u ≫ I.δ.f 1 = I.a := by
  rw [u, Category.assoc, section_ _ (by decide), Category.comp_id]

lemma exists_vector :
    ∃ q : Model D ⟶ Y,
    q.f 1 ≫ I.j.f 1 = I.a - D ≫ I.u ∧
    q.f 2 ≫ I.j.f 2 = -(I.u ≫ K.d 1 2) := by
  obtain ⟨x, hx⟩ := I.kernel (n:=1) (by decide) (I.a - D ≫ I.u) (by
    rw [sub_comp, a_δ, Category.assoc, u_δ, sub_self])
  obtain ⟨y, hy⟩ := I.kernel (n:=2) (by decide) (-(I.u ≫ K.d 1 2)) (by
    rw [neg_comp, Category.assoc, ← I.δ.comm, u_δ_assoc, a_d, neg_zero])
  refine ⟨Model.desc D x y ?_ ?_, hx, hy⟩
  · rw [← cancel_mono (I.j.f 2), Category.assoc, ← I.j.comm, ← Category.assoc, hx,
      sub_comp, a_d, zero_sub, Category.assoc, Category.assoc, hy, comp_neg]
  · rw [← cancel_mono (I.j.f 3), Category.assoc, ← I.j.comm, ← Category.assoc, hy,
      neg_comp, Category.assoc, d_comp_d, comp_zero, neg_zero, zero_comp]

def q : Model D ⟶ Y := I.exists_vector.choose

@[reassoc]
lemma one : I.q.f 1 ≫ I.j.f 1 = I.a - D ≫ I.u := I.exists_vector.choose_spec.1

@[reassoc]
lemma two : I.q.f 2 ≫ I.j.f 2 = -(I.u ≫ K.d 1 2) := I.exists_vector.choose_spec.2

theorem commutes (b : K ⟶ K) (c : A ⟶ A) (r : Y ⟶ Y)
    (wj : I.j ≫ b = r ≫ I.j)
    (wb : b.f 0 ≫ I.base.hom = I.base.hom ≫ c)
    (ws : I.s 1 ≫ b.f 1 = b.f 1 ≫ I.s 1)
    (wd : c ≫ D = D ≫ c) :
    Model.map D D c c wd ≫ I.q = I.q ≫ r := by
  have sq (i) : I.j.f i ≫ b.f i = r.f i ≫ I.j.f i :=
    congrArg (fun k => k.f i) wj
  have wu : I.u ≫ b.f 1 = c ≫ I.u := by
    rw [u, Category.assoc, ws, I.a_map_assoc b c wb]
  apply Model.ext
  · rw [← cancel_mono (I.j.f 1), comp_f, comp_f, Model.map_one, Category.assoc,
      Category.assoc, one, comp_sub, ← sq, one_assoc, sub_comp, I.a_map b c wb, Category.assoc,
      wu, ← Category.assoc, wd, Category.assoc]
  · rw [← cancel_mono (I.j.f 2), comp_f, comp_f, Model.map_two, Category.assoc,
      Category.assoc, two, comp_neg, ← sq, two_assoc, neg_comp, Category.assoc,
      ← b.comm, ← Category.assoc I.u, wu, Category.assoc]

/-! Quasi-isomorphism. We show a cycle lifting condition (equivalently,
find primitives for cycles in the cone). We don't need to pass to
covering families: K has a contraction. -/

private def Test {Y K : CochainComplex C ℤ} (q : K ⟶ Y) (n : ℤ) : Prop :=
  ∀ ⦃X⦄ (y : X ⟶ Y.X n) (x : X ⟶ K.X (n+1)), x ≫ K.d (n+1) (n+1+1) = 0 →
    x ≫ q.f (n+1) = y ≫ Y.d n (n+1) →
      ∃ (t : X ⟶ K.X n) (z : X ⟶ Y.X (n-1)),
        t ≫ K.d n (n+1) = x ∧ t ≫ q.f n + z ≫ Y.d (n-1) n = y

private lemma quasi_of_test (q : K ⟶ Y) (h : ∀ n, Test q n) : QuasiIso q := by
  refine ⟨fun i => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, isIso_iff_mono_and_epi]
  constructor
  · obtain ⟨n, rfl⟩ : ∃ n, i = n+1 := ⟨i-1, by omega⟩
    rw [mono_homologyMap_iff_up_to_refinements q n _ (n+1+1) (by simp) (by simp)]
    intro X x hx y hy
    obtain ⟨t, _, ht, -⟩ := h n y x hx hy
    exact ⟨X, 𝟙 X, inferInstance, t, by rw [Category.id_comp, ht]⟩
  · rw [epi_homologyMap_iff_up_to_refinements q (i-1) _ (i+1) (by simp) (by simp)]
    intro X y hy
    obtain ⟨t, z, ht, hz⟩ := h i y 0 zero_comp (zero_comp.trans hy.symm)
    exact ⟨X, 𝟙 X, inferInstance, t, ht, z, by rw [Category.id_comp, hz]⟩

private lemma low (n) (hn : n ≤ 0) : Test I.q n := by
  intro X y x hx hy
  obtain rfl := (I.small n hn).eq_of_tgt y 0
  refine ⟨0, 0, ?_, by rw [zero_comp, zero_comp, add_zero]⟩
  rw [zero_comp]
  obtain rfl | hs := eq_or_ne n 0
  · change X ⟶ A at x
    change x ≫ D = 0 at hx
    change x ≫ I.q.f 1 = _ at hy
    have hy' := congrArg (· ≫ I.j.f 1) hy
    rw [Category.assoc, one, comp_sub, ← Category.assoc, hx, zero_comp, sub_zero,
      zero_comp, zero_comp] at hy'
    rw [← cancel_mono I.a, hy', zero_comp]
  exact (Model.term_zero D _ (by omega) (by omega)).eq_of_tgt _ _

private lemma low_one : Test I.q 1 := by
  intro X y x _ hy
  change X ⟶ A at x
  change x ≫ I.q.f 2 = y ≫ Y.d 1 2 at hy
  obtain ⟨t, ht⟩ := I.fill_one (y ≫ I.j.f 1 + x ≫ I.u) (by
    rw [add_comp, Category.assoc, I.j.comm, ← Category.assoc, ← hy,
      Category.assoc, two, comp_neg, Category.assoc, neg_add_cancel])
  have e : t ≫ D = x := by
    rw [← cancel_mono I.a, Category.assoc, ← a_δ, ← Category.assoc, ht,
      add_comp, Category.assoc, zero, comp_zero, zero_add, Category.assoc, u_δ]
  refine ⟨t, 0, e, ?_⟩
  rw [zero_comp, add_zero, ← cancel_mono (I.j.f 1), Category.assoc, one,
    comp_sub, ← Category.assoc, e, ht, add_sub_cancel_right]

private lemma upper (n) (hn : 2 ≤ n) : Test I.q n := by
  intro X y x _ hy
  have z := Model.term_zero D (n+1) (by omega) (by omega)
  obtain ⟨b, hb⟩ := I.fill (n-1) n (n+1) (by omega) rfl (y ≫ I.j.f n) (by
    rw [Category.assoc, I.j.comm, ← Category.assoc, ← hy, z.eq_of_tgt x 0, zero_comp,
      zero_comp])
  have cyc : (b ≫ I.δ.f (n-1)) ≫ K.d (n-1) n = 0 := by
    rw [Category.assoc, I.δ.comm, ← Category.assoc, hb, Category.assoc, zero, comp_zero]
  obtain rfl | hs := eq_or_ne n 2
  · change X ⟶ K.X 1 at b
    change b ≫ K.d 1 2 = _ at hb
    obtain ⟨t, ht⟩ := I.fill_one (b ≫ I.δ.f 1) cyc
    obtain ⟨v, hv⟩ := I.kernel (n:=1) (by decide) (b - t ≫ I.u) (by
      rw [sub_comp, Category.assoc, u_δ, ht, sub_self])
    refine ⟨-t, v, z.eq_of_tgt _ _, ?_⟩
    change (-t) ≫ I.q.f 2 + v ≫ Y.d 1 2 = y
    rw [← cancel_mono (I.j.f 2), add_comp, Category.assoc, two, neg_comp, comp_neg, neg_neg,
      Category.assoc, ← I.j.comm, ← Category.assoc v, hv, sub_comp, hb,
      Category.assoc, add_sub_cancel]
  obtain ⟨t, ht⟩ := I.fill (n-2) (n-1) n (by omega) (by omega) _ cyc
  obtain ⟨v, hv⟩ := I.kernel (n:=n-1) (by omega)
    (b - t ≫ I.s (n-2) ≫ K.d (n-2) (n-1)) (by
      rw [sub_comp, Category.assoc, Category.assoc, ← I.δ.comm, I.section__assoc (by omega),
        ht, sub_self])
  refine ⟨0, v, z.eq_of_tgt _ _, ?_⟩
  rw [zero_comp, zero_add, ← cancel_mono (I.j.f n), Category.assoc, ← I.j.comm,
    ← Category.assoc, hv, sub_comp, hb, Category.assoc, Category.assoc, d_comp_d,
    comp_zero, comp_zero, sub_zero]

theorem quasi : QuasiIso I.q := by
  refine quasi_of_test _ (fun n => ?_)
  rcases lt_trichotomy n 1 with h|rfl|h
  · exact I.low n (by omega)
  · exact I.low_one
  · exact I.upper n (by omega)

end ImageStep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
