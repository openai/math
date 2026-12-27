module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Relative places

A `Pl k L M` is a place of `L` into `M` over `k`, viewed as a graph.
This file gives a little API for places, their valuation, and their residue,
and shows existence of places with residue the ground field.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev

/-- Place over `k`, viewed as a graph. -/
structure Pl (k L M : Type) [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] where
  rel : L → M → Prop
  const : ∀ c : k, rel (algebraMap k L c) (algebraMap k M c)
  add : ∀ {x x' y y'}, rel x y → rel x' y' → rel (x + x') (y + y')
  mul : ∀ {x x' y y'}, rel x y → rel x' y' → rel (x * x') (y * y')
  unique : ∀ {x y y'}, rel x y → rel x y' → y = y'
  total : ∀ x, (∃ y, rel x y) ∨ rel x⁻¹ 0

namespace Pl

variable {k L M N : Type} [Field k] [Field L] [Field M] [Field N]
  [Algebra k L] [Algebra k M] [Algebra k N]
  (p : Pl k L M) {x x' : L} {y y' : M}

lemma const' (p : Pl k L k) (c : k) : p.rel (algebraMap k L c) c := p.const _

lemma zero : p.rel 0 0 := by simpa using p.const 0
lemma one : p.rel 1 1 := by simpa using p.const 1

lemma neg (h : p.rel x y) : p.rel (-x) (-y) := by
  simpa using p.mul (p.const (-1)) h

lemma sub (h : p.rel x y) (h' : p.rel x' y') : p.rel (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact p.add h (p.neg h')

lemma sum {ι : Type*} (s : Finset ι) {x : ι → L} {y : ι → M}
    (h : ∀ i ∈ s, p.rel (x i) (y i)) : p.rel (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.zero
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.sum_insert his]
    exact p.add (h _ (by simp)) (ih fun j hj ↦ h _ (by simp [hj]))

lemma ne_zero (h : p.rel x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (p.unique h p.zero)

lemma inv (h : p.rel x y) (hy : y ≠ 0) : p.rel x⁻¹ y⁻¹ := by
  rcases p.total x⁻¹ with ⟨z,hz⟩ | h0
  · have H := p.mul h hz
    rw [mul_inv_cancel₀ (p.ne_zero h hy)] at H
    rwa [inv_eq_of_mul_eq_one_right (p.unique H p.one)]
  · exact absurd (p.unique h (by simpa using h0)) hy

lemma div (h : p.rel x y) (h' : p.rel x' y') (hy : y' ≠ 0) : p.rel (x / x') (y / y') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact p.mul h (p.inv h' hy)

/-- Composite place. -/
def trans (q : Pl k M N) : Pl k L N where
  rel x z := ∃ y, p.rel x y ∧ q.rel y z
  const c := ⟨_, p.const c, q.const c⟩
  add := by rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩; exact ⟨_, p.add a c, q.add b d⟩
  mul := by rintro _ _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩; exact ⟨_, p.mul a c, q.mul b d⟩
  unique := by
    rintro _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    obtain rfl := p.unique a c
    exact q.unique b d
  total x := by
    rcases p.total x with ⟨y,h⟩ | h
    · obtain rfl | hy := eq_or_ne y 0
      · exact .inl ⟨_, _, h, q.zero⟩
      rcases q.total y with ⟨z,h'⟩ | h'
      · exact .inl ⟨_, _, h, h'⟩
      · exact .inr ⟨_, p.inv h hy, h'⟩
    · exact .inr ⟨_, h, q.zero⟩

/-- The ring of integral elements. -/
def ball : Subalgebra k L where
  carrier := {x | ∃ y, p.rel x y}
  algebraMap_mem' c := ⟨_, p.const c⟩
  add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_, p.add a b⟩
  mul_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_, p.mul a b⟩

/-- Residue subfield. -/
def image : IntermediateField k M where
  carrier := {y | ∃ x, p.rel x y}
  algebraMap_mem' c := ⟨_, p.const c⟩
  add_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_, p.add a b⟩
  mul_mem' := by rintro _ _ ⟨_,a⟩ ⟨_,b⟩; exact ⟨_, p.mul a b⟩
  inv_mem' := by
    rintro y ⟨_,a⟩
    obtain rfl | hy := eq_or_ne y 0
    · rw [inv_zero]; exact ⟨_, p.zero⟩
    · exact ⟨_, p.inv a hy⟩

/-- Underlying valuation subring. -/
def vr : ValuationSubring L :=
  ⟨p.ball.toSubring, fun x ↦ (p.total x).imp_right fun h ↦ ⟨_,h⟩⟩

abbrev Γ := p.vr.ValueGroup
def v : Valuation L p.Γ := p.vr.valuation

lemma le_iff : p.v x ≤ 1 ↔ ∃ y, p.rel x y := p.vr.valuation_le_one_iff _

lemma le (h : p.rel x y) : p.v x ≤ 1 := p.le_iff.mpr ⟨_,h⟩

lemma unit (h : p.rel x y) : p.v x = 1 ↔ y ≠ 0 := by
  constructor
  · rintro e rfl
    have hx : x ≠ 0 := by rintro rfl; simp at e
    have : p.v x⁻¹ ≤ 1 := by simp [e]
    obtain ⟨_, h'⟩ := p.le_iff.mp this
    have H := p.mul h h'
    rw [mul_inv_cancel₀ hx, zero_mul] at H
    exact zero_ne_one (p.unique H p.one)
  · intro hy
    have h' := p.le (p.inv h hy)
    rw [map_inv₀] at h'
    have : p.v x ≠ 0 := by simpa using p.ne_zero h hy
    exact (p.le h).antisymm ((inv_le_one₀ (pos_iff_ne_zero.mpr this)).mp h')

lemma lt_iff : p.v x < 1 ↔ p.rel x 0 := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := p.le_iff.mp h.le
    obtain rfl : y = 0 := of_not_not fun hy' ↦ h.ne ((p.unit hy).mpr hy')
    exact hy
  · intro h
    exact lt_of_le_of_ne (p.le h) (fun e ↦ (p.unit h).mp e rfl)

/-- Residue, extended arbitrarily. -/
def res (x : L) : M := Classical.epsilon (p.rel x)

lemma rel_res (h : p.v x ≤ 1) : p.rel x (p.res x) := Classical.epsilon_spec (p.le_iff.mp h)

lemma res_eq (h : p.rel x y) : p.res x = y := p.unique (p.rel_res (p.le h)) h

lemma rel_ball (x : p.ball) : p.rel x (p.res x) := p.rel_res (p.le_iff.mpr x.2)

/-- Residue hom to the image field. -/
def reduce : p.ball →ₐ[k] p.image where
  toFun x := ⟨p.res x, _, p.rel_ball x⟩
  map_zero' := Subtype.ext (p.res_eq p.zero)
  map_one' := Subtype.ext (p.res_eq p.one)
  map_add' x y := Subtype.ext (p.res_eq (p.add (p.rel_ball x) (p.rel_ball y)))
  map_mul' x y := Subtype.ext (p.res_eq (p.mul (p.rel_ball x) (p.rel_ball y)))
  commutes' c := Subtype.ext (p.res_eq (p.const c))

lemma reduce_surjective : Function.Surjective p.reduce := by
  rintro ⟨_, x, h⟩
  exact ⟨⟨x,_,h⟩, Subtype.ext (p.res_eq h)⟩

lemma missing_ker {x : L} (hx : x ∉ p.ball) :
    ∃ z, z ≠ 0 ∧ p.reduce z = 0 := by
  have : x⁻¹ ≠ 0 := by simp; rintro rfl; exact hx p.ball.zero_mem
  have h := (p.total x).resolve_left hx
  exact ⟨⟨_, _, h⟩, fun e ↦ this (congrArg Subtype.val e), Subtype.ext (p.res_eq h)⟩

open IsLocalRing

lemma residue_place (V : ValuationSubring L) (hV : ∀ c, algebraMap k L c ∈ V) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (p : Pl k L E),
      p.vr = V ∧ ∀ y : E, ∃ x, p.rel x y := by
  let ι : k →+* V := (algebraMap k L).codRestrict V hV
  let := ((residue V).comp ι).toAlgebra
  let p : Pl k L (ResidueField V) := {
    rel x y := ∃ h, residue V ⟨x,h⟩ = y
    const c := ⟨hV c, rfl⟩
    add := by
      rintro x x' _ _ ⟨h,rfl⟩ ⟨h',rfl⟩
      exact ⟨add_mem h h', map_add (residue V) ⟨_,h⟩ ⟨_,h'⟩⟩
    mul := by
      rintro x x' _ _ ⟨h,rfl⟩ ⟨h',rfl⟩
      exact ⟨mul_mem h h', map_mul (residue V) ⟨_,h⟩ ⟨_,h'⟩⟩
    unique := by rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩; rfl
    total x := by
      by_cases h : x ∈ V
      · exact .inl ⟨_, h, rfl⟩
      · refine .inr ⟨(V.mem_or_inv_mem x).resolve_left h, (residue_eq_zero_iff _).mpr ?_⟩
        exact ValuationSubring.coe_mem_nonunits_iff.mp (V.inv_mem_nonunits_iff.mpr (.inr h))
  }
  refine ⟨_, inferInstance, inferInstance, p, ?_, ?_⟩
  · exact ValuationSubring.ext _ _ fun x ↦ ⟨fun ⟨_,h,_⟩ ↦ h, fun h ↦ ⟨_,h,rfl⟩⟩
  · intro y
    obtain ⟨x,rfl⟩ := residue_surjective y
    exact ⟨_,x.2,rfl⟩

lemma minimal_vr (V : ValuationSubring L) (hV : ∀ c, algebraMap k L c ∈ V) :
    ∃ W, W ≤ V ∧ Minimal (fun W ↦ ∀ c, algebraMap k L c ∈ W) W := by
  refine zorn_le_nonempty₀ (α := (ValuationSubring L)ᵒᵈ)
    {W | ∀ c, algebraMap k L c ∈ W.ofDual} ?_ V hV
  intro C hC ch _ _
  let B := ⨅ i : C, i.1.ofDual.toSubring
  have hB (x : L) : x ∈ B ∨ x⁻¹ ∈ B := by
    simp only [B, Subring.mem_iInf]
    by_contra! h
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
    rcases ch.total i.2 j.2 with le|le
    · have : j.1.ofDual ≤ i.1.ofDual := le
      exact hi (this ((j.1.ofDual.mem_or_inv_mem x).resolve_right hj))
    · have : i.1.ofDual ≤ j.1.ofDual := le
      exact hj (this ((i.1.ofDual.mem_or_inv_mem x).resolve_left hi))
  exact ⟨OrderDual.toDual ⟨B,hB⟩, fun c ↦ Subring.mem_iInf.mpr fun i ↦ hC i.2 c,
    fun i hi x hx ↦ Subring.mem_iInf.mp hx ⟨i,hi⟩⟩

lemma trans_le (q : Pl k M N) : (p.trans q).vr ≤ p.vr :=
  fun _ ⟨_,_,h,_⟩ ↦ ⟨_,h⟩

lemma const_mem (c : k) : algebraMap k L c ∈ p.vr := ⟨_, p.const _⟩

lemma minimal_implies_integral
    (h : Minimal (fun W ↦ ∀ c, algebraMap k L c ∈ W) p.vr)
    (surj : ∀ y, ∃ x, p.rel x y) : Algebra.IsIntegral k M := by
  refine ⟨fun y ↦ ?_⟩
  let B := (integralClosure k M).toSubring
  change y ∈ B
  have : IsIntegrallyClosedIn B M := inferInstanceAs (IsIntegrallyClosedIn (integralClosure k M) M)
  by_contra hy
  obtain ⟨V,hV,hyV⟩ := B.exists_le_valuationSubring_of_isIntegrallyClosedIn hy
  obtain ⟨E, _, _, q, rfl, -⟩ := residue_place V
    (fun c ↦ hV ((integralClosure k M).algebraMap_mem c))
  obtain ⟨x,hx⟩ := surj y
  have : p.vr ≤ (p.trans q).vr := h.2 (p.trans q).const_mem (p.trans_le q)
  obtain ⟨_,_,hx',hz⟩ := @this x ⟨_,hx⟩
  obtain rfl := p.unique hx hx'
  exact hyV ⟨_,hz⟩

def ofAlgHom (f : L →ₐ[k] M) : Pl k L M where
  rel x y := f x = y
  const := f.commutes
  add := by rintro _ _ _ _ rfl rfl; exact map_add ..
  mul := by rintro _ _ _ _ rfl rfl; exact map_mul ..
  unique h h' := h.symm.trans h'
  total _ := .inl ⟨_, rfl⟩

theorem refine_vr [IsAlgClosed k] (V : ValuationSubring L) (hV : ∀ c, algebraMap k L c ∈ V) :
    ∃ p : Pl k L k, p.vr ≤ V := by
  obtain ⟨W,leV,m⟩ := minimal_vr V hV
  obtain ⟨E, _, _, p, rfl, surj⟩ := residue_place W m.1
  have := p.minimal_implies_integral m surj
  let e : k ≃ₐ[k] E := .ofBijective (Algebra.ofId k E)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨p.trans (ofAlgHom e.symm.toAlgHom), (p.trans_le _).trans leV⟩

instance [IsAlgClosed k] : Nonempty (Pl k L k) :=
  ⟨(refine_vr (k := k) (L := L) ⊤ (fun _ ↦ ValuationSubring.mem_top _)).choose⟩

/-! ## Transcendence degree drops -/

open Algebra Function Cardinal

open MvPolynomial in
lemma injective_of_trdeg {A B : Type} [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k A] [Algebra k B] (fin : trdeg k A < ℵ₀)
    (f : A →ₐ[k] B) (hf : Surjective f) (le : trdeg k A ≤ trdeg k B) :
    Injective f := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k B
  choose t ht using fun i : s ↦ hf i
  have ai : AlgebraicIndependent k (f ∘ t) :=
    (show f ∘ t = Subtype.val from funext ht) ▸ hs.1
  have basis := (ai.of_comp f).isTranscendenceBasis_of_trdeg_le fin
    (le.trans_eq hs.cardinalMk_eq_trdeg.symm)
  let S := adjoin k (Set.range t)
  have : Algebra.IsAlgebraic S A := basis.isAlgebraic
  let := f.toRingHom.toAlgebra
  change Injective (algebraMap A B)
  apply Algebra.IsAlgebraic.injective_tower_top (R := S)
  rintro ⟨x,hx⟩ ⟨y,hy⟩ (h : f x = f y)
  refine Subtype.ext ?_
  change x = y
  simp only [S, ← aeval_range] at hx hy
  obtain ⟨P,rfl⟩ := hx
  obtain ⟨Q,rfl⟩ := hy
  have : P = Q := ai (by simpa only [Function.comp_def, ← comp_aeval, AlgHom.comp_apply] using! h)
  rw [this]

lemma image_trdeg_lt (fin : trdeg k L < ℵ₀) (miss : ∃ x : L, x ∉ p.ball) :
    trdeg k p.image < trdeg k L := by
  by_contra! h
  have le := trdeg_le_of_injective p.ball.val Subtype.val_injective
  have inj := injective_of_trdeg (le.trans_lt fin) p.reduce p.reduce_surjective (le.trans h)
  obtain ⟨_,hx⟩ := miss
  obtain ⟨z,nz,hz⟩ := p.missing_ker hx
  exact nz (inj (hz.trans (map_zero _).symm))

open Polynomial
open scoped TensorProduct

lemma pair_of_transcendental (hx : _root_.Transcendental k x) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (a b : L →ₐ[k] Ω),
      ∀ y, b x ≠ a y := by
  let T := L ⊗[k] L
  let a := (Algebra.TensorProduct.includeLeft : L →ₐ[k] T)
  let b := (Algebra.TensorProduct.includeRight : L →ₐ[k] T)
  let g := (aeval x : k[X] →ₐ[k] L)
  let g' := Algebra.TensorProduct.map (AlgHom.id L L) g
  let e := polyEquivTensor' k L
  let f : L[X] →ₐ[L] T := g'.comp e.toAlgHom
  have inj : Injective g' := Module.Flat.lTensor_preserves_injective_linearMap (M := L)
    g.toLinearMap (transcendental_iff_injective.mp hx)
  have inj' : Injective f := inj.comp e.injective
  have fX : f X = b x := by
    have H : e X = (1 : L) ⊗ₜ[k] X := by
      simp [e, polyEquivTensor_apply]
    change g' (e X) = _
    rw [H]
    simp [g', g, b]
  have fC (y : L) : f (C y) = a y := f.commutes y
  obtain ⟨P, -, _, hP⟩ := Ideal.exists_ideal_comap_le_prime (f := f) ⊥ ⊥
    (fun _ (h : f _ = 0) ↦ inj' (h.trans (map_zero f).symm))
  let q := IsScalarTower.toAlgHom k T P.ResidueField
  refine ⟨_, inferInstance, inferInstance, q.comp a, q.comp b, fun y h ↦ X_sub_C_ne_zero y (hP ?_)⟩
  rw [Ideal.mem_comap, map_sub, fX, fC, ← Ideal.algebraMap_residueField_eq_zero, map_sub]
  exact sub_eq_zero.mpr h

lemma pair (p : Pl k L L) (fin : trdeg k L < ℵ₀) (miss : ∃ x : L, x ∉ p.ball) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (a b : L →ₐ[k] Ω),
      (∀ y ∈ p.image, a y = b y) ∧ ∃ x, ∀ y, b x ≠ a y := by
  obtain ⟨x,hx⟩ : ∃ x : L, ¬ IsAlgebraic p.image x := by
    by_contra! h
    have : Algebra.IsAlgebraic p.image L := ⟨h⟩
    have lt := p.image_trdeg_lt fin miss
    nth_rw 1 [show trdeg k L = trdeg k p.image by
      rw [← trdeg_add_eq k p.image, trdeg_eq_zero (R := p.image), add_zero]] at lt
    exact lt.false
  obtain ⟨Ω, _, _, a,b,h⟩ := pair_of_transcendental hx
  let := ((algebraMap p.image Ω).comp (algebraMap k p.image)).toAlgebra
  have : IsScalarTower k p.image Ω := .of_algebraMap_eq fun _ ↦ rfl
  exact ⟨Ω, inferInstance, inferInstance, a.restrictScalars k, b.restrictScalars k,
    fun y hy ↦ (a.commutes ⟨y,hy⟩).trans (b.commutes ⟨y,hy⟩).symm, x,h⟩

end Pl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Chev
