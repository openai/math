module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Grid

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.CardLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor

/-!
# Local rings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry
open BSD.Common

namespace BSD.FullSha.Blackboard

open IsLocalRing

variable {K : Type} [Field K] [NumberField K] [Places K]

instance (v : FPlace K) : Finite (ResidueField (ringAt v)) := by
  let f : ringAt v →+* LocalInt v.Completion :=
    ((algebraMap K _).comp (inc v)).codRestrict _ fun x => x.property
  have : IsLocalHom f := by
    constructor
    intro x hu
    rw [unit_ringAt]
    change ‖f x‖ = 1
    exact LocalInt.isUnit_iff.mp hu
  exact Finite.of_injective _ (ResidueField.map f).injective

/-- A single finite set in K maps onto the product of residue fields. -/
lemma residue_crt (T : Set (FPlace K)) (hT : T.Finite) :
    ∃ S : Set K, S.Finite ∧
      (∀ x ∈ S, ∀ v ∈ T, v.abs x ≤ 1) ∧
      ∀ y : (v : T) → ResidueField (ringAt v.val), ∃ x ∈ S,
        ∀ v : T, ∃ a, inc v.val a = x ∧ res v.val a = y v := by
  have := hT.fintype
  have haux (y : (v : T) → ResidueField (ringAt v.val)) :
      ∃ x, ∀ v : T, ∃ a, inc v.val a = x ∧ res v.val a = y v := by
    choose b hb using fun v => residue_surjective (y v)
    let z : (v : T) → v.val.Completion := fun v => algebraMap K _ (inc _ (b v))
    obtain ⟨x,hx⟩ := (FPlace.denseRange_pi _ Subtype.val_injective).exists_dist_lt z zero_lt_one
    use x
    intro v
    have hx' : v.val.abs (inc _ (b v)-x) < 1 := by
      rw [FPlace.abs_apply,map_sub, ← dist_eq_norm]
      exact (dist_le_pi_dist z _ v).trans_lt hx
    let e : ringAt v.val := ⟨_,hx'.le⟩
    refine ⟨b v - e,?_,?_⟩
    · rw [map_sub]
      exact sub_sub_cancel _ x
    · rw [map_sub,hb,(residue_ringAt _).mpr hx',sub_zero]
  choose f hf using haux
  refine ⟨Set.range f, Set.finite_range _, ?_, fun y => ⟨f y,⟨_,rfl⟩,hf y⟩⟩
  rintro _ ⟨y,rfl⟩ v hv
  obtain ⟨a,ha,-⟩ := hf y ⟨v,hv⟩
  rw [← ha]
  exact a.property

open IntermediateField in
lemma independent_of_large_order {F E : Type} [Field F] [Field E] [Finite F] [Finite E]
    [Algebra F E] {n : ℕ} (x : E) (h : Nat.card F ^ n < orderOf x) :
    LinearIndependent F (fun j : Fin n => x ^ j.val) := by
  have ho : orderOf x ≤ Nat.card F⟮x⟯ := by
    let x' : F⟮x⟯ := ⟨x, mem_adjoin_simple_self F x⟩
    exact le_of_eq_of_le (orderOf_injective F⟮x⟯.val.toMonoidHom F⟮x⟯.val.injective x')
      orderOf_le_card
  have hl : n ≤ (minpoly F x).natDegree := by
    rw [← adjoin.finrank (Algebra.IsIntegral.isIntegral x)]
    by_contra! hn
    have := h.trans_le ho
    let inst := Fintype.ofFinite F
    let inst := Fintype.ofFinite F⟮x⟯
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F)
      (V := F⟮x⟯)] at this
    exact this.not_ge (Nat.pow_le_pow_right Fintype.card_pos hn.le)
  exact (linearIndependent_pow (K := F) x).comp (Fin.castLE hl) (Fin.castLE_injective _)

variable {L : Type} [Field L] [NumberField L] [Places L]

/-- Compatible places along an embedding. -/
def Refines (f : K →+* L) (v : FPlace K) (w : FPlace L) : Prop :=
  ∀ a, w.abs (f a) = v.abs a

namespace Refines

variable {f : K →+* L} {v : FPlace K} {w : FPlace L} (h : Refines f v w)

def int : ringAt v →+* ringAt w :=
  (f.comp (inc v)).codRestrict _ fun a =>
    mem_ringAt.mpr ((h (inc v a)).le.trans (abs_inc_le a))

instance : IsLocalHom h.int := by
  constructor
  intro a ha
  rw [unit_ringAt, ← h]
  exact (unit_ringAt _).mp ha

def residue : ResidueField (ringAt v) →+* ResidueField (ringAt w) :=
  ResidueField.map h.int

lemma res_int (a : ringAt v) : res w (h.int a) = h.residue (res v a) := rfl

lemma inc_int (a : ringAt v) : inc w (h.int a) = f (inc v a) := rfl

include h in
lemma order_res {ℓ : ℕ} (hp : ℓ.Prime) (ζ : ringAt w) (hζ : IsPrimitiveRoot (inc w ζ) ℓ)
    (hℓ : Nat.card (ResidueField (ringAt v)) < ℓ) :
    orderOf (res w ζ) = ℓ := by
  have : Fact (Nat.Prime ℓ) := ⟨hp⟩
  have hpow : ζ ^ ℓ = 1 := inc_inj w (by rw [map_pow,hζ.pow_eq_one,map_one])
  apply orderOf_eq_prime (by rw [← map_pow,hpow,map_one])
  intro h1
  have hz : ∑ j ∈ Finset.range ℓ, ζ ^ j = 0 := by
    have ht := geom_sum_mul ζ ℓ
    rw [hpow,sub_self,mul_eq_zero,sub_eq_zero] at ht
    refine ht.resolve_right ?_
    intro e
    exact hζ.ne_one hp.one_lt (by rw [e,map_one])
  have hz' : (ℓ : ResidueField (ringAt v)) = 0 := by
    apply h.residue.injective
    simpa [h1] using congrArg (res w) hz
  let := Fintype.ofFinite (ResidueField (ringAt v))
  rw [← CharP.ringChar_of_prime_eq_zero hp hz', Nat.card_eq_fintype_card] at hℓ
  exact hℓ.not_ge (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec _ _).mp
    (FiniteField.cast_card_eq_zero _)))

variable {O : Type} [CommRing O] {n : ℕ} {M : Sketch O n} {i : O →+* K} {i' : O →+* L}

lemma base_comp (e : f.comp i = i') (hv : Fits i v) (hw : Fits i' w) :
    h.int.comp hv.base = hw.base := by
  subst i'
  rfl

lemma lift_map (e : f.comp i = i') (hv : Fits i v) (hw : Fits i' w) (x : M.G.pt i) :
    M.lift hw (M.G.map f e x) =
    M.G.map h.int (h.base_comp e hv hw) (M.lift hv x) := by
  apply (M.bijective_map_inc hw).injective
  rw [M.map_inc_lift, GS.map_map]
  have h1 := congrArg (M.G.map f e) (M.map_inc_lift hv x)
  rw [GS.map_map] at h1
  exact h1.symm

private lemma unit_dot_aux {R S F E : Type} [CommRing R] [CommRing S]
    [Field F] [Field E] [Finite F] [Finite E]
    (g : R →+* S) (f : F →+* E) (u : R →+* F) (v : S →+* E)
    [IsLocalHom v] (e : ∀ a, v (g a) = f (u a)) (ζ : S)
    (hζ : Nat.card F ^ n < orderOf (v ζ))
    (a : Fin n → R) (ha : ∃ j, IsUnit (a j)) :
    IsUnit ((fun j : Fin n => ζ ^ j.val) ⬝ᵥ g ∘ a) := by
  let := f.toAlgebra
  rw [← isUnit_map_iff v,isUnit_iff_ne_zero]
  intro hz
  obtain ⟨j,hj⟩ := ha
  apply (hj.map u).ne_zero
  have H := independent_of_large_order (F := F) (v ζ) hζ
  rw [Fintype.linearIndependent_iff] at H
  refine H (u ∘ a) ?_ j
  rw [← hz,dotProduct,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul,map_pow,Function.comp_apply,Function.comp_apply,e,mul_comm]
  rfl

include h in
lemma frame_power (ζ : ringAt w)
    (hζ : Nat.card (ResidueField (ringAt v)) ^ n < orderOf (res w ζ))
    (e : f.comp i = i') (hv : Fits i v) (hw : Fits i' w) (x : M.G.pt i) :
    M.Frame (fun j => ζ ^ j.val) (M.lift hw (M.G.map f e x)) := by
  rw [h.lift_map e hv hw]
  obtain ⟨a,ha⟩ := M.exists_coords (M.lift hv x)
  rw [(ha.map h.int (h.base_comp e hv hw)).frame_iff]
  exact unit_dot_aux h.int h.residue (res v) (res w) h.res_int ζ hζ a ha.exists_unit

end Refines
end BSD.FullSha.Blackboard

end OAI.NumberTheory.BirchSwinnertonDyer
