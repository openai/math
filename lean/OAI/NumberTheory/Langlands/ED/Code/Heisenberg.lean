module

public import OAI.NumberTheory.Langlands.ED.Code.Count
public import Mathlib.LinearAlgebra.Trace

/-!
# A Heisenberg computation and isogeny descent

We work with the alternating normalization of the cocycle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Code

open Torsion
open Matrix


open Module
open LinearMap (trace)

variable {B S : Mat}

lemma mp_det (B : Mat) : (mp B).det = B.det :=
  ((Int.castRingHom P).map_det B).symm

lemma mp_det_unit (hb : B.det ≠ 0) : IsUnit (mp B).det := by
  rwa [isUnit_iff_ne_zero, mp_det, Ne, Int.cast_eq_zero]

def unpull (B : Mat) (x : Plane) := (mp B)⁻¹ *ᵥ x

lemma unpull_mp (hb : B.det ≠ 0) (x) : unpull B (mp B *ᵥ x) = x := by
  rw [unpull, mulVec_mulVec, nonsing_inv_mul _ (mp_det_unit hb), one_mulVec]

lemma mp_unpull (hb : B.det ≠ 0) (x) : mp B *ᵥ unpull B x = x := by
  rw [unpull, mulVec_mulVec, mul_nonsing_inv _ (mp_det_unit hb), one_mulVec]

lemma unpull_add (B : Mat) (x y) : unpull B (x+y) = unpull B x + unpull B y :=
  mulVec_add ..

@[simp] lemma unpull_zero (B : Mat) : unpull B 0 = 0 := mulVec_zero _

abbrev Count (S : Mat) := Fin ((S.det ^ 2).toNat)

lemma card_count (S : Mat) : Fintype.card (Count S) = S.det ^ 2 := by
  rw [Fintype.card_fin, Int.toNat_of_nonneg (sq_nonneg _)]

variable {V : Type} [AddCommGroup V] [Module K0 V] [Phases]

structure Projective (B : Mat) (T : Plane → End K0 V) : Prop where
  zero : T 0 = 1
  mul {x y} (hx : Periods (mp B *ᵥ x)) (hy : Periods (mp B *ᵥ y)) :
    T x * T y = pairing x (mp B *ᵥ y) • T (x+y)

structure Heis (B : Mat) (T : Plane → End K0 V) : Prop extends Projective B T where
  period {x} (hx : Periods x) : T x = parity B x • 1

variable {T : Plane → End K0 V} [PhaseLaws]

lemma pairing_self_mp (hs : B.IsSymm) (x) : pairing x (mp B *ᵥ x) = 1 := by
  refine pairing_self_mulVec ?_ _
  ext i j : 1
  simp [hs.apply i j]

lemma pairing_pull (B S : Mat) (x y) :
    pairing x (mp (Sᵀ * B * S) *ᵥ y) =
      pairing (mp S *ᵥ x) (mp B *ᵥ mp S *ᵥ y) := by
  rw [pairing_mp_mulVec, mulVec_mulVec, mulVec_mulVec, mp_mul, mp_mul, mp_transpose, mul_assoc]

section
variable [Division] [TorsionData] [UnaryLaws]

lemma Projective.trace_zero (h : Projective B T) (hs : B.IsSymm) (hb : B.det ≠ 0)
    {x} (hx : Periods (mp B *ᵥ x)) (hn : ¬Periods x) :
    trace K0 V (T x) = 0 := by
  by_contra hnz
  apply hn
  intro i
  rw [phase_detect]
  intro l hl
  let y := unpull B (Pi.single i l)
  have hy : Periods (mp B *ᵥ y) := by
    rw [mp_unpull hb]; exact Periods.single i hl
  have hd : Periods (mp B *ᵥ (x-y)) := by rw [mulVec_sub]; exact hx.sub hy
  have h' := LinearMap.trace_mul_comm K0 (T y) (T (x-y))
  rw [h.mul hy hd, h.mul hd hy, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_add_cancel,
    add_sub_cancel, mul_left_inj' hnz, mulVec_sub, pairing_sub_right, pairing_sub_left,
    pairing_self_mp hs, div_one, div_one] at h'
  have hs' : pairing y (mp B *ᵥ x) = pairing (mp B *ᵥ y) x := by
    rw [pairing_mp_mulVec, (mp_symm hs).eq]
  rw [hs', mp_unpull hb, pairing_single_left, pairing_single_right] at h'
  rw [pow_two]
  nth_rw 2 [h']
  exact phase_comm_mul _ _

lemma Projective.lower [FiniteDimensional K0 V] [Nontrivial V]
    (h : Projective B T) (hs : B.IsSymm) (hb : B.det ≠ 0) :
    |B.det| ≤ (finrank K0 V : ℤ) := by
  obtain ⟨r,hr⟩ := reps hb 0 (card_count B)
  have hi : LinearIndependent K0 (T ∘ r) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have hn : Periods (mp B *ᵥ -r i) := by rw [mulVec_neg]; exact (hr.periods _).neg
    apply_fun (· * T (-r i)) at hw
    rw [zero_mul, Finset.sum_mul] at hw
    apply_fun trace K0 V at hw
    rw [map_zero, map_sum, Finset.sum_eq_single i] at hw
    · rw [Function.comp_apply, smul_mul_assoc, h.mul (hr.periods _) hn, add_neg_cancel, h.zero,
        mulVec_neg, pairing_neg_right, pairing_self_mp hs, inv_one, one_smul, map_smul,
        LinearMap.trace_one, smul_eq_mul] at hw
      exact (mul_eq_zero.mp hw).resolve_right (Nat.cast_ne_zero.mpr finrank_pos.ne')
    · intro j _ hji
      rw [Function.comp_apply, smul_mul_assoc, h.mul (hr.periods _) hn, map_smul, map_smul,
        h.trace_zero hs hb, smul_zero, smul_zero]
      · rw [mulVec_add]
        exact (hr.periods _).add hn
      · exact fun h => hji (hr.unique (reds_eq.mpr (by rwa [sub_eq_add_neg])))
    · simp
  have := hi.fintype_card_le_finrank
  rw [finrank_linearMap] at this
  rw [← sq_le_sq₀ (abs_nonneg _) (Int.natCast_nonneg _), sq_abs, ← card_count B, sq (finrank K0 V : ℤ)]
  exact_mod_cast this

end

omit [Phases] [PhaseLaws] in
lemma periods_pull {x} (hx : Periods (mp B *ᵥ mp S *ᵥ x)) :
    Periods (mp (Sᵀ * B * S) *ᵥ x) := by
  rw [mp_mul, mp_mul, ← mulVec_mulVec, ← mulVec_mulVec]
  exact hx.mulVec _

lemma Projective.lower_pull [FiniteDimensional K0 V] [Division] [TorsionData] [UnaryLaws]
    (h : Projective (Sᵀ * B * S) T)
    (hs : B.IsSymm) (hb : B.det ≠ 0) (hd : S.det ≠ 0)
    {W : Submodule K0 V} (hn : W ≠ ⊥)
    (hw : ∀ x, Periods (mp B *ᵥ mp S *ᵥ x) → ∀ v ∈ W, T x v ∈ W) :
    |B.det| ≤ (finrank K0 W : ℤ) := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hn
  classical
  let t (y) : End K0 W :=
    if hy : Periods (mp B *ᵥ y) then
      (T (unpull S y)).restrict (fun {v} => hw _ (by rwa [mp_unpull hd]) v)
    else 0
  suffices Projective B t from this.lower hs hb
  constructor
  · ext v : 2
    simp [t, h.zero]
  intro x y hx hy
  have hxy : Periods (mp B *ᵥ (x+y)) := by rw [mulVec_add]; exact hx.add hy
  simp only [t, dite_eq_left hx, dite_eq_left hy, dite_eq_left hxy]
  ext v : 2
  change (T (unpull S x) * T (unpull S y)) v =
    pairing x (mp B *ᵥ y) • T (unpull S (x+y)) v
  rw [h.mul, pairing_pull, mp_unpull hd, mp_unpull hd, unpull_add]
  · rfl
  all_goals exact periods_pull (by rwa [mp_unpull hd])

/-- Deck-normalized operator on an isogeny kernel. -/
def normal (B S : Mat) (T : Plane → End K0 V) (x : Plane) : End K0 V :=
  parity B (mp S *ᵥ x) • T x

def descended (B S : Mat) (T : Plane → End K0 V) : Submodule K0 V where
  carrier := {v | ∀ x, Periods (mp S *ᵥ x) → normal B S T x v = v}
  zero_mem' _ _ := map_zero _
  add_mem' {v w} hv hw x hx := by rw [map_add, hv x hx, hw x hx]
  smul_mem' c _ hv x hx := by rw [map_smul, hv x hx]

lemma mem_descended {v} :
    v ∈ descended B S T ↔
      ∀ x, Periods (mp S *ᵥ x) → T x v = parity B (mp S *ᵥ x) • v := by
  change (∀ _, _ → _) ↔ _
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [normal, LinearMap.smul_apply]
  constructor
  · intro h
    conv_rhs => rw [← h, smul_smul, ← sq, parity_sq, one_smul]
  · intro h
    rw [h, smul_smul, ← sq, parity_sq, one_smul]

namespace Heis

lemma normal_period (h : Heis (Sᵀ * B * S) T)
    {x} (hx : Periods x) : normal B S T x = 1 := by
  rw [normal, parity_pull _ _ hx, h.period hx, smul_smul, ← sq, parity_sq, one_smul]

lemma normal_mul (h : Heis (Sᵀ * B * S) T) (hs : B.IsSymm)
    {x y} (hx : Periods (mp S *ᵥ x)) (hy : Periods (mp S *ᵥ y)) :
    normal B S T x * normal B S T y = normal B S T (x+y) := by
  rw [normal, normal, normal, smul_mul_assoc, mul_smul_comm,
    h.mul (periods_pull (hx.mulVec B)) (periods_pull (hy.mulVec B)), pairing_pull,
    mulVec_add, parity_add hs hx hy, smul_smul, smul_smul]

lemma finrank_mul [FiniteDimensional K0 V] [Division] [TorsionData] [UnaryLaws]
    (h : Heis (Sᵀ * B * S) T) (hs : B.IsSymm) (hb : B.det ≠ 0) (hd : S.det ≠ 0) :
    (finrank K0 V : ℤ) = S.det ^ 2 * finrank K0 (descended B S T) := by
  obtain ⟨r,hr⟩ := reps hd 0 (card_count S)
  let D := normal B S T
  let L := ∑ i, D (r i)
  have hl v : L v ∈ descended B S T := by
    intro x hx
    change D x (L v) = L v
    obtain ⟨e,he⟩ := hr.shift _ hx
    simp only [L, LinearMap.sum_apply, map_sum]
    refine Fintype.sum_equiv e _ _ (fun i => ?_)
    have : D x * D (r i) = D (r (e i)) := by
      have hy : Periods (mp S *ᵥ (x+r i)) := by rw [mulVec_add]; exact hx.add (hr.periods i)
      have h' := h.normal_mul hs ((he i).mulVec S) hy
      rw [sub_add_cancel, h.normal_period (he i), one_mul] at h'
      exact (h.normal_mul hs hx (hr.periods _)).trans h'
    exact DFunLike.congr_fun this v
  let W := descended B S T
  let A := L.codRestrict W hl
  let d : K0 := Fintype.card (Count S)
  have ha : A ∘ₗ W.subtype = d • LinearMap.id := by
    ext v : 2
    change L v = d • (v : V)
    simp only [L, D, LinearMap.sum_apply, fun i => v.property (r i) (hr.periods i)]
    simp [d, Nat.cast_smul_eq_nsmul]
  have ht := LinearMap.trace_comp_comm' A W.subtype
  rw [ha, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  have ht' : trace K0 V L = finrank K0 V := by
    obtain ⟨i,hi⟩ := hr.full 0 (by simp)
    rw [reds_zero] at hi
    simp only [L,D]
    rw [map_sum, Finset.sum_eq_single i]
    · rw [h.normal_period (reds_eq_zero.mp hi), LinearMap.trace_one]
    · intro j _ hji
      rw [normal, map_smul, h.trace_zero, smul_zero]
      · rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hs.eq, mul_assoc]
      · simp [det_mul, hb, hd]
      · exact periods_pull ((hr.periods _).mulVec B)
      · exact fun hj => hji (hr.unique ((reds_eq_zero.mpr hj).trans hi.symm))
    · simp
  rw [← card_count S]
  have : (finrank K0 V : K0) = Fintype.card (Count S) * (finrank K0 W : K0) :=
    ht'.symm.trans ht
  exact_mod_cast this

end Heis
end OAI.NumberTheory.Langlands.ED.Code
