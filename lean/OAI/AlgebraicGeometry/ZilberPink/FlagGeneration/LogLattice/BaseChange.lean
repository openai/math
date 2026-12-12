module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.SplitBundles

/-!
# Degree bounds and base change on rack data

Cf release Curves.Cover.FrameDefs on signed degree bounds.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

section
variable {A R : Type*} [Semiring A] [Semiring R]

namespace Deg

variable {a b : A[X]} {m n : ℤ}

theorem iff_natDegree : Deg a m ↔ (a ≠ 0 → (a.natDegree : ℤ) ≤ m) := by
  constructor
  · intro h ha
    by_contra! hl
    exact (leadingCoeff_ne_zero.mpr ha) (h _ hl)
  · intro h i hi
    by_cases ha : a = 0
    · simp [ha]
    apply coeff_eq_zero_of_natDegree_lt
    have := h ha
    omega

lemma natDegree (h : Deg a m) (ha : a ≠ 0) : (a.natDegree : ℤ) ≤ m :=
  iff_natDegree.mp h ha

lemma mono (h : Deg a m) (hm : m ≤ n) : Deg a n :=
  fun i hi => h i (lt_of_le_of_lt hm hi)

lemma natural : Deg a a.natDegree :=
  iff_natDegree.mpr fun _ => le_rfl

lemma eq_zero (h : Deg a m) (hm : m < 0) : a = 0 := by
  ext i
  rw [h i (by omega), coeff_zero]

@[simp] lemma zero : Deg (0 : A[X]) m := fun _ _ => coeff_zero _

protected lemma C (c : A) : Deg (C c) 0 := by
  simpa using (natural (a := Polynomial.C c))

lemma one : Deg (1 : A[X]) 0 := by
  simpa using (Deg.C (A := A) 1)

protected lemma X_pow (d : ℕ) : Deg ((X : A[X]) ^ d) d := by
  intro i hi
  rw [coeff_X_pow, ite_eq_right (by omega)]

protected lemma X : Deg (X : A[X]) 1 := by
  simpa using (Deg.X_pow (A := A) 1)

lemma add (ha : Deg a m) (hb : Deg b m) : Deg (a+b) m := by
  intro i hi
  rw [coeff_add, ha i hi, hb i hi, add_zero]

lemma mul (ha : Deg a m) (hb : Deg b n) : Deg (a*b) (m+n) := by
  rw [iff_natDegree]
  intro hab
  have := ha.natDegree (left_ne_zero_of_mul hab)
  have := hb.natDegree (right_ne_zero_of_mul hab)
  have := natDegree_mul_le (p := a) (q := b)
  omega

lemma smul {S : Type*} [SMulZeroClass S A] (ha : Deg a m) (c : S) : Deg (c • a) m := by
  intro i hi
  rw [coeff_smul, ha i hi, smul_zero]

lemma sum {ι : Type*} {s : Finset ι} {f : ι → A[X]} (h : ∀ i ∈ s, Deg (f i) m) :
    Deg (∑ i ∈ s, f i) m := by
  exact Finset.sum_induction f (fun p => Deg p m) (fun _ _ => add) zero h

lemma map (ha : Deg a m) (φ : A →+* R) : Deg (a.map φ) m := by
  intro i hi
  rw [coeff_map, ha i hi, map_zero]

lemma of_map {φ : A →+* R} (h : Deg (a.map φ) m) (hφ : Function.Injective φ) : Deg a m := by
  intro i hi
  apply hφ
  rw [map_zero, ← coeff_map]
  exact h i hi

lemma derivative (ha : Deg a m) : Deg (derivative a) (m-1) := by
  intro i hi
  rw [coeff_derivative, ha _ (by omega), zero_mul]

lemma of_mul_left [NoZeroDivisors A] (h : Deg (a*b) m) (ha : a ≠ 0) :
    Deg b (m - a.natDegree) := by
  rw [iff_natDegree]
  intro hb
  have h := h.natDegree (mul_ne_zero ha hb)
  rw [natDegree_mul ha hb] at h
  omega

variable {T : Type*} [Ring T] {p q : T[X]}

lemma neg (h : Deg p m) : Deg (-p) m := by
  intro i hi
  rw [coeff_neg, h i hi, neg_zero]

lemma sub (h : Deg p m) (h' : Deg q m) : Deg (p-q) m := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

end Deg

end

namespace SplitBundle

variable {A ι n R R' : Type} [CommRing A] [DecidableEq n] [Fintype n]
variable [CommRing R] [CommRing R']

variable (K : SplitBundle A ι n) (φ : A →+* R) (ψ : R →+* R')

lemma map_δ : (K.map φ).δ = K.δ := rfl
lemma map_S : (K.map φ).S = GeneralLinearGroup.map (mapRingHom φ) K.S := rfl
lemma map_T : (K.map φ).T = GeneralLinearGroup.map (mapRingHom φ) K.T := rfl
lemma map_Q : (K.map φ).Q = GeneralLinearGroup.map (mapRingHom φ) K.Q := rfl
lemma map_num (a) : (K.map φ).num a = (K.num a).map (mapRingHom φ) := rfl

@[simp] lemma map_map : (K.map φ).map ψ = K.map (ψ.comp φ) := by
  apply SplitBundle.ext
  · rfl
  · ext i j : 2
    exact Polynomial.map_map φ ψ _
  · ext i j : 2
    exact Polynomial.map_map φ ψ _
  · funext a
    ext i j : 1
    exact Polynomial.map_map φ ψ _
  · ext i j : 2
    exact Polynomial.map_map φ ψ _

@[simp] lemma map_id : K.map (.id A) = K := by
  apply SplitBundle.ext
  · rfl
  · ext i j : 2
    exact Polynomial.map_id
  · ext i j : 2
    exact Polynomial.map_id
  · funext a
    ext i j : 1
    exact Polynomial.map_id
  · ext i j : 2
    exact Polynomial.map_id

lemma map_transition (z : R'ˣ) :
    (K.map φ).transition ψ z = K.transition (ψ.comp φ) z := by
  have E (G : GL n A[X]) (x : R') :
      GeneralLinearGroup.map (eval₂RingHom ψ x) (GeneralLinearGroup.map (mapRingHom φ) G) =
        GeneralLinearGroup.map (eval₂RingHom (ψ.comp φ) x) G := by
    ext i j
    exact eval₂_map φ ψ x
  rw [transition, transition, map_S, map_T, map_δ, E, E]

lemma map_topNum (g : A[X]) (r : A) :
    (K.map φ).topNum (g.map φ) (φ r) = (K.topNum g r).map (mapRingHom φ) := by
  ext i j : 1
  by_cases h : i = j
  · subst j
    simp [topNum, map_num, map_δ]
  · simp [topNum, map_num, h]

variable {K} {g : A[X]} {c d : ℤ} {r : A} {κ : n → ℤ}

lemma Adapted.map (h : K.Adapted κ) (φ : A →+* R) : (K.map φ).Adapted κ := by
  intro B _ p z
  rw [map_transition]
  exact h _ _

lemma NumDeg.map (h : K.NumDeg g d r) (φ : A →+* R) :
    (K.map φ).NumDeg (g.map φ) d (φ r) where
  top i j := by rw [map_topNum]; exact (h.top i j).map φ
  base a i j := (h.base a i j).map φ

lemma QDeg.map (h : K.QDeg c) (φ : A →+* R) : (K.map φ).QDeg c where
  deg i j := (h.deg i j).map φ
  inv i j := (h.inv i j).map φ

lemma Log.map {dg : Option ι → A[X]} {M : Matrix n n A[X]} (h : K.Log g dg M)
    (φ : A →+* R) :
    (K.map φ).Log (g.map φ) (fun a => (dg a).map φ) (M.map (mapRingHom φ)) := by
  intro a i j
  simpa [map_num] using map_dvd (mapRingHom φ) (h a i j)

lemma NumDeg.num_none (h : K.NumDeg g d r) (hg : Deg g d) (i j : n) :
    Deg (K.num none i j) (d - 1 + K.δ i - K.δ j) := by
  have ht := h.top i j
  simp only [topNum, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht
  have ht' : Deg ((X : A[X]) * K.num none i j) (d + K.δ i - K.δ j) := by
    have p := ht.mono (show _ ≤ d + K.δ i - K.δ j by omega)
    suffices Deg (g * diagonal (fun i => C ((K.δ i : A) + r)) i j) (d + K.δ i - K.δ j) by
      simpa only [add_sub_cancel_right] using p.sub this
    by_cases e : i = j
    · subst j
      rw [diagonal_apply_eq]
      exact (hg.mul (Deg.C _)).mono (by omega)
    · rw [diagonal_apply_ne _ e, mul_zero]
      exact Deg.zero
  intro l hl
  simpa using ht' (l+1) (by omega)
