module

import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen

/-!
# Linear algebra for the screen

`scan n A`: truncated coefficient action of a matrix of one-variable series.
Includes the local reexpansion lemma for paired arcs, the paired-factorization
rank bound, and a column mixing lemma.
-/

open PowerSeries
open scoped Kronecker

variable {I J K R S : Type} [CommRing R] [CommRing S]

/-- Matrix of multiplication by `A` on coefficients through degree `n-1`. -/
def scan (n : ℕ) (A : Matrix I J R⟦X⟧) : Matrix (Fin n × I) (Fin n × J) R :=
  .of fun i j => coeff i.1 (A i.2 j.2 * X ^ (j.1:ℕ))

variable {n : ℕ}

theorem scan_apply (A : Matrix I J R⟦X⟧) (i : Fin n × I) (j : Fin n × J) :
    scan n A i j = coeff i.1 (A i.2 j.2 * X ^ (j.1:ℕ)) :=
  rfl

theorem scan_coeff (A : Matrix I J R⟦X⟧) (i : Fin n × I) (j : Fin n × J) :
    scan n A i j =
      if (j.1:ℕ) ≤ i.1 then coeff ((i.1:ℕ)-j.1) (A i.2 j.2) else 0 :=
  coeff_mul_X_pow' ..

private theorem coeff_conv (f g : R⟦X⟧) (i : Fin n) :
    coeff i (f*g) = ∑ j : Fin n, coeff i (f*X^(j:ℕ)) * coeff j g := by
  rw [Fin.sum_univ_eq_sum_range (fun j => coeff i (f*X^j) * coeff j g)]
  rw [mul_comm f g, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mul_X_pow', ite_mul, zero_mul, ← Finset.sum_filter]
  have hi : {j ∈ Finset.range n | j ≤ (i:ℕ)} = Finset.range ((i:ℕ)+1) := by
    ext j; simp; omega
  rw [hi]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem scan_mul [Fintype J] (n : ℕ) (A : Matrix I J R⟦X⟧) (B : Matrix J K R⟦X⟧) :
    scan n (A * B) = scan n A * scan n B := by
  ext i k
  simp only [scan_apply, Matrix.mul_apply, Finset.sum_mul, mul_assoc, map_sum]
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun _ _ => coeff_conv _ _ i.1

theorem scan_C (n : ℕ) (A : Matrix I J R) :
    scan n (A.map C) = 1 ⊗ₖ A := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [scan_apply, coeff_C_mul, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem scan_one [DecidableEq I] (n : ℕ) : scan n (1 : Matrix I I R⟦X⟧) = 1 := by
  have h := scan_C n (1 : Matrix I I R)
  rwa [Matrix.map_one C (map_zero _) (map_one _), Matrix.one_kronecker_one] at h

theorem isUnit_scan [Fintype I] [DecidableEq I] (n : ℕ)
    {A : Matrix I I R⟦X⟧} (h : IsUnit A) : IsUnit (scan n A) := by
  obtain ⟨U,rfl⟩ := h
  refine ⟨⟨scan n (↑U), scan n (↑U⁻¹), ?_, ?_⟩,rfl⟩
  · rw [← scan_mul, U.mul_inv, scan_one]
  · rw [← scan_mul, U.inv_mul, scan_one]

theorem scan_map (n : ℕ) (f : R →+* S) (A : Matrix I J R⟦X⟧) :
    scan n (A.map (map f)) = (scan n A).map f := by
  ext i j; simp [scan_coeff, coeff_map, apply_ite f]

theorem diag_probe [DecidableEq I] (b : Fin n → R) :
    Matrix.diagonal b ⊗ₖ (1 : Matrix I I R) =
      Matrix.diagonal (fun i => b i.1) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]; simp

theorem scale_cancel [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]
    {a b : R} (h : b * a = 1) (n : ℕ) (A : Matrix I J R⟦X⟧) :
    (Matrix.diagonal (fun i : Fin n => b ^ (i:ℕ)) ⊗ₖ 1) *
      scan n (A.map (rescale a)) *
      (Matrix.diagonal (fun i : Fin n => a ^ (i:ℕ)) ⊗ₖ 1) =
    scan n A := by
  ext i j
  rw [diag_probe, diag_probe, Matrix.mul_diagonal, Matrix.diagonal_mul, scan_coeff, scan_coeff]
  split
  · rename_i hi
    rw [Matrix.map_apply, coeff_rescale, ← mul_assoc, mul_right_comm,
      mul_assoc (b ^ _), ← pow_add, Nat.sub_add_cancel hi,
      ← mul_pow, h, one_pow, one_mul]
  · simp

section Slide

/-- Reexpansion on polynomial coefficients. -/
def slide (n : ℕ) (π : R) : Matrix (Fin n) (Fin n) R :=
  .of fun i j => j.val.choose i.val * π^(j.val-i.val)

theorem slide_map (f : R →+* S) (π : R) :
    (slide n π).map f = slide n (f π) := by
  ext; simp [slide]

private theorem coeff_slide (π : R) (i j : ℕ) :
    coeff i ((X + C π)^j) = j.choose i * π^(j-i) := by
  rw [← Polynomial.coe_X, ← Polynomial.coe_C, ← Polynomial.coe_add,
    ← Polynomial.coe_pow, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow,
    mul_comm]

private theorem nil_shift {π : R} {m : ℕ} (h : π^m = 0) :
    HasSubst (X + C π : R⟦X⟧) := by
  change IsNilpotent (constantCoeff _)
  simpa using show IsNilpotent π from ⟨m,h⟩

private theorem coeff_shift {π : R} {m : ℕ} (h : π^m = 0) (f : R⟦X⟧)
    (i : Fin n) (hi : (i:ℕ)+m ≤ n) :
    coeff i (subst (X + C π : R⟦X⟧) f) =
      ∑ j, slide n π i j * coeff j.val f := by
  rw [coeff_subst' (nil_shift h)]
  simp only [smul_eq_mul, coeff_slide]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range n)]
  · rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range]
    by_contra! hn
    exact hj (by beta_reduce; rw [pow_eq_zero_of_le (by omega) h, mul_zero, mul_zero])

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private theorem shifted_scan {π : R} {m : ℕ} (h : π^m = 0)
    (A B : Matrix I J R⟦X⟧)
    (hAB : ∀ i j, subst (X + C π : R⟦X⟧) (A i j) = B i j)
    (i : Fin n × I) (j : Fin n × J) (hi : (i.1:ℕ)+m ≤ n) :
    ((slide n π ⊗ₖ (1 : Matrix I I R)) * scan n A) i j =
      (scan n B * (slide n π ⊗ₖ (1 : Matrix J J R))) i j := by
  rcases i with ⟨i,x⟩
  rcases j with ⟨j,y⟩
  simp [Matrix.mul_apply,Fintype.sum_prod_type, Matrix.one_apply,scan_apply]
  rw [← coeff_shift h _ i hi, subst_mul (nil_shift h), hAB,
    subst_pow (nil_shift h), subst_X (nil_shift h), coeff_conv _ _ i]
  simp [coeff_slide, slide]

omit [Fintype I] in
theorem map_slide (π : R) (f : R →+* S) :
    (slide n π ⊗ₖ (1 : Matrix I I R)).map f = slide n (f π) ⊗ₖ 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [slide,Matrix.one_apply,apply_ite f]

open IsLocalRing

/-- If series matrices match on a translated arc, probe translation intertwines
their coefficient acts to high precision at all early rows. -/
theorem reexpand [IsLocalRing R] (π : R) (A B : Matrix I J R⟦X⟧)
    (hAB : ∀ {T : Type} [CommRing T] [IsLocalRing T] (f g : R⟦X⟧ →+* T),
      f.comp C = g.comp C → f X = g X + g (C π) →
      f X ∈ maximalIdeal T → g X ∈ maximalIdeal T → A.map f = B.map g)
    (i : Fin n × I) (j : Fin n × J) {m : ℕ} (hi : (i.1:ℕ)+m ≤ n) :
    π^m ∣ ((slide n π ⊗ₖ (1 : Matrix I I R)) * scan n A) i j -
      (scan n B * (slide n π ⊗ₖ (1 : Matrix J J R))) i j := by
  let Q := R ⧸ Ideal.span {π^m}
  let q : R →+* Q := Ideal.Quotient.mk _
  have hz (x : R) : q x = 0 ↔ π^m ∣ x :=
    Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hπ : (q π)^m = 0 := by rw [← map_pow]; exact (hz _).2 dvd_rfl
  rw [← hz, map_sub, sub_eq_zero]
  cases subsingleton_or_nontrivial Q
  · exact Subsingleton.elim _ _
  rw [q.map_matrix_mul, q.map_matrix_mul, map_slide, map_slide, ← scan_map, ← scan_map]
  refine shifted_scan hπ _ _ ?_ i j hi
  have : IsLocalRing Q := .of_surjective' q Ideal.Quotient.mk_surjective
  let g : R⟦X⟧ →+* Q⟦X⟧ := map q
  let f : R⟦X⟧ →+* Q⟦X⟧ := (substAlgHom (nil_shift hπ)).toRingHom.comp g
  have hf : f X = X + C (q π) := by
    rw [show f X = substAlgHom (nil_shift hπ) (map q X) by rfl,
      map_X, substAlgHom_X]
  have hx : X ∈ maximalIdeal Q⟦X⟧ := by
    intro h; simpa using h.map constantCoeff
  have hfg : A.map f = B.map g := by
    refine hAB f g ?_ ?_ ?_ ?_
    · ext1 r
      change substAlgHom (nil_shift hπ) (map q (C r)) = map q (C r)
      rw [map_C, coe_substAlgHom, subst_C]
      rfl
    · rw [hf]; simp [g]
    · rw [hf]
      exact add_mem hx (IsNilpotent.not_isUnit ((show IsNilpotent (q π) from ⟨m,hπ⟩).map C))
    · simpa [g] using hx
  intro a b
  rw [← coe_substAlgHom (nil_shift hπ)]
  exact congrArg (fun M => M a b) hfg

end Slide

/-- A common rectangular factorization. Intended source and target transfers
`V`, `W` and multipliers `L` (source), `M` (target). -/
def PairFactor [Fintype I] (H : Type) [Fintype H] (V W L M : Matrix I I R) : Prop :=
  ∃ (A B : Matrix I H R) (Q P : Matrix H I R),
    A * Q = L * V ∧ A * P = V ∧ B * Q = W ∧ B * P = M * W

variable {H : Type} [Fintype H] [Fintype I]

theorem PairFactor.scanned (n : ℕ) {V W L M : Matrix I I R⟦X⟧}
    (h : PairFactor H V W L M) :
    PairFactor (Fin n × H) (scan n V) (scan n W) (scan n L) (scan n M) := by
  obtain ⟨A,B,Q,P,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨scan n A, scan n B, scan n Q, scan n P,
      by rw [← scan_mul, h₁, scan_mul], by rw [← scan_mul,h₂],
      by rw [← scan_mul,h₃], by rw [← scan_mul,h₄,scan_mul]⟩

variable {F : Type} [Field F] [DecidableEq I] {V W L M : Matrix I I F}

/-- Rank bound obtained by eliminating through `V`. -/
theorem PairFactor.rank_le (h : PairFactor H V W L M) (hv : IsUnit V) :
    Fintype.card I + (W * V⁻¹ - M * (W * V⁻¹) * L).rank ≤ Fintype.card H := by
  obtain ⟨A,B,Q,P,h₁,h₂,h₃,h₄⟩ := h
  have hi := V.mul_nonsing_inv (V.isUnit_iff_isUnit_det.mp hv)
  let E := Q * V⁻¹ - P * V⁻¹ * L
  have ha : A * E = 0 := by
    simp only [E, Matrix.mul_sub, ← Matrix.mul_assoc, h₁, h₂]
    rw [Matrix.mul_assoc, hi, Matrix.mul_one, Matrix.one_mul, sub_self]
  have hb : B * E = W * V⁻¹ - M * (W * V⁻¹) * L := by
    simp only [E, Matrix.mul_sub, ← Matrix.mul_assoc, h₃, h₄]
  apply le_trans _ (Matrix.rank_add_rank_le_card_of_mul_eq_zero ha)
  rw [← hb]
  refine Nat.add_le_add ?_ (B.rank_mul_le_right _)
  rw [← V.rank_of_isUnit hv, ← h₂]
  exact A.rank_mul_le_left P

/-- Projected rank bound with cut-down multipliers. -/
theorem PairFactor.rank_cut (h : PairFactor H V W L M) (hv : IsUnit V)
    (X Y : Matrix I I F) (hl : X * (X * L) = L * X) (hm : (Y * M) * Y = Y * M) :
    let Z := Y * (W * V⁻¹) * X
    Fintype.card I + (Z - (Y * M) * Z * (X * L)).rank ≤ Fintype.card H := by
  dsimp only
  set U := W * V⁻¹
  have eq : Y * U * X - (Y*M) * (Y*U*X) * (X*L) = Y * (U - M * U * L) * X := by
    rw [mul_sub, sub_mul, ← mul_assoc (Y*M), ← mul_assoc (Y*M), hm,
      mul_assoc _ X, hl]
    simp only [mul_assoc]
  rw [eq]
  exact (Nat.add_le_add_left ((Matrix.rank_mul_le_left _ _).trans
    (Matrix.rank_mul_le_right _ _)) _).trans (h.rank_le hv)

theorem cut_corner (B : Matrix I I R) (p : I → Prop) [DecidablePred p]
    (hb : ∀ i j, ¬ (p i ↔ p j) → B i j = 0) :
    let D : Matrix I I R := Matrix.diagonal fun i => if p i then 1 else 0
    D * (D * B) = B * D ∧ (D * B) * D = D * B := by
  dsimp only
  constructor <;> ext i j <;>
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] <;>
    split <;> split <;> simp <;> rw [hb i j (by simp_all)]

/-- Simultaneous column mixing over a sufficiently large field. -/
theorem simultaneous [Finite K] [Finite F] [Fintype J]
    (A : K → Matrix I J F)
    (ha : ∀ z, Submodule.span F (Set.range (A z).col) = ⊤)
    (hk : Nat.card K < Nat.card F) :
    ∃ M : Matrix J I F, ∀ z, IsUnit (A z * M) := by
  let : Fintype K := Fintype.ofFinite _
  let T (z : K) := (A z).mulVecLin
  have step (m : ℕ) (hm : m ≤ Fintype.card I) :
      ∃ v : Fin m → J → F, ∀ z, LinearIndependent F (T z ∘ v) := by
    induction m with
    | zero => exact ⟨0,fun _ => linearIndependent_empty_type⟩
    | succ m ih =>
      obtain ⟨v,hv⟩ := ih (by omega)
      let E z := Submodule.span F (Set.range (T z ∘ v))
      let p z := (E z).comap (T z)
      have hp (z) : p z ≠ ⊤ := by
        intro h
        have he : E z = ⊤ := by
          apply top_unique
          rw [← ha z, ← Matrix.range_mulVecLin]
          rintro _ ⟨x,rfl⟩
          exact show x ∈ p z from h ▸ Submodule.mem_top
        have hd : Module.finrank F (E z) = Fintype.card (Fin m) :=
          finrank_span_eq_card (hv z)
        rw [he, finrank_top, Module.finrank_pi, Fintype.card_fin] at hd
        omega
      obtain ⟨x,hx⟩ : ∃ x, ∀ z, x ∉ p z := by
        simpa [Set.ssubset_univ_iff, Set.iUnion_eq_univ_iff] using
          Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ p hp
            (by rw [ENat.card_eq_coe_natCard, Finset.card_univ, ← Nat.card_eq_fintype_card]
                exact_mod_cast hk)
      refine ⟨Fin.cons x v, fun z => ?_⟩
      rw [Fin.comp_cons,linearIndependent_finCons]
      exact ⟨hv z,hx z⟩
  obtain ⟨v,hv⟩ := step _ le_rfl
  let e := Fintype.equivFin I
  refine ⟨.of fun j i => v (e i) j, fun z => Matrix.linearIndependent_cols_iff_isUnit.mp ?_⟩
  exact (hv z).comp e e.injective

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Blackboard.Screen
