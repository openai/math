module

public import OAI.NumberTheory.BSD.AG.Jet.MatDefs
import OAI.NumberTheory.RankCircuits.Place.Basic
import OAI.NumberTheory.RankCircuits.EC.Extend

public section
noncomputable section

namespace OAI.NumberTheory.BSD
open RankCircuits RankCircuits.EC ShaFiniteness Matrix

section Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma det_mem_subring (S : Subring K) {A : Matrix ι ι K} (h : ∀ i j, A i j ∈ S) :
    A.det ∈ S := by
  let B : Matrix ι ι S := .of fun i j => ⟨A i j, h i j⟩
  change (S.subtype.mapMatrix B).det ∈ S
  rw [← S.subtype.map_det]
  exact B.det.prop

lemma adjugate_mem_subring (S : Subring K) {A : Matrix ι ι K} (h : ∀ i j, A i j ∈ S)
    (i j : ι) : A.adjugate i j ∈ S := by
  let B : Matrix ι ι S := .of fun i j => ⟨A i j, h i j⟩
  change (S.subtype.mapMatrix B).adjugate i j ∈ S
  rw [← S.subtype.map_adjugate]
  exact (B.adjugate i j).prop

lemma nonsing_inv_mem_subring (S : Subring K) {A : Matrix ι ι K} (h : ∀ i j, A i j ∈ S)
    (hd : A.det⁻¹ ∈ S) (i j : ι) : A⁻¹ i j ∈ S := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact mul_mem hd (adjugate_mem_subring S h i j)

lemma nonsing_inv_mem (F : Amb) {A : Matrix ι ι ℂ} (h : ∀ i j, A i j ∈ F)
    (i j : ι) : A⁻¹ i j ∈ F :=
  nonsing_inv_mem_subring F.toSubring h (F.inv_mem (det_mem_subring F.toSubring h)) i j

lemma nonsing_inv_bound {p : Nat.Primes} (e : ℂ ≃+* Cp p) {A : Matrix ι ι ℂ}
    (h : ∀ i j, ‖e (A i j)‖ ≤ 1) (hd : ‖e A.det‖ = 1) (i j : ι) :
    ‖e (A⁻¹ i j)‖ ≤ 1 :=
  nonsing_inv_mem_subring ((cpInt p).toSubring.comap e.toRingHom) (A := A) h
    (show ‖e A.det⁻¹‖ ≤ 1 by simp [hd]) i j

end Matrix

namespace AG

@[expose]
def jetRows (E : Geo) (n : ℕ) (F : Amb) (P : Pt) (p : Nat.Primes) {d : ℕ}
    (hd : d ≤ n) : Matrix (Fin d) (Fin n) ℂ :=
  (jetMat E n F P p).submatrix (Fin.castLE hd) id

variable [JetMatAPI] {E : Geo} {F G : Amb} [NumberField F] [NumberField G] {P : Pt}
variable (hP : P ∈ Defined E F)
include hP

lemma det_jetMat (n : ℕ) {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    ‖e (jetMat E n F P p).det‖ = 1 := by
  rcases Decidable.eq_or_ne n 0 with rfl | hn
  · simp
  · have : NeZero n := ⟨hn⟩
    exact (jetMat_spec hP n p).det e

lemma det_jetMat_ne (n : ℕ) (p : Nat.Primes) : (jetMat E n F P p).det ≠ 0 := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp p))
  exact fun h => by simpa [h] using det_jetMat hP n e

lemma isUnit_det_jetMat (n : ℕ) (p : Nat.Primes) : IsUnit (jetMat E n F P p).det :=
  (det_jetMat_ne hP n p).isUnit

lemma jetMat_mem (n : ℕ) (p : Nat.Primes) (i j : Fin n) : jetMat E n F P p i j ∈ F := by
  have : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne'⟩
  exact (jetMat_spec hP n p).mem i j

lemma jetMat_fin (n : ℕ) (p : Nat.Primes) {q : Nat.Primes} (e : ℂ ≃+* Cp q)
    (i j : Fin n) : ‖e (jetMat E n F P p i j)‖ ≤ 1 := by
  have : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne'⟩
  exact (jetMat_spec hP n p).fin q e i j

lemma inv_jetMat_mem (n : ℕ) (p : Nat.Primes) (i j : Fin n) :
    (jetMat E n F P p)⁻¹ i j ∈ F :=
  nonsing_inv_mem F (jetMat_mem hP n p) i j

lemma inv_jetMat_fin (n : ℕ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    (i j : Fin n) : ‖e ((jetMat E n F P p)⁻¹ i j)‖ ≤ 1 :=
  nonsing_inv_bound e (jetMat_fin hP n p e) (det_jetMat hP n e) i j

/-- Lower-triangular transition. -/
lemma jetMat_flag (hQ : P ∈ Defined E G) (n : ℕ) (p q : Nat.Primes)
    {i j : Fin n} (hij : i < j) :
    (jetMat E n F P p * (jetMat E n G P q)⁻¹) i j = 0 := by
  have : NeZero n := ⟨(Nat.zero_le _ |>.trans_lt i.isLt).ne'⟩
  let x := fun k => (jetMat E n G P q)⁻¹ k j
  refine ((jetMat_spec hP n p).flag j.isLt x).mpr ?_ i hij
  refine ((jetMat_spec hQ n q).flag j.isLt x).mp ?_
  intro k hk
  change (jetMat E n G P q * (jetMat E n G P q)⁻¹) k j = 0
  rw [mul_nonsing_inv _ (isUnit_det_jetMat hQ n q),
    one_apply_ne (ne_of_lt (show k < j from hk))]

/-- Right inverse at the chosen prime. -/
@[expose]
def jetCols (E : Geo) (n : ℕ) (F : Amb) (P : Pt) (p : Nat.Primes) {d : ℕ}
    (hd : d ≤ n) : Matrix (Fin n) (Fin d) ℂ :=
  (jetMat E n F P p)⁻¹.submatrix id (Fin.castLE hd)

lemma jetRows_mul_jetCols (n : ℕ) (p : Nat.Primes) {d : ℕ} (hd : d ≤ n) :
    jetRows E n F P p hd * jetCols E n F P p hd = 1 := by
  ext i j
  change (jetMat E n F P p * (jetMat E n F P p)⁻¹) (Fin.castLE hd i) (Fin.castLE hd j) = _
  rw [mul_nonsing_inv _ (isUnit_det_jetMat hP n p)]
  simp [one_apply]

open Finset

/-- Prefix-projection error formula, as omitted rows sum. -/
lemma sub_mul_jetRows (n : ℕ) (p : Nat.Primes) {d : ℕ} (hd : d ≤ n)
    {ι : Type*} (A : Matrix ι (Fin n) ℂ) (i : ι) (j : Fin n) :
    (A - (A * jetCols E n F P p hd) * jetRows E n F P p hd) i j =
      ∑ k : Fin n with d ≤ k.val,
        (A * (jetMat E n F P p)⁻¹) i k * jetMat E n F P p k j := by
  let J := jetMat E n F P p
  let f (k : Fin n) := (A * J⁻¹) i k * J k j
  have h₁ : ∑ k, f k = A i j := by
    change ((A * J⁻¹) * J) i j = _
    rw [Matrix.mul_assoc, nonsing_inv_mul J (isUnit_det_jetMat hP n p), Matrix.mul_one]
  have h₂ : ∑ k : Fin d, f (Fin.castLE hd k) =
      ∑ k : Fin n with ¬d ≤ k.val, f k := by
    apply sum_bij (fun k _ => Fin.castLE hd k)
    · simp
    · intro k _ l _ h
      exact Fin.ext (congrArg (@Fin.val n) h)
    · intro k hk
      rw [mem_filter, not_le] at hk
      exact ⟨⟨_, hk.2⟩, mem_univ _, rfl⟩
    · intros; rfl
  change A i j - ∑ k : Fin d, f (Fin.castLE hd k) = ∑ k : Fin n with d ≤ k.val, f k
  rw [h₂, ← h₁, sub_eq_iff_eq_add, sum_filter_add_sum_filter_not]

/-- Factoring across depth, field and reference prime. -/
lemma jetRows_factor (hQ : P ∈ Defined E G) (n : ℕ) (p q : Nat.Primes)
    {d d' : ℕ} (hl : d ≤ d') (hr : d' ≤ n) :
    (jetRows E n F P p (hl.trans hr) * jetCols E n G P q hr) *
        jetRows E n G P q hr = jetRows E n F P p (hl.trans hr) := by
  symm
  rw [← sub_eq_zero]
  ext i j
  rw [sub_mul_jetRows hQ]
  apply sum_eq_zero
  intro k hk
  exact mul_eq_zero_of_left
    (jetMat_flag hP hQ n p q (i := Fin.castLE (hl.trans hr) i)
      (i.isLt.trans_le (hl.trans (mem_filter.mp hk).2))) _

lemma jetRows_mem (n : ℕ) (p : Nat.Primes) {d : ℕ} (hd : d ≤ n)
    (i : Fin d) (j : Fin n) : jetRows E n F P p hd i j ∈ F :=
  jetMat_mem hP n p _ _

lemma jetCols_mem (n : ℕ) (p : Nat.Primes) {d : ℕ} (hd : d ≤ n)
    (i : Fin n) (j : Fin d) : jetCols E n F P p hd i j ∈ F :=
  inv_jetMat_mem hP n p _ _

lemma jetRows_fin (n : ℕ) (p : Nat.Primes) {q : Nat.Primes} (e : ℂ ≃+* Cp q)
    {d : ℕ} (hd : d ≤ n) (i : Fin d) (j : Fin n) :
    ‖e (jetRows E n F P p hd i j)‖ ≤ 1 :=
  jetMat_fin hP n p e _ _

lemma jetCols_fin (n : ℕ) {p : Nat.Primes} (e : ℂ ≃+* Cp p)
    {d : ℕ} (hd : d ≤ n) (i : Fin n) (j : Fin d) :
    ‖e (jetCols E n F P p hd i j)‖ ≤ 1 :=
  inv_jetMat_fin hP n e _ _

end AG

end OAI.NumberTheory.BSD
