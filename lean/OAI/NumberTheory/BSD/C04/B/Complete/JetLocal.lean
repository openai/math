module

public import OAI.NumberTheory.BSD.C04.B.Complete.JetRows
public import OAI.NumberTheory.RankCircuits.EC.Disk

public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open RankCircuits RankCircuits.EC ShaFiniteness

class JetLocalAPI : Prop where
  /-- Joint integral right inverse for prefixes at points with distinct reduction;
  total depth strictly less than width. -/
  split {E : Geo} {p : Nat.Primes} (good : E.Good p) (e : ℂ ≃+* Cp p)
      {ι : Type} [Fintype ι] {F : Amb} [NumberField F] (P : ι → Pt)
      (hP : ∀ i, P i ∈ Defined E F)
      (sep : Pairwise fun i j => E.rho (.fin e) (P i - P j) = 1)
      (n : ℕ) (d : ι → ℕ) (hd : ∀ i, d i ≤ n) (hs : ∑ i, d i < n) :
    ∃ B : ∀ i, Matrix (Fin n) (Fin (d i)) ℂ, ∀ i,
      jetRows E n F (P i) p (hd i) * B i = 1 ∧
      (∀ j, i ≠ j → jetRows E n F (P i) p (hd i) * B j = 0) ∧
      (∀ k l, B i k l ∈ F) ∧
      ∀ k l, ‖e (B i k l)‖ ≤ 1

  /-- Contact estimate for the transition matrix. -/
  contact {E : Geo} {p : Nat.Primes} (good : E.Good p) (e : ℂ ≃+* Cp p)
      {F G : Amb} [NumberField F] [NumberField G]
      {P Q : Pt} (hP : P ∈ Defined E F) (hQ : Q ∈ Defined E G)
      (n : ℕ) (i j : Fin n) :
    ‖e ((jetMat E n F P p * (jetMat E n G Q p)⁻¹) i j)‖ ≤
      E.rho (.fin e) (P - Q) ^ (j.val - i.val)

  /-- Interpolation for an equidistant tuple.
  Modulo precision `b` (norm at least radius to total depth),
  at cost factor `a` (norm at most radius to requested depth). -/
  interp {E : Geo} {p : Nat.Primes} (good : E.Good p) (e : ℂ ≃+* Cp p)
      {F : Amb} [NumberField F] {m : ℕ} {P : Pt} (hP : P ∈ Defined E F)
      (Q : Fin m → Pt) (hQ : ∀ i, Q i ∈ Defined E F)
      {r : ℝ} (hr : 0 < r) (hr' : r < 1)
      (sep : ∀ i, E.rho (.fin e) (P - Q i) = r)
      (sep' : Pairwise fun i j => E.rho (.fin e) (Q i - Q j) = r)
      (n : ℕ) {z d : ℕ} (hz : z ≤ n) (hd : d ≤ n)
      {a b : ℂ} (ma : a ∈ F) (ha : ‖e a‖ ≤ r^z)
      (mb : b ∈ F) (hb : r^(m*d) ≤ ‖e b‖) :
    ∃ A : Fin m → Matrix (Fin z) (Fin d) ℂ,
      (∀ i j k, A i j k ∈ F) ∧ (∀ i j k, ‖e (A i j k)‖ ≤ 1) ∧
      ∀ j k, ‖e ((a • jetRows E n F P p hz -
        ∑ i, A i * jetRows E n F (Q i) p hd) j k)‖ ≤ ‖e b‖

theorem jetRows_contact [JetMatAPI] [JetLocalAPI]
    {E : Geo} {p : Nat.Primes} (good : E.Good p) (e : ℂ ≃+* Cp p)
    {F G : Amb} [NumberField F] [NumberField G]
    {P Q : Pt} (hP : P ∈ Defined E F) (hQ : Q ∈ Defined E G)
    (n : ℕ) {d D : ℕ} (hd : d ≤ n) (hD : D ≤ n)
    (i : Fin d) (j : Fin n) :
    ‖e ((jetRows E n F P p hd -
        (jetRows E n F P p hd * jetCols E n G Q p hD) *
          jetRows E n G Q p hD) i j)‖ ≤
      E.rho (.fin e) (P - Q) ^ (D+1-d) := by
  rw [sub_mul_jetRows hQ, map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (pow_nonneg (E.rho_nonneg ..) _)
  intro k hk
  obtain ⟨_, hk⟩ := Finset.mem_filter.mp hk
  rw [map_mul, norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (jetMat_fin hQ n p e _ _)).trans ?_
  refine (JetLocalAPI.contact good e hP hQ n (Fin.castLE hd i) k).trans ?_
  apply pow_le_pow_of_le_one (E.rho_nonneg ..) (E.rho_le_one ..)
  simpa using (show D+1-d ≤ k.val-i.val by omega)

end OAI.NumberTheory.BSD.AG
