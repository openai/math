module
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Picard–Fuchs by operator counting

Suppose qF² = 1 with q polynomial in the spatial variables and the
series parameter. Applying a linear functional that kills all spatial
derivatives to each coefficient of F gives a scalar series. In characteristic
zero, `recurrence` gives a nontrivial linear differential equation for
that series with polynomial coefficients.

The proof uses multivariate integration by parts to descend a linear
dependence. We implement the dual argument by adjoining differentiations
and extending a linearly independent family.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Series

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

section Counting

variable {I : Type} (K) (x : I → R)

private inductive Low : ℕ → R → Prop
| const (c : K) : Low 0 (algebraMap K R c)
| var (i : I) : Low 1 (x i)
| add {n a b} : Low n a → Low n b → Low n (a+b)
| mul {n a m b} : Low n a → Low m b → Low (n+m) (a*b)
| mono {n m a} : Low n a → n ≤ m → Low m a


variable {K x}

private lemma Low.exists_bound {y} (h : y ∈ Algebra.adjoin K (Set.range x)) : ∃ n, Low K x n y := by
  induction h using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact ⟨_, .var i⟩
  | algebraMap r => exact ⟨_, .const _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨n, ha⟩ := ha
    obtain ⟨m, hb⟩ := hb
    exact ⟨_, (ha.mono (le_max_left _ _)).add (hb.mono (le_max_right _ _))⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨n, ha⟩ := ha
    obtain ⟨m, hb⟩ := hb
    exact ⟨_, ha.mul hb⟩

private lemma Low.diff (D : Derivation K R R) (hD : ∀ i, Low K x 1 (D (x i)))
    {n a} (ha : Low K x n a) : Low K x n (D a) := by
  induction ha with
  | const => rw [Derivation.map_algebraMap, ← map_zero (algebraMap K R)]; exact .const _
  | var => exact hD _
  | add _ _ u v => rw [map_add]; exact .add u v
  | mul a b u v =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact .add (a.mul v) ((b.mul u).mono (add_comm _ _).le)
  | mono _ h u => exact u.mono h

open MvPolynomial

private lemma Low.repr {n a} (ha : Low K x n a) :
    ∃ P : MvPolynomial I K, P.totalDegree ≤ n ∧ aeval x P = a := by
  induction ha with
  | const c => exact ⟨C c, by simp, by simp⟩
  | var i => exact ⟨X i, by simp, by simp⟩
  | add _ _ u v =>
    obtain ⟨P,hP,rfl⟩ := u
    obtain ⟨Q,hQ,rfl⟩ := v
    exact ⟨_, (totalDegree_add ..).trans (max_le hP hQ), map_add ..⟩
  | mul _ _ u v =>
    obtain ⟨P,hP,rfl⟩ := u
    obtain ⟨Q,hQ,rfl⟩ := v
    exact ⟨_, (totalDegree_mul ..).trans (Nat.add_le_add hP hQ), map_mul ..⟩
  | mono _ h u =>
    obtain ⟨P,hP,rfl⟩ := u
    exact ⟨P,hP.trans h,rfl⟩

private lemma dim_bound (K I : Type) [Field K] [Fintype I] (m : ℕ) :
    Module.finrank K (restrictDegree I K m) ≤ (m+1) ^ Fintype.card I := by
  classical
  let e (b : I → Fin (m+1)) : I →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => b i
  let φ := LinearMap.pi fun b => (lcoeff K (e b)).comp (restrictDegree I K m).subtype
  have hi : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨P,hP⟩ h
    ext t
    change P.coeff t = 0
    by_contra hn
    have := (mem_restrictDegree ..).mp hP _ (mem_support_iff.mpr hn)
    let b : I → Fin (m+1) := fun i => ⟨t i, Nat.lt_succ_of_le (this i)⟩
    have hb : e b = t := by ext; simp [e, b]
    apply hn
    rw [← hb]
    exact congrFun h b
  simpa [Module.finrank_pi, Fintype.card_fun] using LinearMap.finrank_le_finrank_of_injective hi

private lemma Low.pow {n a} (ha : Low K x n a) (k : ℕ) : Low K x (n*k) (a^k) := by
  induction k with
  | zero => simpa using (Low.const (x:=x) (1:K))
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul ha

private structure Filtration (K : Type) [Field K] [Algebra K R] (x : I → R)
    (D : I → Derivation K R R) (F : R) where
  cost : ℕ → R → Prop
  init : cost 0 F
  mono {n m a} : cost n a → n ≤ m → cost m a
  mult (i) {n a} : cost n a → cost (n+1) (x i * a)
  diff (i) {n a} : cost n a → cost (n+1) (D i a)
  covers (m : ℕ) {p} : p ∈ Algebra.adjoin K (Set.range x) →
    ∃ n, cost n (F^(2*m+1)*p)
  size : ℕ
  bound [Fintype I] {J : Type} [Fintype J] {v : J → R} {n} : (∀ j, cost n (v j)) →
    LinearIndependent K v → Fintype.card J ≤ (size*n+1)^Fintype.card I

private lemma logdiff [CharZero K] (D : Derivation K R R) {F q : R} (h : q*F^2=1) :
    D F = algebraMap K R (-2⁻¹) * D q * F^3 := by
  have h' := congrArg D h
  rw [D.leibniz, sq, D.leibniz, D.map_one_eq_zero] at h'
  simp only [smul_eq_mul] at h'
  have hc : algebraMap K R (-2⁻¹) * 2 = -1 := by
    simpa only [map_mul, map_ofNat, map_neg, map_one] using congrArg (algebraMap K R) (show (-2⁻¹:K)*2=-1 by simp)
  linear_combination
    -algebraMap K R (-2⁻¹) * F * h' +
      D F * (q * F^2) * hc - D F * h

private theorem hasFiltration [CharZero K] [DecidableEq I] (D : I → Derivation K R R)
    (dx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    {F q : R} (hq : q ∈ Algebra.adjoin K (Set.range x)) (h : q*F^2=1) :
    Nonempty (Filtration K x D F) := by
  have lowD (i j) : Low K x 1 (D i (x j)) := by
    rw [dx]
    simpa [apply_ite] using
      (Low.const (x:=x) (if i = j then (1:K) else 0)).mono (Nat.zero_le 1)
  obtain ⟨d, lowq⟩ := Low.exists_bound hq
  have fac (n : ℕ) : F^(2*(n+1)+1) * q = F^(2*n+1) := by
    linear_combination F^(2*n+1) * h
  refine ⟨{
    cost := fun n y => ∃ z, Low K x ((d+1)*n) z ∧ F^(2*n+1)*z = y
    init := ⟨_, by rw [mul_zero]; exact .const 1, by simp⟩
    mono := ?_
    mult := ?_
    diff := ?_
    covers := ?_
    size := d+1
    bound := ?_
  }⟩
  · intro n m a ha hnm
    induction hnm with
    | refl => exact ha
    | step _ ih =>
      obtain ⟨z,hz,rfl⟩ := ih
      exact ⟨_, (lowq.mul hz).mono (by rw [Nat.mul_succ]; omega),
        by rw [← mul_assoc, fac]⟩
  · rintro i n a ⟨z,hz,rfl⟩
    refine ⟨_, (lowq.mul (hz.mul (.var i))).mono (by rw [Nat.mul_succ]; omega), ?_⟩
    rw [← mul_assoc, fac, ← mul_assoc, mul_comm]
  · rintro i n a ⟨z,hz,rfl⟩
    refine ⟨_, .add ((lowq.mul (hz.diff _ (lowD i))).mono (by rw [Nat.mul_succ]; omega))
      ((((Low.const ((2*n+1:ℕ) : K)).mul (.const (-2⁻¹))).mul
        ((lowq.diff _ (lowD i)).mul hz)).mono (by rw [Nat.mul_succ]; omega)), ?_⟩
    rw [Derivation.leibniz, Derivation.leibniz_pow, logdiff _ h,
      Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul, map_natCast]
    linear_combination D i z * fac n
  · intro m p hp
    obtain ⟨k, lowp⟩ := Low.exists_bound hp
    refine ⟨m+k, _, ((lowq.pow k).mul lowp).mono (by rw [mul_add, add_mul _ _ k]; omega), ?_⟩
    rw [show 2*(m+k)+1 = (2*m+1)+2*k by omega, pow_add, pow_mul, mul_assoc,
      ← mul_assoc _ (q ^ k), ← mul_pow, mul_comm (F^2), h, one_pow, one_mul]
  · intro _ J _ v n hv hli
    let B := restrictDegree I K ((d+1)*n)
    let φ := (LinearMap.mulLeft K (F^(2*n+1))).comp
      ((aeval x).toLinearMap.comp B.subtype)
    have this (j) : ∃ p, φ p = v j := by
      obtain ⟨z,hz,hv⟩ := hv j
      obtain ⟨p,hp,rfl⟩ := hz.repr
      exact ⟨⟨p, restrictTotalDegree_le_restrictDegree I K _
        ((mem_restrictTotalDegree ..).mpr hp)⟩, hv⟩
    choose P hP using this
    have hPli : LinearIndependent K P := .of_comp φ (by
      rwa [show φ ∘ P = v from funext hP])
    exact le_trans hPli.fintype_card_le_finrank (dim_bound K I _)

end Counting

variable {M : Type} [AddCommGroup M] [Module K M] {ℓ : R →ₗ[K] M}

-- IBP one coordinate at a time.
private lemma parts (D : Derivation K R R) (ann : ∀ y, ℓ (D y) = 0)
    {x z : R} (dx : D x = 1) (dz : D z = 0)
    (y : R) {k j : ℕ} (h : k ≤ j) :
    ℓ (z*x^k*D^[j] y) =
      if k = j then ((-1:K)^k * k.factorial) • ℓ (z*y) else 0 := by
  induction j generalizing k with
  | zero => have := Nat.eq_zero_of_le_zero h; subst k; simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hh := ann (z*x^k*D^[j] y)
    rw [D.leibniz, map_add, smul_eq_mul] at hh
    rw [eq_neg_of_add_eq_zero_left hh, D.leibniz, dz]
    cases k with
    | zero => simp
    | succ k =>
      rw [show (D^[j] y) • (z • D (x^(k+1)) + x^(k+1) • (0:R))
            = ((k+1:ℕ):K) • (z*x^k*D^[j] y) by
          rw [D.leibniz_pow, dx]
          simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
          ring,
        map_smul, ih (Nat.le_of_succ_le_succ h)]
      simp only [Nat.succ.injEq]
      split
      · rw [← mul_smul, ← neg_smul, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        congr 1
        ring
      · simp

variable {I J : Type} {D : I → Derivation K R R}
variable [Fintype J]

-- `s`: coordinates to probe.
private def Probes (ℓ : R →ₗ[K] M) (D : I → Derivation K R R)
    (s : Finset I) (v : J → R) : Prop :=
  ∀ c : J → K, (∀ z, (∀ i ∉ s, D i z = 0) → ∑ j, c j • ℓ (z * v j) = 0) →
    ∀ j, c j = 0

variable {s : Finset I} {v : J → R}

private lemma Probes.li (h : Probes ℓ D s v) : LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  apply h
  intro z _
  simpa only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, mul_zero, map_zero]
    using congrArg (fun t => ℓ (z * t)) hc

private lemma Probes.insert [DecidableEq I] [CharZero K]
    (h : Probes ℓ D s v) {i : I} (hi : i ∉ s)
    (ann : ∀ y, ℓ (D i y) = 0) {x : R} (dx : ∀ j, D j x = if j = i then 1 else 0)
    (n : ℕ) :
    Probes ℓ D (insert i s) (fun p : Fin n × J => (D i)^[p.1] (v p.2)) := by
  intro c hc
  rintro ⟨k, j⟩
  revert j
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    apply h
    intro z dz
    have hh := hc (z * x^k.val) (fun r hr => by
      simp only [Finset.mem_insert, not_or] at hr
      simp [Derivation.leibniz, dz r hr.2, Derivation.leibniz_pow, dx, hr.1])
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k] at hh
    · let C := (-1:K)^k.val * k.val.factorial
      have hC : C ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (Nat.cast_ne_zero.mpr k.val.factorial_pos.ne')
      refine ((smul_eq_zero (r := C)).mp ?_).resolve_left hC
      rw [Finset.smul_sum, ← hh]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [parts _ ann (by simp [dx]) (dz i hi) _ le_rfl, _root_.ite_eq_left rfl]
      exact smul_comm _ _ _
    · intro b _ hb
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases lt_or_gt_of_ne hb with hbk | hbk
      · rw [ih b hbk, zero_smul]
      · rw [parts _ ann (by simp [dx]) (dz i hi) _ (show k.val ≤ b.val from hbk.le),
          _root_.ite_eq_right (fun e => hb (Fin.ext e.symm)), smul_zero]
    · simp

private lemma Filtration.idiff {x : I → R} {F} (φ : Filtration K x D F) (i : I) (k : ℕ)
    {n a} (ha : φ.cost n a) : φ.cost (n+k) ((D i)^[k] a) := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact φ.diff i ih

private lemma Filtration.mult_pow {x : I → R} {F} (φ : Filtration K x D F) (i : I) (k : ℕ)
    {n a} (ha : φ.cost n a) : φ.cost (n+k) (x i ^ k * a) := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [pow_succ', mul_assoc]; exact φ.mult i ih

private theorem Filtration.count [Fintype I] [DecidableEq I] [CharZero K]
    {x : I → R} {F : R} (φ : Filtration K x D F)
    (dx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (probe : Probes ℓ D ∅ v)
    (a n : ℕ) (hn : 0 < n) (cost : ∀ j, φ.cost (a*n) (v j))
    (s : Finset I) (ann : ∀ i ∈ s, ∀ y, ℓ (D i y) = 0) :
    Fintype.card J * n ^ s.card ≤ (φ.size * (s.card+a) + 1) ^ Fintype.card I * n ^ Fintype.card I := by
  have aux : ∃ L : Type, ∃ _ : Fintype L, ∃ w : L → R,
      Probes ℓ D s w ∧ (∀ j, φ.cost ((s.card+a)*n) (w j)) ∧
      Fintype.card L = Fintype.card J * n ^ s.card := by
    induction s using Finset.induction_on with
    | empty => exact ⟨_, inferInstance, v, probe, by simpa, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨L, _, w, hp, hc, he⟩ := ih (fun j hj => ann j (Finset.mem_insert_of_mem hj))
      refine ⟨_, inferInstance, _,
        hp.insert hi (ann i (by simp)) (fun _ => dx _ i) n, ?_, ?_⟩
      · rintro ⟨k,j⟩
        refine φ.mono (φ.idiff _ _ (hc j)) ?_
        rw [Finset.card_insert_of_notMem hi]
        exact (Nat.add_le_add_left k.isLt.le _).trans_eq (by ring)
      · rw [Fintype.card_prod, Fintype.card_fin, he, Finset.card_insert_of_notMem hi,
          pow_succ, mul_comm n, mul_assoc]
  obtain ⟨L, _, w, hp, hc, he⟩ := aux
  rw [← he, ← mul_pow]
  refine (φ.bound hc hp.li).trans (Nat.pow_le_pow_left ?_ _)
  rw [Nat.succ_mul, mul_assoc]; omega

private theorem equation [Fintype I] [DecidableEq I] [CharZero K] {x : I → R} {F : R}
    (φ : Filtration K x D F)
    (dx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (t : I) (ann : ∀ i, i ≠ t → ∀ y, ℓ (D i y) = 0) :
    ∃ n, ∃ c : Fin n → Fin n → K, c ≠ 0 ∧
      ∑ j, ∑ k, c j k • ℓ (x t ^ j.val * (D t)^[k] F) = 0 := by
  let d := Fintype.card I
  let m := φ.size * (d+1)
  let n := (m+1)^d+1
  by_contra! h
  let v (p : Fin n × Fin n) := x t ^ p.1.val * (D t)^[p.2] F
  have probe : Probes ℓ D ∅ v := by
    intro c hc
    have h0 : (fun j k => c (j,k)) = 0 := by
      by_contra he
      apply h n _ he
      simpa [Fintype.sum_prod_type] using hc 1 (by simp)
    exact fun p => congrFun (congrFun h0 p.1) p.2
  have cost (p) : φ.cost (2*n) (v p) :=
    φ.mono (φ.mult_pow t _ (φ.idiff _ _ φ.init)) (by omega)
  have hn : 0 < n := Nat.succ_pos _
  have bound := φ.count dx probe 2 n hn cost (Finset.univ.erase t)
    (fun i hi => ann i (Finset.mem_erase.mp hi).1)
  have hcard : (Finset.univ.erase t).card + 1 = d :=
    (Finset.card_erase_add_one (Finset.mem_univ t)).trans Finset.card_univ
  rw [Fintype.card_prod, Fintype.card_fin, mul_assoc, ← pow_succ', show _ + 2 = d+1 from
    congrArg (fun c => c+1) hcard, hcard] at bound
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right bound (pow_pos hn d))

/-- Finite codimension of the total sum of derivative images (or any
larger subspace) under a principal-open hypothesis. -/
public theorem finite_quotient [Fintype I] [DecidableEq I] [CharZero K]
    (x : I → R) (D : I → Derivation K R R)
    (dx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (ℓ : R →ₗ[K] M) (surj : Function.Surjective ℓ)
    (ann : ∀ i y, ℓ (D i y) = 0)
    {q F : R} (hq : q ∈ Algebra.adjoin K (Set.range x)) (h : q*F^2=1)
    (covers : ∀ y : R, ∃ m : ℕ, ∃ p ∈ Algebra.adjoin K (Set.range x), F^(2*m+1)*p=y) :
    Module.Finite K M := by
  obtain ⟨φ⟩ := hasFiltration D dx hq h
  let J := Module.Free.ChooseBasisIndex K M
  let b : Module.Basis J K M := Module.Free.chooseBasis K M
  suffices Finite J from Module.Finite.of_basis b
  by_contra! hinf
  let d := Fintype.card I
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq J ((φ.size*(d+1)+1)^d+1)
  choose v hv using fun j : s => surj (b j.1)
  have hp : Probes ℓ D ∅ v := by
    intro c hc
    exact Fintype.linearIndependent_iff.mp
      (b.linearIndependent.comp _ Subtype.val_injective)
      c (by simpa [hv,Function.comp_apply] using hc 1 (by simp))
  have costs (y) : ∃ n, φ.cost n y := by
    obtain ⟨m,p,hp,rfl⟩ := covers y
    exact φ.covers _ hp
  choose r hr using fun j => costs (v j)
  let n := Finset.univ.sup r + 1
  have cost (j) : φ.cost (1*n) (v j) := by
    rw [one_mul]
    exact φ.mono (hr j) (Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ j)))
  have bound := φ.count dx hp 1 n (Nat.succ_pos _) cost Finset.univ (fun i _ => ann i)
  rw [Fintype.card_coe, hs, Finset.card_univ] at bound
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right bound (pow_pos (Nat.succ_pos _) d))

open PowerSeries

noncomputable section

variable {S : Type} [CommRing S] [Algebra K S]

private def extend (f : R →ₗ[K] S) : R⟦X⟧ →ₗ[K] S⟦X⟧ where
  toFun y := mk fun n => f (coeff n y)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

private theorem coeff_extend (f : R →ₗ[K] S) (y n) :
    coeff n (extend f y) = f (coeff n y) := coeff_mk n (fun k => f (coeff k y))

private def prolong (δ : Derivation K R R) : Derivation K R⟦X⟧ R⟦X⟧ where
  __ := extend δ.toLinearMap
  map_one_eq_zero' := by
    ext n
    simp [coeff_extend, coeff_one, apply_ite]
  leibniz' y z := by
    ext n
    simp only [smul_eq_mul, coeff_extend, coeff_mul, map_sum, map_add,
      Derivation.coeFn_coe, Derivation.leibniz, Finset.sum_add_distrib]
    congr 1
    conv_rhs => rw [← Finset.Nat.sum_antidiagonal_swap]
    rfl

private theorem coeff_prolong (δ : Derivation K R R) (y n) :
    coeff n (prolong δ y) = δ (coeff n y) := coeff_extend δ.toLinearMap y n

private lemma extend_iterate (f : R →ₗ[K] S) (y : R⟦X⟧) (k : ℕ) :
    extend f ((derivative (R := R))^[k] y) = (derivative (R := S))^[k] (extend f y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    ext n
    rw [coeff_extend, coeff_derivative, coeff_derivative, coeff_extend]
    simp only [← Nat.cast_add_one, ← nsmul_eq_mul', map_nsmul]

/-- A volume series arising from the inverse square root of a polynomial
family satisfies a nontrivial linear differential equation.

`f` plays the role of multiplying by the coordinate volume form
and then pairing the de Rham class against a linear functional.
-/
public theorem recurrence [Fintype I] [DecidableEq I] [CharZero K]
    (x : I → R) (D : I → Derivation K R R)
    (dx : ∀ i j, D i (x j) = if i = j then 1 else 0)
    (f : R →ₗ[K] K) (ann : ∀ i y, f (D i y) = 0)
    {q F : R⟦X⟧} (hq : q ∈ Algebra.adjoin K (insert X (Set.range (fun i => C (x i)))))
    (h : q*F^2=1) (G : K⟦X⟧) (hG : ∀ n, coeff n G = f (coeff n F)) :
    ∃ n, ∃ c : Fin n → Fin n → K, c ≠ 0 ∧
      ∑ j, ∑ k, c j k • X^j.val * (derivative (R := K))^[k] G = 0 := by
  let x' : Option I → R⟦X⟧ := fun i => i.elim X (fun j => C (x j))
  let D' : Option I → Derivation K R⟦X⟧ R⟦X⟧ :=
    fun i => i.elim ((derivative (R := R)).restrictScalars K) (fun j => prolong (D j))
  have dx' (i j) : D' i (x' j) = if i = j then 1 else 0 := by
    cases i with
    | none => cases j <;> simp [D', x']
    | some i =>
      cases j <;> ext <;>
        simp [D', x', coeff_prolong, coeff_one, coeff_C, coeff_X, apply_ite, dx]
      split_ifs <;> first | rfl | intros; contradiction
  have hq' : q ∈ Algebra.adjoin K (Set.range x') := by
    refine Algebra.adjoin_mono ?_ hq
    rintro _ (rfl | ⟨i,rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some i, rfl⟩
  have ann' (i) (hi : i ≠ none) (y) : extend f (D' i y) = 0 := by
    cases i
    · contradiction
    ext
    simp [D', coeff_extend, coeff_prolong, ann]
  obtain ⟨φ⟩ := hasFiltration D' dx' hq' h
  obtain ⟨n,c,hc,he⟩ := equation φ dx' none ann'
  refine ⟨n,c,hc,?_⟩
  rw [← he, show G = extend f F by ext; rw [coeff_extend, hG]]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, ← extend_iterate]
  congr 1
  change _ = extend f (X ^ j.val * (derivative (R := R))^[k] F)
  ext
  rw [coeff_X_pow_mul', coeff_extend, coeff_extend, coeff_X_pow_mul', apply_ite f, map_zero]

end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Root.Series
