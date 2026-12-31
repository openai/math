module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Poisson
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import OAI.MathematicalPhysics.NewtonianGravity.Three.LiftBasic

@[expose] public section

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open MvPolynomial Poisson

/-- Offset-polynomial Hamiltonians over a Poisson base. -/
abbrev PolyHam (d : ℕ) (R : Type*) [CommSemiring R] := MvPolynomial (Axis d) R

namespace PolyHam

variable {R : Type*} [CommRing R]

/-! ## Checking Jacobi on generators -/

section

private def Jac (b : R → R → R) (x y z : R) :=
  b x (b y z) = b (b x y) z + b y (b x z)

variable (b : R → R → R)

private theorem jac_all
    (skew : ∀ x y, -b x y = b y x)
    (add : ∀ x y z, b x (y + z) = b x y + b x z)
    (mul : ∀ x y z, b x (y * z) = b x y * z + y * b x z)
    (s : Set R)
    (gen : ∀ P : R → Prop, (∀ x ∈ s, P x) →
      (∀ x y, P x → P y → P (x + y)) → (∀ x y, P x → P y → P (x * y)) → ∀ x, P x)
    (j : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, Jac b x y z) :
    ∀ x y z, Jac b x y z := by
  have neg (x y) : b x (-y) = -b x y := map_neg (AddMonoidHom.mk' (b x) (add x)) _
  have rotate (x y z) (h : Jac b x y z) : Jac b z x y := by
    unfold Jac at h ⊢
    rw [← skew, ← skew y (b z x), ← skew x z, ← skew y z, neg, neg, h]
    abel
  have extend (x y) (h : ∀ z ∈ s, Jac b x y z) : ∀ z, Jac b x y z := by
    apply gen _ h <;> unfold Jac
    · intro a c ha hc
      rw [add, add, add, add, add, ha, hc, add_add_add_comm]
    · intro a c ha hc
      simp only [mul, add, ha, hc, add_mul, mul_add]
      abel
  exact fun x y => extend x y fun z hz => rotate _ _ _ (extend y z
    (fun x' hx => rotate _ _ _ (extend z x' (j z hz x' hx) y)) x)

end

/-! ## Extending the coefficient bracket -/

section

variable {σ : Type*}

private def extend {N : Type*} [AddCommMonoid N] (f : (σ →₀ ℕ) → R →+ N) :
    MvPolynomial σ R →+ N :=
  (Finsupp.liftAddHom f).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma extend_mono {N : Type*} [AddCommMonoid N] (f : (σ →₀ ℕ) → R →+ N) (m a) :
    extend f (monomial m a) = f m a :=
  Finsupp.liftAddHom_apply_single f m a

variable [Poisson R]

private def pbSingle (m n : σ →₀ ℕ) : R →+ R →+ MvPolynomial σ R :=
  AddMonoidHom.mk'
    (fun a => (monomial (m + n)).toAddMonoidHom.comp (pbHom a))
    fun x y => AddMonoidHom.ext fun z =>
      show monomial _ (pb (x + y) z) = _ from
        (congrArg (monomial _) (add_pb x y z)).trans (map_add _ _ _)

private def pbBaseHom : MvPolynomial σ R →+ MvPolynomial σ R →+ MvPolynomial σ R :=
  extend fun m => (extend fun n => (pbSingle m n).flip).flip

/-- Coefficientwise Poisson bracket, at fixed `x`. -/
@[no_expose] def pbBase (p q : MvPolynomial σ R) := pbBaseHom p q

lemma pbBase_mono (m n : σ →₀ ℕ) (a b : R) :
    pbBase (monomial m a) (monomial n b) = monomial (m + n) (pb a b) := by
  rw [pbBase, pbBaseHom, extend_mono, AddMonoidHom.flip_apply, extend_mono]
  rfl

variable (p q r : MvPolynomial σ R)

lemma add_pbBase : pbBase (p + q) r = pbBase p r + pbBase q r :=
  (DFunLike.congr_fun (pbBaseHom.map_add p q) r).trans (AddMonoidHom.add_apply ..)

lemma pbBase_add : pbBase p (q + r) = pbBase p q + pbBase p r :=
  (pbBaseHom p).map_add q r

private lemma pbBase_skew : -pbBase p q = pbBase q p := by
  induction p using MvPolynomial.induction_on' with
  | add p r h k => rw [add_pbBase, pbBase_add, neg_add, h, k]
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add q r h k => rw [add_pbBase, pbBase_add, neg_add, h, k]
    | monomial n b => rw [pbBase_mono, pbBase_mono, ← map_neg, pb_skew, add_comm]

private lemma pbBase_self : pbBase p p = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add p q h k =>
    rw [add_pbBase, pbBase_add, pbBase_add, h, k, zero_add, add_zero, ← pbBase_skew, neg_add_cancel]
  | monomial => rw [pbBase_mono, pb_self, map_zero]

private lemma pbBase_mul : pbBase p (q * r) = pbBase p q * r + q * pbBase p r := by
  induction p using MvPolynomial.induction_on' with
  | add a b h k =>
    rw [add_pbBase, add_pbBase, add_pbBase, h, k, add_mul, mul_add, add_add_add_comm]
  | monomial =>
    induction q using MvPolynomial.induction_on' with
    | add a b h k =>
      rw [add_mul, pbBase_add, pbBase_add, h, k, add_mul, add_mul, add_add_add_comm]
    | monomial =>
      induction r using MvPolynomial.induction_on' with
      | add a b h k =>
        rw [mul_add, pbBase_add, pbBase_add, h, k, mul_add, mul_add, add_add_add_comm]
      | monomial =>
        rw [monomial_mul_monomial, pbBase_mono, pbBase_mono, pbBase_mono,
          monomial_mul_monomial, monomial_mul_monomial, pb_mul, map_add, add_assoc, add_left_comm]

private lemma pbBase_X (i : σ) : pbBase (X i) p = 0 := by
  induction p using MvPolynomial.induction_on' with
  | add a b h k => rw [pbBase_add, h, k, zero_add]
  | monomial => rw [X, pbBase_mono, one_pb, map_zero]

end

/-! ## Offset bracket -/

variable {d : ℕ}

section

variable (p q r : PolyHam d R)

/-- Offset pair contribution to the bracket. -/
def pbPair (p q : PolyHam d R) (i : Fin d) :=
  pderiv (.inl i) p * pderiv (.inr i) q - pderiv (.inr i) p * pderiv (.inl i) q

private lemma pair_skew (i) : -pbPair p q i = pbPair q p i := by
  unfold pbPair
  rw [neg_sub, mul_comm, mul_comm _ (pderiv _ q)]

private lemma pair_self (i) : pbPair p p i = 0 :=
  sub_eq_zero_of_eq (mul_comm ..)

private lemma pair_add (i) : pbPair p (q + r) i = pbPair p q i + pbPair p r i := by
  unfold pbPair
  rw [map_add, map_add, mul_add, mul_add, add_sub_add_comm]

private lemma distrib (a b c d e f g h : R) :
    a * (b * h + g * c) - d * (e * h + g * f) =
    (a * b - d * e) * h + g * (a * c - d * f) := by
  rw [mul_add, mul_add, add_sub_add_comm, sub_mul, mul_sub,
    mul_assoc, mul_assoc, mul_left_comm a g, mul_left_comm d g]

private lemma pair_mul (i) :
    pbPair p (q * r) i = pbPair p q i * r + q * pbPair p r i := by
  unfold pbPair
  rw [pderiv_mul, pderiv_mul]
  exact distrib ..

end

section

variable [Poisson R]

private def br (p q : PolyHam d R) :=
  pbBase p q + ∑ i, pbPair p q i

variable (p q r : PolyHam d R)

private lemma br_skew : -br p q = br q p := by
  unfold br
  rw [neg_add, pbBase_skew, ← Finset.sum_neg_distrib]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => pair_skew p q i)

private lemma br_self : br p p = 0 := by
  rw [br, pbBase_self, zero_add]
  exact Finset.sum_eq_zero fun i _ => pair_self p i

private lemma br_add : br p (q + r) = br p q + br p r := by
  simp only [br, pbBase_add, pair_add, Finset.sum_add_distrib]
  exact add_add_add_comm ..

private lemma br_mul : br p (q * r) = br p q * r + q * br p r := by
  simp only [br, pbBase_mul, pair_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  rw [add_add_add_comm, ← add_mul, ← mul_add]

private lemma br_C (a : R) : br (C a) p = pbBase (C a) p := by
  unfold br
  refine (add_eq_left).mpr (Finset.sum_eq_zero fun i _ => ?_)
  rw [pbPair, pderiv_C, pderiv_C, zero_mul, zero_mul, sub_self]

private lemma br_CC (a b : R) :
    br (C a : PolyHam d R) (C b) = C (pb a b) := by
  rw [br_C, C_apply, C_apply, pbBase_mono, add_zero]
  rfl

private lemma br_q (i : Fin d) : br (X (.inl i)) p = pderiv (.inr i) p := by
  rw [br, pbBase_X, zero_add]
  simp [pbPair, Pi.single_apply]

private lemma br_p (i : Fin d) : br (X (.inr i)) p = -pderiv (.inl i) p := by
  rw [br, pbBase_X, zero_add]
  simp [pbPair, Pi.single_apply, Finset.sum_neg_distrib]

private lemma br_XC (i : Axis d) (a : R) : br (X i) (C a) = 0 := by
  cases i with
  | inl i => rw [br_q, pderiv_C]
  | inr i => rw [br_p, pderiv_C, neg_zero]

private lemma br_CX (a : R) (i : Axis d) : br (C a) (X i) = 0 := by
  rw [← br_skew, br_XC, neg_zero]

private lemma br_zero : br p 0 = 0 :=
  map_zero (AddMonoidHom.mk' (br p) (br_add p))

private lemma zero_br : br 0 p = 0 := by rw [← br_skew, br_zero, neg_zero]

private lemma br_XX (i j : Axis d) : br p (br (X i) (X j)) = 0 := by
  have ho : br p 1 = 0 := by
    have h := br_mul p 1 1
    rwa [one_mul, one_mul, mul_one, left_eq_add] at h
  have h (k) : br p (pderiv k (X j)) = 0 := by
    rw [pderiv_X, Pi.single_apply]
    split
    · exact ho
    · exact br_zero p
  have hn (a) : br p (-a) = -br p a :=
    map_neg (AddMonoidHom.mk' (br p) (br_add p)) _
  cases i with
  | inl => rw [br_q, h]
  | inr => rw [br_p, hn, h, neg_zero]

private lemma XX_br (i j : Axis d) : br (br (X i) (X j)) p = 0 := by
  rw [← br_skew, br_XX, neg_zero]

private lemma br_jac : Jac br p q r := by
  refine jac_all br br_skew br_add br_mul (Set.range C ∪ Set.range X) ?_ ?_ p q r
  · exact fun P s add mul x => MvPolynomial.induction_on x
      (fun a => s _ (.inl ⟨a, rfl⟩)) add
      (fun y i h => mul y _ h (s _ (.inr ⟨i, rfl⟩)))
  · rintro _ (⟨a, rfl⟩ | ⟨i, rfl⟩) _ (⟨b, rfl⟩ | ⟨j, rfl⟩) _ (⟨c, rfl⟩ | ⟨k, rfl⟩)
    · simp only [Jac, br_CC]
      rw [jacobi, C_add]
    all_goals simp only [Jac, br_CC, br_XC, br_CX, zero_br, br_zero, XX_br, br_XX, zero_add]

@[no_expose] instance instPoisson : Poisson (PolyHam d R) where
  pb := br
  pb_add := br_add
  add_pb x y z := by rw [← br_skew, br_add, neg_add, br_skew, br_skew]
  pb_self := br_self
  pb_mul := br_mul
  jacobi := br_jac

lemma pb_def : pb p q = pbBase p q + ∑ i, pbPair p q i := by rfl

lemma pb_C_C (a b : R) : pb (C a : PolyHam d R) (C b) = C (pb a b) := br_CC ..

lemma pb_C_monomial (a : R) (m : Axis d →₀ ℕ) (b : R) :
    pb (C a) (monomial m b) = monomial m (pb a b) := by
  refine (br_C _ _).trans ?_
  rw [C_apply, pbBase_mono, zero_add]

lemma pb_q (i : Fin d) : pb (X (.inl i)) p = pderiv (.inr i) p := br_q ..

lemma pb_p (i : Fin d) : pb (X (.inr i)) p = -pderiv (.inl i) p := br_p ..

lemma pb_X_C (i : Axis d) (a : R) : pb (X i) (C a) = 0 := br_XC ..

lemma pb_C_X (a : R) (i : Axis d) : pb (C a) (X i) = 0 := br_CX ..

end

/-! ## Poisson evaluation -/

section

variable [Poisson R] {S : Type*} [CommRing S] [Poisson S]

/-- A ring homomorphism from `PolyHam` preserves brackets if it does so on generators. -/
lemma map_pb_of_generators (f : PolyHam d R →+* S)
    (cc : ∀ a b, f (pb (C a) (C b)) = pb (f (C a)) (f (C b)))
    (cx : ∀ a i, f (pb (C a) (X i)) = pb (f (C a)) (f (X i)))
    (xx : ∀ i j, f (pb (X i) (X j)) = pb (f (X i)) (f (X j)))
    (p q) : f (pb p q) = pb (f p) (f q) := by
  let P p q := f (pb p q) = pb (f p) (f q)
  have s (x y) (h : P y x) : P x y := by
    unfold P at h ⊢
    rw [← pb_skew, map_neg, h, pb_skew]
  have t (x) (c : ∀ a, P x (C a)) (v : ∀ i, P x (X i)) (y) : P x y := by
    unfold P at c v ⊢
    induction y using MvPolynomial.induction_on with
    | C a => exact c a
    | add a b h k => rw [pb_add, map_add, map_add, pb_add, h, k]
    | mul_X a i h => rw [pb_mul, map_add, map_mul, map_mul, map_mul, pb_mul, h, v]
  exact t p (fun a => s _ _ (t _ (cc a) (cx a) _))
    (fun i => s _ _ (t _ (fun a => s _ _ (cx a i)) (xx i) _)) q

lemma eval_pb (f : R →+* S) (x : Axis d → S)
    (hf : ∀ a b, f (pb a b) = pb (f a) (f b))
    (hx : ∀ a i, pb (f a) (x i) = 0)
    (hq : ∀ i j, pb (x (.inl i)) (x j) = if j = .inr i then 1 else 0)
    (hp : ∀ i j, pb (x (.inr i)) (x j) = -(if j = .inl i then 1 else 0))
    (p q : PolyHam d R) :
    eval₂Hom f x (pb p q) = pb (eval₂Hom f x p) (eval₂Hom f x q) := by
  apply map_pb_of_generators
  · intro a b
    simp only [pb_C_C, eval₂Hom_C, hf]
  · intro a i
    rw [pb_C_X, map_zero, eval₂Hom_C, eval₂Hom_X', hx]
  · intro i j
    rw [eval₂Hom_X', eval₂Hom_X']
    cases i with
    | inl => rw [pb_q, pderiv_X, Pi.single_apply, hq, apply_ite (eval₂Hom ..), map_one, map_zero]
    | inr =>
      rw [pb_p, pderiv_X, Pi.single_apply, hp, map_neg, apply_ite (eval₂Hom ..), map_one, map_zero]

lemma map_pb (f : R →+* S)
    (hf : ∀ a b, f (pb a b) = pb (f a) (f b))
    (p q : PolyHam d R) : map f (pb p q) = pb (map f p) (map f q) := by
  rw [map_eq_eval₂Hom_C_comp]
  apply eval_pb
  · simp only [RingHom.comp_apply, pb_C_C, hf, implies_true]
  · exact fun _ _ => pb_C_X ..
  · intro i j; rw [pb_q, pderiv_X, Pi.single_apply]
  · intro i j; rw [pb_p, pderiv_X, Pi.single_apply]

end

/-! ## Degree bounds -/

abbrev Index (d : ℕ) := Axis d →₀ ℕ

section

variable [Poisson R]

private lemma degree_pb_monomial (m n : Index d) (a b : R) :
    (pb (monomial m a) (monomial n b)).totalDegree ≤ m.degree + n.degree := by
  rw [pb_def, pbBase_mono]
  refine (totalDegree_add ..).trans (max_le ?_ (totalDegree_finsetSum_le fun _ _ => ?_))
  · rw [← map_add]
    exact totalDegree_monomial_le ..
  · have h (i j : Axis d) :
        (pderiv i (monomial m a) * pderiv j (monomial n b)).totalDegree ≤
          m.degree + n.degree := by
      rw [pderiv_monomial, pderiv_monomial]
      refine (totalDegree_mul ..).trans (Nat.add_le_add
        ((totalDegree_monomial_le ..).trans ?_)
        ((totalDegree_monomial_le ..).trans ?_))
      · exact Finsupp.degree_mono (tsub_le_self)
      · exact Finsupp.degree_mono (tsub_le_self)
    exact (totalDegree_sub ..).trans (max_le (h ..) (h ..))

lemma totalDegree_pb_le (x y : PolyHam d R) :
    (pb x y).totalDegree ≤ x.totalDegree + y.totalDegree := by
  conv_lhs =>
    rw [x.as_sum, y.as_sum, sum_pb]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [pb_sum]
  exact totalDegree_finsetSum_le fun n hn =>
    (degree_pb_monomial ..).trans (Nat.add_le_add (Finset.le_sup hm) (Finset.le_sup hn))

lemma totalDegree_pbNest_le {D n : ℕ} {x : Fin n → PolyHam d R}
    (h : ∀ i, (x i).totalDegree ≤ D) :
    (pbNest n x).totalDegree ≤ n * D := by
  induction n with
  | zero => rw [pbNest_zero, totalDegree_zero, zero_mul]
  | succ n ih =>
    cases n with
    | zero => exact (h 0).trans (one_mul D).ge
    | succ n =>
      rw [pbNest_succ (Nat.succ_pos _), Nat.succ_mul, add_comm _ D]
      exact (totalDegree_pb_le ..).trans (Nat.add_le_add (h _) (ih (fun i => h i.succ)))

variable [Module ℚ R]

lemma totalDegree_pbIter_le (n : ℕ) (x y : PolyHam d R) :
    (pbIter n x y).totalDegree ≤ n * x.totalDegree + y.totalDegree := by
  induction n with
  | zero => rw [pbIter_zero, zero_mul, zero_add]
  | succ n ih =>
    rw [pbIter_succ, Nat.succ_mul, add_comm (n * _), add_assoc]
    exact (totalDegree_pb_le ..).trans (Nat.add_le_add_left ih _)

lemma totalDegree_pbExp_le (n : ℕ) (x y : PolyHam d R) :
    (pbExp n x y).totalDegree ≤ n * x.totalDegree + y.totalDegree :=
  totalDegree_finsetSum_le fun _ hi =>
    (totalDegree_smul_le ..).trans ((totalDegree_pbIter_le ..).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Finset.mem_range.mp hi).le) _))

lemma totalDegree_pbTerm_le (n : ℕ) {D} {xs : List (PolyHam d R)}
    (h : ∀ x ∈ xs, x.totalDegree ≤ D) :
    (pbTerm n xs).totalDegree ≤ n * D := by
  rw [pbTerm_def]
  exact totalDegree_finsetSum_le fun _ _ =>
    (totalDegree_smul_le ..).trans (totalDegree_pbNest_le fun _ => h _ (List.get_mem ..))

lemma totalDegree_pbTrunc_le (k : ℕ) {D} {xs : List (PolyHam d R)}
    (h : ∀ x ∈ xs, x.totalDegree ≤ D) :
    (pbTrunc k xs).totalDegree ≤ k * D := by
  rw [pbTrunc_def]
  exact totalDegree_finsetSum_le fun n hn =>
    (totalDegree_pbTerm_le n h).trans
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))

end

/-! ## Normalized monomials

For total degree `r`, normalization is by `s ^ (2 - r)`; here `s` stands for
the *square root* of the action unit.
-/

/-- Exponent for normalization (twice the manuscript β). -/
def beta (r : ℕ) : ℤ := 2 - r

/-- Factor for normalization. -/
def factor (s : Rˣ) (r : ℕ) := s ^ beta r

variable (s : Rˣ)

lemma factor_zero : factor s 0 = s ^ 2 := zpow_natCast s 2
lemma factor_one : factor s 1 = s := by simp [factor, beta]
lemma factor_two : factor s 2 = 1 := by simp [factor, beta]

/-- The normalized monomial `s ^ (2 - m.degree) * a * x^m`. -/
@[no_expose] def nmono (m : Index d) : R →ₗ[R] PolyHam d R :=
  (monomial m).comp (LinearMap.mulLeft R (factor s m.degree : R))

/-- Normalized coefficient, inverting `nmono`. -/
@[no_expose] def ncoeff (m : Index d) : PolyHam d R →ₗ[R] R :=
  (LinearMap.mulLeft R ((factor s m.degree)⁻¹ : Rˣ).val).comp (lcoeff R m)

lemma nmono_def (m : Index d) (a : R) :
    nmono s m a = monomial m (↑(factor s m.degree) * a) := by rfl

lemma ncoeff_def (m : Index d) (p : PolyHam d R) :
    ncoeff s m p = ↑(factor s m.degree)⁻¹ * p.coeff m := by rfl

lemma factor_ncoeff (m : Index d) (p : PolyHam d R) :
    ↑(factor s m.degree) * ncoeff s m p = p.coeff m := by
  rw [ncoeff_def, Units.mul_inv_cancel_left]

lemma ncoeff_eq_zero (m : Index d) (p : PolyHam d R) : ncoeff s m p = 0 ↔ p.coeff m = 0 := by
  rw [ncoeff_def, Units.mul_right_eq_zero]

lemma ncoeff_ext {p q : PolyHam d R} (h : ∀ m, ncoeff s m p = ncoeff s m q) : p = q :=
  MvPolynomial.ext _ _ fun m => by rw [← factor_ncoeff s, ← factor_ncoeff s, h]

lemma as_sum_nmono (p : PolyHam d R) :
    p = ∑ m ∈ support p, nmono s m (ncoeff s m p) := by
  simp only [nmono_def, factor_ncoeff]
  exact as_sum p

lemma ncoeff_nmono (m n : Index d) (a : R) :
    ncoeff s m (nmono s n a) = if n = m then a else 0 := by
  rw [ncoeff_def, nmono_def, coeff_monomial]
  split
  · subst n; exact Units.inv_mul_cancel_left ..
  · exact mul_zero _

lemma nmono_zero (a : R) :
    nmono s (0 : Index d) a = C ((s : R) ^ 2 * a) := by
  rw [nmono_def, map_zero, factor_zero, Units.val_pow_eq_pow_val]
  rfl

lemma ncoeff_C (m : Index d) (a : R) :
    ncoeff s m (C a) = if 0 = m then (↑s⁻¹ : R) ^ 2 * a else 0 := by
  rw [ncoeff_def, coeff_C]
  split
  · subst m
    rw [map_zero, factor_zero, ← inv_pow, Units.val_pow_eq_pow_val]
  · exact mul_zero _

lemma factor_pow (r : ℕ) : ↑(factor s r) * (s : R) ^ r = (s : R) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, factor,
    ← zpow_natCast, ← zpow_add, beta, sub_add_cancel]
  exact congrArg _ (zpow_natCast s 2) |>.trans (Units.val_pow_eq_pow_val s 2)

section

variable {S : Type*} [CommRing S] (f : R →+* S)

lemma factor_map (r : ℕ) :
    factor (Units.map f.toMonoidHom s) r = Units.map f.toMonoidHom (factor s r) :=
  (map_zpow _ s _).symm

lemma map_nmono (m : Index d) (a : R) :
    map f (nmono s m a) = nmono (Units.map f.toMonoidHom s) m (f a) := by
  rw [nmono_def, nmono_def, map_monomial, map_mul, factor_map]
  rfl

lemma ncoeff_map (m : Index d) (p : PolyHam d R) :
    ncoeff (Units.map f.toMonoidHom s) m (map f p) = f (ncoeff s m p) := by
  rw [ncoeff_def, ncoeff_def, coeff_map, factor_map, ← map_inv, map_mul]
  rfl

lemma eval_nmono (z : Axis d → S) (m : Index d) (a : R) :
    eval₂Hom f (fun i => f s * z i) (nmono s m a) =
      (f s) ^ 2 * f a * ∏ i, z i ^ m i := by
  have h : (m.prod fun _ n => (f s) ^ n) = (f s) ^ m.degree :=
    Finset.prod_pow_eq_pow_sum m.support m (f s)
  rw [nmono_def]
  refine (eval₂_monomial f _).trans ?_
  simp only [mul_pow]
  rw [Finsupp.prod_mul, h, Finsupp.prod_pow, ← mul_assoc, ← map_pow, ← map_mul,
    mul_right_comm, factor_pow, map_mul, map_pow]

end

/-! ## Normalized bracket formulas -/

lemma factor_mul (r t : ℕ) :
    ↑(factor s r) * ↑(factor s t) = ↑(factor s (r + t)) * (s : R) ^ 2 := by
  rw [← Units.val_pow_eq_pow_val, ← factor_zero, ← Units.val_mul, ← Units.val_mul]
  unfold factor
  rw [← zpow_add, ← zpow_add]
  rw [show beta r + beta t = beta (r + t) + beta 0 by unfold beta; omega]

lemma factor_shift (r t u : ℕ) (h : u + 2 = r + t) :
    ↑(factor s r) * ↑(factor s t) = (factor s u : R) := by
  unfold factor
  rw [← Units.val_mul, ← zpow_add]
  rw [show beta r + beta t = beta u by unfold beta; omega]

section

variable [Poisson R]

/-- Bracket with the log unit (logarithmic derivative; no log is needed). -/
def logPb (b : R) := (↑s⁻¹ : R) * pb b s

def thin (a : R) := (s : R) ^ 2 * logPb s a

def thinPb (a b : R) := (s : R) ^ 2 * pb a b

def onCoeff (r : ℕ) (b a : R) :=
  pb b a + (beta r • logPb s b) * a

/-- Normalized coefficient of the base bracket at fixed `x`, as in CH:basebr. -/
def baseCoeff (r t : ℕ) (a b : R) :=
  thinPb s a b + (beta t • thin s a) * b - (beta r • thin s b) * a

lemma pb_factor (b : R) (r : ℕ) :
    pb b ↑(factor s r) = ↑(factor s r) * (beta r • logPb s b) :=
  pb_zpow b s _

lemma pb_single_coeff (b a : R) (r : ℕ) :
    pb b (↑(factor s r) * a) = ↑(factor s r) * onCoeff s r b a := by
  rw [pb_mul, pb_factor, mul_assoc, onCoeff, mul_add, add_comm]

lemma pb_C_nmono (b : R) (m : Index d) (a : R) :
    pb (C b) (nmono s m a) = nmono s m (onCoeff s m.degree b a) := by
  rw [nmono_def, nmono_def, pb_C_monomial, pb_single_coeff]

lemma pb_factor_factor (r t : ℕ) : pb (factor s r : R) (factor s t) = 0 := by
  rw [pb_factor, logPb, ← pb_skew, pb_factor, logPb, pb_self]
  simp only [mul_zero, smul_zero, neg_zero]

lemma pb_normal_coeff (a b : R) (r t : ℕ) :
    pb (↑(factor s r) * a) (↑(factor s t) * b) =
      ↑(factor s (r + t)) * baseCoeff s r t a b := by
  rw [mul_pb, pb_single_coeff, pb_mul, pb_factor_factor, zero_mul, zero_add,
    ← pb_skew, pb_factor, mul_neg, neg_mul, ← sub_eq_add_neg,
    ← mul_assoc, ← mul_assoc (factor s t : R), mul_comm (factor s t : R),
    mul_assoc _ _ a, ← mul_sub, factor_mul, mul_assoc]
  unfold onCoeff baseCoeff thin thinPb
  rw [mul_sub, mul_add, ← mul_assoc _ _ b, ← mul_assoc _ _ a, mul_smul_comm, mul_smul_comm]

lemma pbBase_nmono (m n : Index d) (a b : R) :
    pbBase (nmono s m a) (nmono s n b) =
      nmono s (m + n) (baseCoeff s m.degree n.degree a b) := by
  rw [nmono_def, nmono_def, pbBase_mono, pb_normal_coeff, nmono_def, map_add]

end

/-- The monomial arising in the corresponding offset cross-derivative term. -/
def cross (m n : Index d) (i j : Axis d) : Index d :=
  (m - Finsupp.single i 1) + (n - Finsupp.single j 1)

lemma degree_sub {m : Index d} {i : Axis d} (h : m i ≠ 0) :
    (m - Finsupp.single i 1).degree + 1 = m.degree := by
  have e := congrArg Finsupp.degree (Finsupp.sub_add_single_one_cancel h)
  rwa [map_add, Finsupp.degree_single] at e

lemma degree_cross {m n : Index d} {i j : Axis d} (h : m i ≠ 0) (k : n j ≠ 0) :
    (cross m n i j).degree + 2 = m.degree + n.degree := by
  rw [cross, map_add, ← degree_sub h, ← degree_sub k, add_add_add_comm]

private lemma cross_aux (u v a b : R) (i j : ℕ) :
    u * a * i * (v * b * j) = (i * j) • (u * v * (a * b)) := by
  rw [mul_mul_mul_comm, mul_mul_mul_comm u a, nsmul_eq_mul, Nat.cast_mul, mul_comm]

def offset (m n : Index d) (c : R) (i j : Axis d) :=
  (m i * n j) • nmono s (cross m n i j) c

lemma pderiv_mul_pderiv (m n : Index d) (a b : R) (i j : Axis d) :
    pderiv i (nmono s m a) * pderiv j (nmono s n b) = offset s m n (a * b) i j := by
  rw [nmono_def, nmono_def, pderiv_monomial, pderiv_monomial, monomial_mul_monomial,
    cross_aux, map_nsmul, offset]
  by_cases h : m i * n j = 0
  · rw [h, zero_smul, zero_smul]
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp h
    rw [factor_shift s _ _ _ (degree_cross h₁ h₂), nmono_def, cross]

lemma pb_nmono [Poisson R] (m n : Index d) (a b : R) :
    pb (nmono s m a) (nmono s n b) =
      nmono s (m + n) (baseCoeff s m.degree n.degree a b) +
        ∑ i, (offset s m n (a * b) (.inl i) (.inr i) -
              offset s m n (a * b) (.inr i) (.inl i)) := by
  simp only [pb_def, pbBase_nmono, pbPair, pderiv_mul_pderiv]

/-! ## Coefficient spaces

Often pure base terms have separate, weaker bounds than positive-degree
coefficients. For use both in formal algebra and in its interpretation on
germs, we record closure criteria for this kind of space.
-/

variable [Algebra ℚ R]

lemma ncoeff_smul (m : Index d) (t : ℚ) (p : PolyHam d R) :
    ncoeff s m (t • p) = t • ncoeff s m p :=
  map_rat_smul _ _ _

lemma nmono_smul (m : Index d) (t : ℚ) (a : R) :
    nmono s m (t • a) = t • nmono s m a :=
  map_rat_smul _ _ _

lemma C_smul (t : ℚ) (a : R) : (C (t • a) : PolyHam d R) = t • C a :=
  map_rat_smul _ _ _

/-- Pure constants in `P`, plus normalized monomials with coefficients
in `A` (including degree zero). No uniqueness of decomposition required. -/
@[no_expose] def space (P : Submodule ℚ R) (A : Index d → Submodule ℚ R) :
    Submodule ℚ (PolyHam d R) where
  carrier := {p | ∃ b ∈ P, ∃ f, (∀ m, ncoeff s m f ∈ A m) ∧ p = C b + f}
  zero_mem' := ⟨0, P.zero_mem, 0, fun m => by rw [map_zero]; exact (A m).zero_mem,
    by rw [map_zero, zero_add]⟩
  add_mem' := by
    rintro _ _ ⟨b, hb, f, hf, rfl⟩ ⟨c, hc, g, hg, rfl⟩
    refine ⟨_, P.add_mem hb hc, f + g, fun m => ?_, ?_⟩
    · rw [map_add]
      exact (A m).add_mem (hf m) (hg m)
    · rw [map_add, add_add_add_comm]
  smul_mem' := by
    rintro t _ ⟨b, hb, f, hf, rfl⟩
    refine ⟨_, P.smul_mem t hb, t • f, fun m => ?_, ?_⟩
    · rw [ncoeff_smul]
      exact (A m).smul_mem _ (hf m)
    · rw [C_smul, smul_add]

variable {s} {P P₁ P₂ : Submodule ℚ R} {A A₁ A₂ : Index d → Submodule ℚ R}
  {p q : PolyHam d R} {m : Index d} {a b : R}

lemma mem_space :
    p ∈ space s P A ↔ ∃ b ∈ P, ∃ f, (∀ m, ncoeff s m f ∈ A m) ∧ p = C b + f := by rfl

lemma C_mem_space (h : b ∈ P) : C b ∈ space s P A :=
  mem_space.mpr ⟨b, h, 0, fun m => by rw [map_zero]; exact (A m).zero_mem,
    (add_zero _).symm⟩

lemma normal_mem_space (h : ∀ m, ncoeff s m p ∈ A m) : p ∈ space s P A :=
  mem_space.mpr ⟨0, P.zero_mem, _, h, by rw [map_zero, zero_add]⟩

lemma nmono_mem_space (h : a ∈ A m) : nmono s m a ∈ space s P A := by
  refine normal_mem_space fun n => ?_
  rw [ncoeff_nmono]
  split
  · subst n; exact h
  · exact (A n).zero_mem

lemma space_mono (hp : P₁ ≤ P₂) (ha : ∀ i, A₁ i ≤ A₂ i) :
    space s P₁ A₁ ≤ space s P₂ A₂ := by
  intro _ h
  obtain ⟨_, hb, _, hf, e⟩ := mem_space.mp h
  exact mem_space.mpr ⟨_, hp hb, _, fun i => ha i (hf i), e⟩

lemma space_induction {mot : PolyHam d R → Prop} (h : p ∈ space s P A)
    (pure : ∀ b ∈ P, mot (C b))
    (normal : ∀ m, ∀ a ∈ A m, mot (nmono s m a))
    (add : ∀ x y, mot x → mot y → mot (x + y)) : mot p := by
  have z : mot 0 := by simpa only [C_0] using pure _ P.zero_mem
  obtain ⟨b, hb, f, hf, rfl⟩ := mem_space.mp h
  apply add _ _ (pure b hb)
  rw [as_sum_nmono s f]
  exact Finset.sum_induction _ mot add z (fun m _ => normal m _ (hf m))

lemma space_le {M : Submodule ℚ (PolyHam d R)}
    (pure : ∀ b ∈ P, C b ∈ M)
    (normal : ∀ m, ∀ a ∈ A m, nmono s m a ∈ M) :
    space s P A ≤ M :=
  fun _ h => space_induction h pure normal (fun _ _ => M.add_mem)

lemma ncoeff_mem_of_mem (h : p ∈ space s P A) (hm : m ≠ 0) :
    ncoeff s m p ∈ A m := by
  obtain ⟨_, _, _, hf, rfl⟩ := mem_space.mp h
  rw [map_add, ncoeff_C, ite_eq_right (Ne.symm hm), zero_add]
  exact hf m

lemma coeff_zero_split (h : p ∈ space s P A) :
    ∃ b ∈ P, ∃ a ∈ A 0, p.coeff 0 = b + (s : R) ^ 2 * a := by
  obtain ⟨b, hb, f, hf, rfl⟩ := mem_space.mp h
  refine ⟨b, hb, _, hf 0, ?_⟩
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_left rfl, ← factor_ncoeff s,
    map_zero, factor_zero,
    Units.val_pow_eq_pow_val]

lemma mem_space_iff :
    p ∈ space s P A ↔
      (∃ b ∈ P, ∃ a ∈ A 0, p.coeff 0 = b + (s : R) ^ 2 * a) ∧
      ∀ m ≠ 0, ncoeff s m p ∈ A m := by
  refine ⟨fun h => ⟨coeff_zero_split h, fun _ e => ncoeff_mem_of_mem h e⟩, ?_⟩
  rintro ⟨⟨b, hb, a, ha, e⟩, h⟩
  rw [as_sum_nmono s p]
  apply Submodule.sum_mem
  intro m _
  by_cases hm : m = 0
  · subst m
    rw [nmono_def, factor_ncoeff, e, ← C_apply, C_add, ← nmono_zero]
    exact Submodule.add_mem _ (C_mem_space hb) (nmono_mem_space ha)
  · exact nmono_mem_space (h m hm)

lemma mem_space_saturated
    (hs : ∀ a ∈ A 0, (s : R) ^ 2 * a ∈ P) :
    p ∈ space s P A ↔
      p.coeff 0 ∈ P ∧ ∀ m ≠ 0, ncoeff s m p ∈ A m := by
  rw [mem_space_iff]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun ⟨_, hb, _, ha, e⟩ => e.symm ▸ P.add_mem hb (hs _ ha),
    fun h => ⟨_, h, _, (A 0).zero_mem, by rw [mul_zero, add_zero]⟩⟩

variable [Poisson R]

def Opposite (i j : Axis d) : Prop :=
  ∃ k, (i = .inl k ∧ j = .inr k) ∨ (i = .inr k ∧ j = .inl k)

/-- Closure criterion for brackets between three coefficient spaces. -/
structure BracketRule (s : Rˣ)
    (P₁ : Submodule ℚ R) (A₁ : Index d → Submodule ℚ R)
    (P₂ : Submodule ℚ R) (A₂ : Index d → Submodule ℚ R)
    (P : Submodule ℚ R) (A : Index d → Submodule ℚ R) : Prop where
  pure_pb : ∀ {a b}, a ∈ P₁ → b ∈ P₂ → pb a b ∈ P
  left : ∀ {m a b}, a ∈ P₁ → b ∈ A₂ m → onCoeff s m.degree a b ∈ A m
  right : ∀ {m a b}, a ∈ A₁ m → b ∈ P₂ → onCoeff s m.degree b a ∈ A m
  base : ∀ {m n a b}, a ∈ A₁ m → b ∈ A₂ n → baseCoeff s m.degree n.degree a b ∈ A (m + n)
  mul : ∀ {m n a b}, a ∈ A₁ m → b ∈ A₂ n →
    ∀ {i j}, Opposite i j → m i ≠ 0 → n j ≠ 0 → a * b ∈ A (cross m n i j)

lemma pb_nmono_mem {n : Index d} {M : Submodule ℚ (PolyHam d R)}
    (base : nmono s (m + n) (baseCoeff s m.degree n.degree a b) ∈ M)
    (mul : ∀ {i j}, Opposite i j → m i ≠ 0 → n j ≠ 0 →
      nmono s (cross m n i j) (a * b) ∈ M) :
    pb (nmono s m a) (nmono s n b) ∈ M := by
  have h {i j} (e : Opposite i j) : offset s m n (a * b) i j ∈ M := by
    by_cases h : m i * n j = 0
    · rw [offset, h, zero_smul]
      exact M.zero_mem
    · exact nsmul_mem (mul e (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)) _
  rw [pb_nmono]
  exact M.add_mem base (M.sum_mem fun i _ =>
    M.sub_mem (h ⟨i, .inl ⟨rfl, rfl⟩⟩) (h ⟨i, .inr ⟨rfl, rfl⟩⟩))

lemma pb_space_mem {M : Submodule ℚ (PolyHam d R)} (hq : q ∈ space s P A)
    (pure : ∀ b ∈ P, pb p (C b) ∈ M)
    (normal : ∀ m, ∀ a ∈ A m, pb p (nmono s m a) ∈ M) :
    pb p q ∈ M :=
  space_induction (mot := fun q => pb p q ∈ M) hq pure normal fun _ _ h k => by
    rw [pb_add]
    exact M.add_mem h k

theorem BracketRule.pb_mem (h : BracketRule s P₁ A₁ P₂ A₂ P A)
    (hp : p ∈ space s P₁ A₁) (hq : q ∈ space s P₂ A₂) :
    pb p q ∈ space s P A := by
  refine space_induction (mot := fun p => pb p q ∈ space s P A) hp ?_ ?_ ?_
  · intro a ha
    apply pb_space_mem hq
    · intro b hb
      rw [pb_C_C]
      exact C_mem_space (h.pure_pb ha hb)
    · intro m b hb
      rw [pb_C_nmono]
      exact nmono_mem_space (h.left ha hb)
  · intro m a ha
    apply pb_space_mem hq
    · intro b hb
      rw [← pb_skew, pb_C_nmono]
      exact Submodule.neg_mem _ (nmono_mem_space (h.right ha hb))
    · intro n b hb
      exact pb_nmono_mem (nmono_mem_space (h.base ha hb))
        (fun e hx hy => nmono_mem_space (h.mul ha hb e hx hy))
  · intro x y hx hy
    rw [add_pb]
    exact Submodule.add_mem _ hx hy

end PolyHam
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Shape Hamiltonians

Normalized polynomial Hamiltonian `Shape.ham`, with evaluation and mapping lemmas.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open PolyHam

namespace Shape

variable {d : ℕ}

def index : Shape d → Index d
  | .ct => 0
  | .lin a => Finsupp.single a 1
  | .quad a => Finsupp.single a 2
  | .cubic a => Finsupp.single a 3
  | .mix a b => Finsupp.single a 1 + Finsupp.single b 1

lemma degree_index (g : Shape d) : g.index.degree = g.degree := by
  cases g <;> simp [index, degree]

def coeff : Shape d → ℚ
  | .ct | .lin _ => 1
  | .quad _ => 1 / 2
  | .cubic _ => 1 / 3
  | .mix a b => if a.pair = b.pair then 0 else 1

variable {R K : Type*} [CommRing R] [Algebra ℚ R]
  [CommRing K] [Algebra ℚ K]

/-- `s² t H(x/s)` -/
def ham (g : Shape d) (s : Rˣ) (t : R) : PolyHam d R :=
  nmono s g.index (g.coeff • t)

lemma map_ham (f : R →+* K) (g : Shape d) (s : Rˣ) (t : R) :
    MvPolynomial.map f (g.ham s t) = g.ham (Units.map f.toMonoidHom s) (f t) := by
  rw [ham, ham, map_nmono, map_rat_smul]

lemma ham_zero (g : Shape d) (s : Rˣ) : g.ham s 0 = 0 := by
  rw [ham, smul_zero, map_zero]

lemma ham_neg (g : Shape d) (s : Rˣ) (t : R) : g.ham s (-t) = -g.ham s t := by
  rw [ham, ham, smul_neg, map_neg]

lemma ham_smul (g : Shape d) (s : Rˣ) (q : ℚ) (t : R) :
    g.ham s (q • t) = q • g.ham s t := by
  rw [ham, ham, smul_comm, nmono_smul]

lemma H_eq (g : Shape d) (z : Pairs d K) :
    g.H z = g.coeff • ∏ i, z i ^ g.index i := by
  have h (a : Axis d) (n : ℕ) : (∏ i, z i ^ Finsupp.single a n i) = z a ^ n := by
    rw [← Finsupp.prod_pow, Finsupp.prod_single_index]
    exact pow_zero _
  cases g with
  | ct => simp [H, index, coeff]
  | lin => rw [H, index, coeff, h, one_smul, pow_one]
  | quad | cubic => rw [H, index, coeff, h]
  | mix =>
    simp only [H, index, coeff, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, h, pow_one]
    split
    · exact (zero_smul ..).symm
    · exact (one_smul ..).symm

lemma eval_ham (f : R →+* K) (g : Shape d) (s : Rˣ) (t : R) (z : Pairs d K) :
    MvPolynomial.eval₂Hom f (fun i => f s * z i) (g.ham s t) = (f s) ^ 2 * f t * g.H z := by
  rw [ham, eval_nmono, map_rat_smul, H_eq, mul_smul_comm, smul_mul_assoc, mul_smul_comm]

end Shape
end OAI.MathematicalPhysics.NewtonianGravity.Three
