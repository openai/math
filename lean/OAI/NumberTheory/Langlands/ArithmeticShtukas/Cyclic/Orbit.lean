module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Cycles
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Coordinate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.GroupBasic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Minor
import Mathlib.Algebra.Ring.Fin

/-!
# Orbit products and characteristic polynomials
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

/-! Relating exterior characters to characteristic polynomials. -/

section Character

variable {n : ℕ} {E R S : Type} [CommRing R] [CommRing S]

lemma char_coeff (M : Sq n R) (r : ℕ) (hr : r ≤ n) :
    M.charpoly.coeff (n - r) = (-1) ^ r * (compound r M).trace := by
  have h := M.charpoly_coeff_eq_sum_minors r (by simpa using hr)
  rw [Fintype.card_fin] at h
  rw [h]
  apply congrArg ((-1) ^ r * ·)
  symm
  unfold Matrix.trace
  refine Finset.sum_bij (fun I _ => I.val) (fun I _ => by simp [I.property])
    (fun _ _ _ _ e => Subtype.ext e)
    (fun s hs => ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩) ?_
  intro I _
  exact Matrix.det_submatrix_equiv_self (I.val.orderIsoOfFin I.property).toEquiv
    (M.submatrix (Subtype.val : I.val → Fin n) Subtype.val)

lemma trace_top (M : Sq n R) : (compound n M).trace = M.det := by
  have h := char_coeff M n le_rfl
  rw [Nat.sub_self] at h
  rw [M.det_eq_sign_charpoly_coeff, h, Fintype.card_fin, ← mul_assoc, ← mul_pow]
  simp

/-- Determinant on units. -/
def detUnit : InvMat n R →* Rˣ :=
  Units.map Matrix.detMonoidHom

variable (θ : Equiv.Perm E) (σ : E)

lemma exteriorTrace_top (x : D n E R) :
    exteriorTrace θ σ n x = (detUnit (around θ x σ)).val :=
  trace_top _

lemma map_exteriorTrace (f : R →+* S) (r) (x : D n E R) :
    f (exteriorTrace θ σ r x) = exteriorTrace θ σ r (mapD f x) := by
  unfold exteriorTrace
  rw [around_mapD, mapInvMat_val, ← map_compound]
  exact map_sum _ _ _

lemma exteriorTrace_twist (r) (g x : D n E R) :
    exteriorTrace θ σ r (twist θ g x) = exteriorTrace θ σ r x := by
  unfold exteriorTrace
  rw [around_twist, Units.val_mul, Units.val_mul, compound_mul, compound_mul,
    Matrix.trace_mul_cycle, ← compound_mul, Units.inv_mul, compound_one, Matrix.one_mul]

lemma Coordinate.eval_exteriorTrace (O : Coordinate n E) (θ : Equiv.Perm E) (σ : E)
    [Algebra ℂ R] (r) (y : D n E R) :
    O.eval y (exteriorTrace θ σ r O.x) = exteriorTrace θ σ r y :=
  (map_exteriorTrace θ σ (O.eval y).toRingHom r _).trans
    (congrArg (exteriorTrace θ σ r) (O.eval_x y))

lemma Coordinate.invariant_exteriorTrace (O : Coordinate n E) (θ : Equiv.Perm E) (σ : E) (r) :
    O.Invariant θ (exteriorTrace θ σ r O.x) :=
  fun g y => by rw [O.eval_exteriorTrace, O.eval_exteriorTrace, exteriorTrace_twist]

end Character

/-! Krylov matrix and companion form. -/

section Krylov

open Polynomial

variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (M : Sq n R)

lemma cayley_rec :
    M ^ n = -∑ i : Fin n, M.charpoly.coeff i • M ^ i.val := by
  nontriviality R
  have hd : M.charpoly.natDegree = n := by
    rw [M.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have ht : M.charpoly.coeff n = 1 := by
    simpa only [hd] using M.charpoly_monic.coeff_natDegree
  have h := M.aeval_self_charpoly
  rw [aeval_eq_sum_range, hd, Finset.sum_range_succ, ht, one_smul,
    ← Fin.sum_univ_eq_sum_range, add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

variable [NeZero n]

/-- Basis candidate by applying powers to the first standard basis vector. -/
def krylov : Sq n R := Matrix.of fun i j => (M ^ j.val) i 0

/-- Companion matrix of the characteristic polynomial. -/
def companion : Sq n R := Matrix.of fun i j =>
  if h : j.val + 1 < n then if i = ⟨j.val + 1, h⟩ then 1 else 0
  else -M.charpoly.coeff i

lemma map_krylov (f : R →+* S) :
    (krylov M).map f = krylov (M.map f) :=
  Matrix.ext fun i j => Matrix.ext_iff.mpr (map_pow f.mapMatrix M j.val) i 0

lemma mul_krylov :
    M * krylov M = krylov M * companion M := by
  ext i j
  calc
    _ = (M ^ (j.val + 1)) i 0 := by rw [pow_succ']; rfl
    _ = _ := by
      rw [Matrix.mul_apply]
      by_cases h : j.val + 1 < n
      · simp [companion, h, krylov]
      · have hj : j.val + 1 = n := by omega
        rw [hj, cayley_rec]
        simp [Matrix.sum_apply, companion, h, krylov, mul_comm]

lemma companion_det [IsDomain R] (h : (krylov M).det ≠ 0) :
    (companion M).det = M.det := by
  apply mul_left_cancel₀ h
  rw [← Matrix.det_mul, ← mul_krylov, Matrix.det_mul, mul_comm]

open scoped Fin.CommRing in
lemma exists_cyclic : ∃ P : InvMat n R, krylov P.val = 1 := by
  let T (k : Fin n) : Sq n R := Matrix.of fun i j => if i = j + k then 1 else 0
  have h0 : T 0 = 1 := by ext; simp [T, Matrix.one_apply]
  have hmul (k l) : T k * T l = T (l + k) := by
    ext
    simp [Matrix.mul_apply, T, add_assoc]
  have hpow (i : ℕ) : T 1 ^ i = T i := by
    induction i with
    | zero => simp [h0]
    | succ i ih => rw [pow_succ', ih, hmul, Nat.cast_succ]
  refine ⟨⟨T 1, T (-1), by rw [hmul, neg_add_cancel, h0], by rw [hmul, add_neg_cancel, h0]⟩, ?_⟩
  change krylov (T 1) = 1
  ext i j
  change (T 1 ^ j.val) i 0 = _
  rw [hpow]
  simp [T, Matrix.one_apply]

end Krylov

/-! Normal form concentrating orbit products on a single arrow per orbit. -/

section Spike

open Equiv Function

variable {E : Type} (θ : Perm E)

/-- A chosen anchor in each orbit. -/
def anchor (θ : Perm E) (σ : E) : E :=
  (Quotient.mk (Perm.SameCycle.setoid θ) σ).out

lemma anchor_same (σ : E) : θ.SameCycle (anchor θ σ) σ :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Perm.SameCycle.setoid θ) σ))

lemma anchor_eq {σ τ} (h : θ.SameCycle σ τ) : anchor θ σ = anchor θ τ :=
  congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid θ) h)

lemma anchor_step (σ : E) : anchor θ (θ σ) = anchor θ σ :=
  anchor_eq θ (by simp [Perm.SameCycle.rfl])

lemma anchor_anchor (σ : E) : anchor θ (anchor θ σ) = anchor θ σ :=
  anchor_eq θ (anchor_same θ σ)

lemma anchor_pow (σ : E) (i : ℕ) : anchor θ ((θ ^ i) σ) = anchor θ σ := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', Perm.mul_apply, anchor_step, ih]

variable {G : Type} [Group G]

/-- Tuple of arrows concentrated immediately before each anchor. -/
def spikes (θ : Perm E) (c : E → G) (σ : E) : G := by
  classical
  exact if θ σ = anchor θ σ then c (θ σ) else 1

lemma spikes_def [DecidableEq E] (c : E → G) (σ : E) :
    spikes θ c σ = if θ σ = anchor θ σ then c (θ σ) else 1 := by
  by_cases h : θ σ = anchor θ σ <;> simp [spikes, h]

variable [Finite E]

private lemma periodic (σ : E) : σ ∈ periodicPts θ :=
  ⟨orderOf θ, orderOf_pos _, show (θ ^ orderOf θ) σ = σ by rw [pow_orderOf_eq_one]; rfl⟩

lemma period_pos (σ : E) : 0 < minimalPeriod θ σ :=
  minimalPeriod_pos_of_mem_periodicPts (periodic θ σ)

lemma period_pow (σ : E) (i : ℕ) :
    minimalPeriod θ ((θ ^ i) σ) = minimalPeriod θ σ :=
  minimalPeriod_apply_iterate (periodic θ σ) i

lemma exists_index {σ τ} (h : θ.SameCycle σ τ) :
    ∃ i < minimalPeriod θ σ, (θ ^ i) σ = τ := by
  obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨i % minimalPeriod θ σ, Nat.mod_lt _ (period_pos θ σ), iterate_mod_minimalPeriod_eq⟩

lemma around_transport (x : E → G) (σ : E) (i : ℕ) :
    around θ x ((θ ^ i) σ) * travel θ x i σ = travel θ x i σ * around θ x σ := by
  rw [around, around, period_pow, ← zpow_natCast, ← travel_add, add_comm,
    travel_add, zpow_period]

private lemma spikes_run (c : E → G) {a} (ha : anchor θ a = a)
    (i : ℕ) (hi : i ≤ minimalPeriod θ a) :
    travel θ (spikes θ c) i a = if i = minimalPeriod θ a then c a else 1 := by
  induction i with
  | zero => rw [ite_eq_right (period_pos θ a).ne, Nat.cast_zero, travel_zero]
  | succ i ih =>
    classical
    have hi' : i < minimalPeriod θ a := hi
    rw [Nat.cast_succ, add_comm, travel_step, zpow_natCast, ih hi'.le, ite_eq_right hi'.ne, mul_one,
      spikes_def, anchor_pow, ha]
    have e : θ ((θ ^ i) a) = (θ ^ (i + 1)) a := by rw [pow_succ']; rfl
    rw [e]
    rcases hi.eq_or_lt with h | h
    · rw [h, pow_period, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right _, ite_eq_right h.ne]
      intro hpow
      have z := (iterate_eq_iterate_iff_of_lt_minimalPeriod h (period_pos θ a)).mp hpow
      omega

private lemma spikes_pow (c : E → G) {a} (ha : anchor θ a = a)
    (i : ℕ) (hi : i < minimalPeriod θ a) :
    around θ (spikes θ c) ((θ ^ i) a) = c a := by
  have h := around_transport θ (spikes θ c) a i
  have e : around θ (spikes θ c) a = c a := by
    rw [around, spikes_run θ c ha _ le_rfl, ite_eq_left rfl]
  rwa [spikes_run θ c ha _ hi.le, ite_eq_right hi.ne, e, mul_one, one_mul] at h

lemma around_spikes (c : E → G) (σ : E) :
    around θ (spikes θ c) σ = c (anchor θ σ) := by
  obtain ⟨i, hi, ei⟩ := exists_index θ (anchor_same θ σ)
  have h := spikes_pow θ c (anchor_anchor θ σ) i hi
  rwa [ei] at h

/-- Orbit products up to conjugacy classify arrow tuples up to twisted conjugacy. -/
lemma twist_of_around (x y h : E → G)
    (hh : ∀ a, anchor θ a = a → around θ y a * h a = h a * around θ x a) :
    ∃ g, twist θ g x = y := by
  choose i hi ei using fun σ => exists_index θ (anchor_same θ σ)
  let g (σ) :=
    let a := anchor θ σ
    travel θ y (i σ) a * h a * (travel θ x (i σ) a)⁻¹
  have short (σ a j) (hσ : anchor θ σ = a) (hj : j < minimalPeriod θ a)
      (ej : (θ ^ j) a = σ) :
      g σ * travel θ x j a = travel θ y j a * h a := by
    subst a
    have e : j = i σ := (iterate_eq_iterate_iff_of_lt_minimalPeriod hj (hi σ)).mp
      (ej.trans (ei σ).symm)
    rw [e]
    exact inv_mul_cancel_right _ _
  have full (σ a j) (hσ : anchor θ σ = a) (hj : j ≤ minimalPeriod θ a)
      (ej : (θ ^ j) a = σ) :
      g σ * travel θ x j a = travel θ y j a * h a := by
    rcases hj.lt_or_eq with h' | rfl
    · exact short σ a j hσ h' ej
    rw [pow_period] at ej
    subst σ
    have e : g a = h a := by
      simpa using short a a 0 hσ (period_pos θ a) (by simp)
    rw [e]
    exact (hh a hσ).symm
  refine ⟨g, funext fun σ => ?_⟩
  have k := full (θ σ) _ (i σ + 1) (anchor_step θ σ) (hi σ)
    (by rw [pow_succ', Perm.mul_apply, ei])
  rw [Nat.cast_add, Nat.cast_one, add_comm, travel_step, travel_step, zpow_natCast, ei,
    mul_assoc (y σ), ← short σ _ _ rfl (hi σ) (ei σ),
    ← mul_assoc, ← mul_assoc, mul_left_inj] at k
  rw [twist, k, mul_inv_cancel_right]

end Spike

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
