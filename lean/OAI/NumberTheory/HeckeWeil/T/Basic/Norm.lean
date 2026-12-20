module
public import OAI.NumberTheory.HeckeWeil.T.WidthAPI
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Soft

/-!
# Tariff basics

Elementary properties of charges, entry-list norms, operator norm and toll.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Tariff

variable {K : Type} [Field K] (C : Tariff K)

lemma full_of_nonarch (h : ¬ C.arch) : C.Full := ⟨fun hn => (h hn).elim⟩

lemma c_nonneg : 0 ≤ C.c := by
  have := C.pos
  unfold c
  split <;> linarith

lemma c_arch (h : C.arch) : C.c = C.lam / 2 := ite_eq_left h

lemma c_nonarch (h : ¬ C.arch) : C.c = 0 := ite_eq_right h

@[simp] lemma cold_c (K : Type) [Field K] : (cold K).c = 0 := (cold K).c_nonarch not_false

@[simp] lemma charge_zero : C.charge 0 = ⊥ := by simp [charge]

@[simp] lemma charge_one : C.charge 1 = 0 := by simp [charge]

lemma charge_of_ne {r : ℝ} (hr : r ≠ 0) : C.charge r = ↑(C.lam * Real.log r) := by
  rw [charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_of_ne_zero hr, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe]

@[simp] lemma charge_eq_bot {r : ℝ} : C.charge r = ⊥ ↔ r = 0 := by simp [charge]

lemma charge_mul (a b : ℝ) : C.charge (a * b) = C.charge a + C.charge b := by
  rw [charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]; rfl

lemma charge_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : C.charge a ≤ C.charge b :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono C.pos.le (OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_mono ha h)

lemma charge_le_charge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    C.charge a ≤ C.charge b ↔ a ≤ b := by
  rw [charge, charge, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_le_scaleBot C.pos, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_le_logBot ha hb]

@[simp] lemma charge_exp_div (a : ℝ) : C.charge (Real.exp (a / C.lam)) = ↑a := by
  rw [charge, OAI.NumberTheory.ExtendedRiemannHypothesis.logBot_exp, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, mul_div_cancel₀ a C.pos.ne']

lemma charge_le_coe {a : ℝ} (ha : 0 ≤ a) (r : ℝ) :
    C.charge a ≤ ↑r ↔ a ≤ Real.exp (r / C.lam) := by
  rw [← C.charge_exp_div r, C.charge_le_charge ha (Real.exp_pos _).le]

@[simp] lemma scalar_zero : C.scalar 0 = ⊥ := by simp [scalar]

@[simp] lemma scalar_one : C.scalar 1 = 0 := by simp [scalar]

@[simp] lemma scalar_eq_bot {a} : C.scalar a = ⊥ ↔ a = 0 := by simp [scalar]

lemma scalar_of_ne {a} (ha : a ≠ 0) :
    C.scalar a = ↑(C.lam * Real.log (C.abv a)) :=
  C.charge_of_ne (C.abv.pos ha).ne'

lemma scalar_mul (a b) : C.scalar (a * b) = C.scalar a + C.scalar b := by
  rw [scalar, map_mul, C.charge_mul]; rfl

lemma scalar_nonpos {a} : C.scalar a ≤ 0 ↔ C.abv a ≤ 1 := by
  rw [scalar, ← C.charge_one, C.charge_le_charge (C.abv.nonneg a) zero_le_one]

lemma cold_scalar {a : K} (ha : a ≠ 0) : (cold K).scalar a = 0 := by
  rw [scalar]
  have : (cold K).abv a = 1 := ite_eq_right ha
  rw [this, charge_one]

variable {X Y : Type}

lemma magnitude_nonneg {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ C.magnitude f := by
  rw [magnitude]
  split
  · exact Real.sqrt_nonneg _
  · exact Real.iSup_nonneg hf

@[simp] lemma magnitude_zero : C.magnitude (fun _ : X => 0) = 0 := by
  apply le_antisymm _ (C.magnitude_nonneg fun _ => le_rfl)
  rw [magnitude]
  split
  · simp
  · exact Real.iSup_le (fun _ => le_rfl) le_rfl

lemma le_magnitude [Finite X] (f : X → ℝ) (x : X) : f x ≤ C.magnitude f := by
  rw [magnitude]
  split
  · let := Fintype.ofFinite X
    rw [finsum_eq_sum_of_fintype]
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (fun i _ => sq_nonneg (f i)) (Finset.mem_univ x))
  · exact Finite.le_ciSup f x

lemma F_nonneg (T : X → K) : 0 ≤ C.F T :=
  C.magnitude_nonneg fun _ => C.abv.nonneg _

lemma Fs_nonneg (s : X → ℝ) (T : X → K) : 0 ≤ C.Fs s T :=
  C.magnitude_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)

@[simp] lemma Fs_zero_score (T : X → K) : C.Fs 0 T = C.F T := by
  simp [Fs, F]; rfl

@[simp] lemma Fs_zero (s : X → ℝ) : C.Fs s 0 = 0 := by simp [Fs]

@[simp] lemma F_zero : C.F (0 : X → K) = 0 := by rw [← Fs_zero_score, Fs_zero]

lemma le_F [Finite X] (T : X → K) (x : X) : C.abv (T x) ≤ C.F T :=
  C.le_magnitude (C.abv ∘ T) x

lemma le_Fs [Finite X] (s : X → ℝ) (T : X → K) (x : X) :
    Real.exp (s x / C.lam) * C.abv (T x) ≤ C.Fs s T :=
  C.le_magnitude (fun x => Real.exp (s x / C.lam) * C.abv (T x)) x

lemma Fs_pos [Finite X] (s : X → ℝ) {T : X → K} (h : T ≠ 0) : 0 < C.Fs s T := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (C.abv.pos hx)) (C.le_Fs s T x)

lemma F_pos [Finite X] {T : X → K} (h : T ≠ 0) : 0 < C.F T := by
  rw [← Fs_zero_score]; exact C.Fs_pos 0 h

lemma op_nonneg (A : Matrix Y X K) : 0 ≤ C.op A :=
  Real.iSup_nonneg fun _ => div_nonneg (C.F_nonneg _) (C.F_nonneg _)

lemma op_le {a : ℝ} (ha : 0 ≤ a) (A : Matrix Y X K)
    (h : ∀ x, C.F (mv A x) ≤ a * C.F x) :
    C.op A ≤ a :=
  Real.iSup_le (fun x => div_le_of_le_mul₀ (C.F_nonneg _) ha (h x)) ha

lemma toll_le {a : ℝ} (ha : 0 ≤ a) (A : Matrix Y X K) (s : X → ℝ) (t : Y → ℝ)
    (h : ∀ x, C.Fs t (mv A x) ≤ a * C.Fs s x) :
    C.toll s t A ≤ C.charge a :=
  C.charge_mono (Real.iSup_nonneg fun _ => div_nonneg (C.Fs_nonneg ..) (C.Fs_nonneg ..))
    (Real.iSup_le (fun x => div_le_of_le_mul₀ (C.Fs_nonneg ..) ha (h x)) ha)

@[simp] lemma toll_zero_score (A : Matrix Y X K) :
    C.toll 0 0 A = C.charge (C.op A) := by simp [toll, op]

lemma F_le_of_nonarch (h : ¬ C.arch) {a : ℝ} (ha : 0 ≤ a) {T : X → K}
    (hT : ∀ x, C.abv (T x) ≤ a) : C.F T ≤ a := by
  rw [F, magnitude, ite_eq_right h]; exact Real.iSup_le hT ha

lemma toll_le_of_nonarch [Finite X] (h : ¬ C.arch) (A : Matrix Y X K)
    (s : X → ℝ) (t : Y → ℝ) {c : ℝ}
    (he : ∀ y x, C.scalar (A y x) + ↑(t y) ≤ ↑(c + s x)) :
    C.toll s t A ≤ ↑c := by
  rw [← C.charge_exp_div c]
  apply C.toll_le (Real.exp_pos _).le
  intro v
  rw [Fs, magnitude, ite_eq_right h]
  have hz := mul_nonneg (Real.exp_pos (c / C.lam)).le (C.Fs_nonneg s v)
  refine Real.iSup_le (fun y => ?_) hz
  let := Fintype.ofFinite X
  change Real.exp _ * C.abv (∑ᶠ x, A y x * v x) ≤ _
  rw [finsum_eq_sum_of_fintype]
  induction (Finset.univ : Finset X) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, map_zero, mul_zero]
  | insert x u hx ih =>
      rw [Finset.sum_insert hx]
      apply le_trans (mul_le_mul_of_nonneg_left (C.ultra h _ _) (Real.exp_pos _).le)
      rw [mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      refine max_le ?_ ih
      rw [map_mul]
      have e := he y x
      rw [add_comm, ← C.charge_exp_div (t y), scalar, ← C.charge_mul,
        C.charge_le_coe (mul_nonneg (Real.exp_pos _).le (C.abv.nonneg _)),
        add_div, Real.exp_add] at e
      rw [← mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_right e (C.abv.nonneg _))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (C.le_Fs s v x) (Real.exp_pos _).le

section
variable [WidthAPI]

lemma _root_.OAI.NumberTheory.HeckeWeil.T.tariffUnit_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) (s : Finset Plane) :
    0 ≤ tariffUnit r t s := by
  unfold tariffUnit
  have := width_nonneg (insert 0 s)
  positivity

lemma unit_nonneg (r : ℝ) (s : Finset Plane) : 0 ≤ C.unit r s :=
  tariffUnit_nonneg r C.c_nonneg s

lemma unit_mono (r : ℝ) {s t : Finset Plane} (h : s ⊆ t) : C.unit r s ≤ C.unit r t := by
  unfold unit tariffUnit
  gcongr
  · exact width_mono (Finset.insert_subset_insert _ h)
  · exact C.c_nonneg

end

end Tariff

end OAI.NumberTheory.HeckeWeil.T
