module

public import OAI.ArithmeticGeometry.Langlands.Sen.CC.Epsilon

/-!
# Cyclotomic coordinates

At high level the coordinate T is invertible with the expected norm,
approaching 1 as the level increases.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Sen.CC

open NumberTheory.Langlands

open FF Filter Topology

variable (p : ℕ) [hp : Fact p.Prime]

def wt (n : ℕ) : ℝ := ‖E p n - 1‖

lemma wt_add (n k : ℕ) : wt p (n+k) ^ p ^ k = wt p n := by
  rw [wt, ← norm_pow, sub_pow_char_pow, E_add, one_pow, wt]

lemma wt_pos (n : ℕ) : 0 < wt p n := by
  refine norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ ?_)
  have he := E_val p n 1
  rw [h, Tilt.val_one] at he
  exact (zeta_primitive _ _).ne_one (one_lt_pow₀ hp.out.one_lt (by omega))
    ((algebraMap _ (Cp p)).injective (he.symm.trans (map_one _).symm))

lemma wt_lt (n : ℕ) : wt p n < 1 := by
  by_contra! h
  have h0 : 1 ≤ wt p 0 := by
    rw [← wt_add p 0 n, zero_add]
    exact one_le_pow₀ h
  rw [wt, ← Tilt.norm_sharp] at h0
  have hc := sharp_sub (norm_E p 0).le (norm_one (α := Flat p)).le
  rw [E_sharp, zeta_zero, map_one, map_one, sub_self, sub_zero] at hc
  exact (inv_lt_one_of_one_lt₀ (pone p)).not_ge (h0.trans hc)

/-- Gauss value of the coordinate, at high level. -/
def q (n : ℕ) (s : ℝ) := wt p n ^ s

lemma q_pos (n s) : 0 < q p n s := Real.rpow_pos_of_pos (wt_pos ..) _

lemma q_anti (n) : StrictAnti (q p n) := fun _ _ h ↦
  Real.rpow_lt_rpow_of_exponent_gt (wt_pos ..) (wt_lt ..) h

lemma q_lt (n) {s} (hs : 0 < s) : q p n s < 1 := by
  simpa [q] using q_anti p n hs

lemma q_add (n k s) : q p (n+k) s ^ p ^ k = q p n s := by
  rw [q, q, ← wt_add p n k]
  rw [← Real.rpow_mul_natCast (wt_pos ..).le, mul_comm,
    Real.rpow_natCast_mul (wt_pos ..).le]

lemma q_succ (n s) : q p (n+1) s ^ p = q p n s := by simpa using q_add p n 1 s

lemma q_mono {s} (hs : 0 < s) {m n} (h : m ≤ n) : q p m s ≤ q p n s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← q_add p m k]
  exact pow_le_of_le_one (q_pos ..).le (q_lt p _ hs).le (NeZero.ne _)

lemma tendsto_q {s} (hs : 0 < s) : Tendsto (q p · s) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun _ h ↦ .of_forall fun _ ↦ (q_lt p _ hs).trans h⟩
  rcases le_or_gt b 0 with h | h
  · exact .of_forall fun _ ↦ h.trans_lt (q_pos ..)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (q_pos p 0 s) hb
  filter_upwards [eventually_ge_atTop k] with n hn
  by_contra! he
  apply hk.not_ge
  rw [← q_add p 0 n, zero_add]
  exact (pow_le_pow_left₀ (q_pos ..).le he _).trans
    (pow_le_pow_of_le_one h.le hb.le (hn.trans (Nat.lt_pow_self hp.out.one_lt).le))

/-- Sufficiently high level for an annulus. -/
def High (I : Region) (n : ℕ) : Prop := ∀ s ∈ I, (p : ℝ)⁻¹ < q p n s

lemma eventually_high (I : Region) [Good I] : ∀ᶠ n in atTop, High p I n := by
  obtain ⟨a, -, b, hb, h⟩ := bounds I
  filter_upwards [(tendsto_q p (I.pos hb)).eventually
    (lt_mem_nhds (inv_lt_one_of_one_lt₀ (pone p)))] with n hn
  exact fun s hs ↦ lt_of_lt_of_le hn ((q_anti p n).antitone (h s hs).2)

variable {p} {I J : Region} {m n : ℕ}

lemma High.mono (h : High p I m) (le : m ≤ n) : High p I n :=
  fun s hs ↦ (h s hs).trans_le (q_mono p (I.pos hs) le)

lemma High.succ (h : High p I n) : High p I (n+1) := h.mono (Nat.le_succ n)

lemma High.of_le (h : High p I n) (le : J ≤ I) : High p J n :=
  fun s hs ↦ h s (le.1 hs)

section unit

variable {R : Type*} [CommRing R] {x : R}

lemma inverse_eq (y : R) (h : x*y = 1) : Ring.inverse x = y := by
  have hu : IsUnit x := IsUnit.of_mul_eq_one _ h
  exact hu.mul_right_inj.mp ((Ring.mul_inverse_cancel x hu).trans h.symm)

lemma map_inverse {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (hx : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) :=
  (inverse_eq _ (by rw [← map_mul, Ring.mul_inverse_cancel _ hx, map_one])).symm

end unit

variable [Theory] [Good I]

open B

lemma inverse_near_mem (S : Subalgebra ℚ_[p] (A p I)) (hS : IsClosed (S : Set (A p I)))
    {x y : A p I} (hx : x ∈ S) (hy : IsUnit y) (hi : Ring.inverse y ∈ S)
    (h : ∀ s ∈ I, gauss s (x - y) < gauss s y) :
    IsUnit x ∧ Ring.inverse x ∈ S := by
  have : CompleteSpace S := hS.completeSpace_coe
  let a : S := ⟨x, hx⟩
  let b : S := ⟨_, hi⟩
  have hlt : ‖1 - a*b‖ < 1 := by
    rw [norm_sub_rev]
    change ‖x * Ring.inverse y - 1‖ < 1
    refine (norm_lt_iff ..).mpr fun s hs ↦ ?_
    apply (mul_lt_mul_iff_left₀ (gauss_pos s hy.ne_zero)).mp
    rw [← gauss_mul, sub_mul, mul_assoc, Ring.inverse_mul_cancel _ hy, mul_one, one_mul, one_mul]
    exact h s hs
  have hu : IsUnit (a*b) := by simpa using isUnit_one_sub_of_norm_lt_one hlt
  have ua := (IsUnit.mul_iff.mp hu).1
  refine ⟨ua.map S.val, ?_⟩
  rw [show x = S.val a from rfl, ← map_inverse S.val ua]
  exact (Ring.inverse a).property

lemma unit_near {x y : A p I} (hy : IsUnit y)
    (h : ∀ s ∈ I, gauss s (x - y) < gauss s y) :
    IsUnit x :=
  (inverse_near_mem ⊤ isClosed_univ trivial hy trivial h).1

variable (p I)

def Y (n : ℕ) := te p I (E p n)

def T (n : ℕ) := Y p I n - 1

lemma one_add_T (n) : 1 + T p I n = Y p I n := by simp [T]

lemma Y_add (n k : ℕ) : Y p I (n+k) ^ p ^ k = Y p I n := by
  rw [Y, ← map_pow, E_add, Y]

lemma Y_succ (n) : Y p I (n+1) ^ p = Y p I n := by simpa using Y_add p I n 1

lemma gauss_Y {s} (hs : s ∈ I) (n) : gauss s (Y p I n) = 1 := by
  rw [Y, gauss_te I hs, norm_E, Real.one_rpow]

lemma norm_Y (n) : ‖Y p I n‖ = 1 := by
  obtain ⟨s, hs, h⟩ := exists_gauss_eq_norm (Y p I n)
  rw [← h, gauss_Y p I hs]

lemma Y_fixed (n) : Y p I n ∈ fixed p I := by
  intro g
  rw [Y, ← te_h, E_fixed]

variable {p}

lemma smul_Y_nat (n) {g : Gp p} {k : ℕ} (h : cycloQ ℚ_[p] p g = k) :
    g • Y p I n = Y p I n ^ k := by
  rw [Y, ← te_smul, smul_E_nat n h, map_pow]

variable (p) {I}

lemma res_Y [Good J] (le : J ≤ I) (n) : res p _ le (Y p I n) = Y p J n :=
  res_teich _ (vac I)

lemma res_T [Good J] (le : J ≤ I) (n) : res p _ le (T p I n) = T p J n := by
  rw [T, map_sub, map_one, res_Y, T]

variable (I) [Estimates]

lemma T_te (n) : ‖T p I n - te p I (E p n - 1)‖ ≤ (p : ℝ)⁻¹ := by
  have h := carry I (te_one I (show ‖(1 : Flat p)‖ ≤ 1 from norm_one.le))
    (te_one I (wt_lt p n).le)
  rw [add_sub_cancel, map_one, mul_one, ← sub_sub] at h
  exact h

variable {p I}

lemma High.gauss_T (h : High p I n) {s} (hs : s ∈ I) :
    gauss s (T p I n) = q p n s := by
  have e : gauss s (te p I (E p n - 1)) = q p n s := gauss_te I hs _
  rw [← e]
  apply gauss_eq_of_sub_lt
  exact ((gauss_le_norm _ hs).trans_lt ((T_te p I n).trans_lt ((h s hs).trans_eq e.symm)))

lemma High.norm_T (h : High p I n) : ‖T p I n‖ < 1 :=
  (norm_lt_iff ..).mpr fun _ hs ↦ (h.gauss_T hs).trans_lt (q_lt p _ (I.pos hs))

lemma High.unit (h : High p I n) : IsUnit (T p I n) := by
  have hu : IsUnit (E p n - 1) := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (wt_pos ..))
  refine unit_near (hu.map (te p I)) fun s hs ↦ ?_
  rw [gauss_te I hs]
  exact (gauss_le_norm _ hs).trans_lt ((T_te p I n).trans_lt (h s hs))

end OAI.ArithmeticGeometry.Langlands.Sen.CC
