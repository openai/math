module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
public import Mathlib.Tactic.FinCases
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice

/-! # Labels and collisions: algebra

* Rotations.
* Inverting transmission.
* Coordinate geometry. For good `Label`s (positive frequency and oriented
  orthonormal frame), `cov` is null, raised vector `ray`. The labels
  (`proj`) are constant on lines in this direction; last label given
  by `cov`. `rayAt` inverts given labels and affine time (`rayAt_proj`,
  `proj_rayAt`).
* Leg descriptions of collisions. Reversal of a cubic preserves goodness
  and genericity.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Mat.IsRot

variable {n : ℕ} {A B : Mat n}

theorem det_ne (h : A.IsRot) : A.det ≠ 0 := h.2.symm ▸ one_ne_zero

theorem inv_eq (h : A.IsRot) : A.inv = A.tp := inv_eq_right_inv h.1

theorem tp (h : A.IsRot) : A.tp.IsRot := by
  refine ⟨?_, by rw [det_tp, h.2]⟩
  rw [tp_tp, ← h.inv_eq, inv_mm_self h.det_ne]

theorem inv (h : A.IsRot) : A.inv.IsRot := h.inv_eq.symm ▸ h.tp

theorem mm (h : A.IsRot) (h' : B.IsRot) : (A.mm B).IsRot := by
  refine ⟨?_, by rw [det_mm, h.2, h'.2, one_mul]⟩
  rw [tp_mm, mm_assoc, ← mm_assoc B, h'.1, one_mm, h.1]

theorem one (d : ℕ) : (Mat.one d).IsRot :=
  ⟨by rw [tp_one, one_mm], by rw [det_one]⟩

theorem row_dot (h : A.IsRot) (i j : Fin n) :
    A i ⬝ᵥ A j = if i = j then 1 else 0 :=
  congrFun (congrFun h.1 i) j

theorem len_row (h : A.IsRot) (i : Fin n) : len (A i) = 1 := by
  apply sq_eq_sq₀ (len_nonneg _) zero_le_one |>.mp
  rw [len_sq_dot, h.row_dot, ite_eq_left rfl, one_pow]

theorem norm_le (h : A.IsRot) : ‖A‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (norm_le_len _).trans (h.len_row i).le

theorem isClosed : IsClosed {A : Mat n | A.IsRot} :=
  (isClosed_eq (smooth_mm.continuous.comp (continuous_id.prodMk smooth_tp.continuous))
    continuous_const).inter (isClosed_eq continuous_det continuous_const)

end Mat.IsRot

namespace Tx

@[fun_prop]
theorem continuous_go {α : Type*} [TopologicalSpace α] {m : α → Tx} {y : α → X 3}
    (hm : Continuous m) (hy : Continuous y) :
    Continuous (fun x => (m x).go (y x)) :=
  (Mat.smooth_mv.continuous.comp ((continuous_A.comp hm).prodMk hy)).add (continuous_d.comp hm)

variable {m : Tx}

theorem Ok.det_ne (h : m.Ok) : m.A.det ≠ 0 := ne_of_gt h.2.1

theorem Ok.go_back (h : m.Ok) (y : X 3) : m.go (m.back y) = y := by
  rw [go, back, Mat.mv_inv_mv h.det_ne, sub_add_cancel]

theorem Ok.back_go (h : m.Ok) (y : X 3) : m.back (m.go y) = y := by
  rw [back, go, add_sub_cancel_right, Mat.inv_mv_mv h.det_ne]

theorem Ok.mv_last (h : m.Ok) (y : X 3) : m.A.mv y 2 = y 2 := by
  calc
    _ = (Mat.one 3).mv y 2 := congrArg (· ⬝ᵥ y) h.1
    _ = _ := congrFun (Mat.one_mv y) _

theorem Ok.inv_mv_last (h : m.Ok) (y : X 3) : m.A.inv.mv y 2 = y 2 := by
  rw [← h.mv_last (m.A.inv.mv y), Mat.mv_inv_mv h.det_ne]

theorem Ok.go_last (h : m.Ok) (y : X 3) : m.go y 2 = y 2 + m.d 2 := by
  rw [go, Pi.add_apply, h.mv_last]

theorem Ok.back_last (h : m.Ok) (y : X 3) : m.back y 2 = y 2 - m.d 2 :=
  h.inv_mv_last _

theorem go_add (m : Tx) (y z : X 3) : m.go (y + z) = m.go y + m.A.mv z := by
  rw [go, go, Mat.mv_add, add_right_comm]

theorem back_add (m : Tx) (y z : X 3) : m.back (y + z) = m.back y + m.A.inv.mv z := by
  rw [back, back, ← Mat.mv_add, add_sub_right_comm]

end Tx

namespace Label

@[fun_prop]
lemma continuous_cov : Continuous cov := by unfold cov; fun_prop

@[fun_prop]
lemma continuous_ray : Continuous ray := by unfold ray; fun_prop

@[fun_prop]
lemma continuous_rows : Continuous rows := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_e₁
  · exact continuous_e₂
  · exact continuous_dir

@[fun_prop]
lemma continuous_proj : Continuous proj := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact X.continuous_cons.comp (continuous_const.prodMk continuous_e₁)
  · exact X.continuous_cons.comp (continuous_const.prodMk continuous_e₂)
  · exact continuous_cov

variable (L : Label)

@[simp] theorem cov_zero : L.cov 0 = -L.freq := rfl
@[simp] theorem ray_zero : L.ray 0 = L.freq := rfl
@[simp] theorem cov_tail : X.tail L.cov = L.freq • L.dir := X.tail_cons ..
@[simp] theorem ray_tail : X.tail L.ray = L.freq • L.dir := X.tail_cons ..
@[simp] theorem proj_last : L.proj 2 = L.cov := rfl

theorem proj_phase (x : X 4) : L.proj.mv x 2 = L.cov ⬝ᵥ x := rfl

@[simp] theorem lift_zero : L.lift 0 = 0 := by funext i; fin_cases i <;> rfl

@[simp] theorem lift_mv_zero (y : X 3) : L.lift.mv y 0 = 0 := by
  change L.lift 0 ⬝ᵥ y = 0
  rw [lift_zero, zero_dotProduct]

theorem rayAt_time (y : X 3) (t : ℝ) : L.rayAt y t 0 = t * L.freq := by simp [rayAt]

theorem rayAt_add (y z : X 3) (s t : ℝ) :
    L.rayAt (y + z) (s + t) = L.rayAt y s + L.rayAt z t := by
  unfold rayAt
  rw [Mat.mv_add, add_smul, add_add_add_comm]

theorem mv_cov : (mink 3).mv L.cov = L.ray := by simp [mink_mv, ray]
theorem mv_ray : (mink 3).mv L.ray = L.cov := by simp [mink_mv, cov]

namespace Ok
variable {L} {M : Label} (h : L.Ok)
include h

theorem freq_pos : 0 < L.freq := h.1
theorem freq_ne : L.freq ≠ 0 := h.1.ne'

theorem cov_ne : L.cov ≠ 0 := fun E => neg_ne_zero.mpr h.freq_ne (congrFun E 0)
theorem ray_ne : L.ray ≠ 0 := fun E => h.freq_ne (congrFun E 0)

theorem len_e₁ : len L.e₁ = 1 := h.2.len_row 0
theorem len_e₂ : len L.e₂ = 1 := h.2.len_row 1
theorem len_dir : len L.dir = 1 := h.2.len_row 2
theorem dir_ne_zero : L.dir ≠ 0 := len_ne_zero.mp (h.len_dir.trans_ne one_ne_zero)
theorem dir_double : L.dir + L.dir ≠ 0 := by
  simpa [two_smul ℝ] using smul_ne_zero (two_ne_zero' ℝ) h.dir_ne_zero

theorem e₁_dot_e₁ : L.e₁ ⬝ᵥ L.e₁ = 1 := h.2.row_dot 0 0
theorem e₁_dot_e₂ : L.e₁ ⬝ᵥ L.e₂ = 0 := h.2.row_dot 0 1
theorem e₁_dot_dir : L.e₁ ⬝ᵥ L.dir = 0 := h.2.row_dot 0 2
theorem e₂_dot_e₁ : L.e₂ ⬝ᵥ L.e₁ = 0 := h.2.row_dot 1 0
theorem e₂_dot_e₂ : L.e₂ ⬝ᵥ L.e₂ = 1 := h.2.row_dot 1 1
theorem e₂_dot_dir : L.e₂ ⬝ᵥ L.dir = 0 := h.2.row_dot 1 2
theorem dir_dot_e₁ : L.dir ⬝ᵥ L.e₁ = 0 := h.2.row_dot 2 0
theorem dir_dot_e₂ : L.dir ⬝ᵥ L.e₂ = 0 := h.2.row_dot 2 1
theorem dir_dot_dir : L.dir ⬝ᵥ L.dir = 1 := h.2.row_dot 2 2

theorem cov_dot_ray (g : M.Ok) :
    L.cov ⬝ᵥ M.ray = -(L.freq * M.freq / 2) * len (L.dir - M.dir) ^ 2 := by
  rw [cov, ray, X.dot_cons, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    len_sub_sq, h.len_dir, g.len_dir]
  ring

theorem bil_cov (g : M.Ok) :
    (mink 3).bil L.cov M.cov = -(L.freq * M.freq / 2) * len (L.dir - M.dir) ^ 2 := by
  rw [Mat.bil_eq_dot, mv_cov, h.cov_dot_ray g]

theorem bil_cov_ne (g : M.Ok) (a : L.dir ≠ M.dir) : (mink 3).bil L.cov M.cov ≠ 0 := by
  rw [h.bil_cov g]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (mul_ne_zero h.freq_ne g.freq_ne)
    (by norm_num))) (pow_ne_zero _ (len_ne_zero.mpr (sub_ne_zero.mpr a)))

theorem orth : L.cov ⬝ᵥ L.ray = 0 := by rw [h.cov_dot_ray h]; simp

theorem null_cov : (mink 3).bil L.cov L.cov = 0 := by rw [Mat.bil_eq_dot, mv_cov, h.orth]
theorem null_ray : (mink 3).bil L.ray L.ray = 0 := by
  rw [Mat.bil_eq_dot, mv_ray, dotProduct_comm, h.orth]

theorem proj_ray : L.proj.mv L.ray = 0 := by
  funext i
  fin_cases i
  · change X.cons 0 L.e₁ ⬝ᵥ L.ray = 0
    rw [ray, X.dot_cons, dotProduct_smul, h.e₁_dot_dir, smul_zero, zero_mul, add_zero]
  · change X.cons 0 L.e₂ ⬝ᵥ L.ray = 0
    rw [ray, X.dot_cons, dotProduct_smul, h.e₂_dot_dir, smul_zero, zero_mul, add_zero]
  · exact h.orth

theorem proj_lift : L.proj.mm L.lift = Mat.one 3 := by
  let f : X 3 := ![1, 1, L.freq]
  have P (i : Fin 3) : X.tail (L.proj i) = f i • L.rows i := by
    fin_cases i <;> simp [f, proj, rows]
  have Q (i : Fin 3) : L.lift.tp i = X.cons 0 ((f i)⁻¹ • L.rows i) := by
    rw [lift, Mat.tp_tp]
    fin_cases i <;> simp [f, rows]
  have hf (i : Fin 3) : f i ≠ 0 := by fin_cases i <;> simp [f, h.freq_ne]
  funext i j
  change L.proj i ⬝ᵥ L.lift.tp j = if i = j then 1 else 0
  rw [Q, X.dot_tail, X.cons_zero, mul_zero, zero_add, X.tail_cons, P,
    smul_dotProduct, dotProduct_smul, h.2.row_dot]
  split
  · subst j; rw [smul_inv_smul₀ (hf i)]
  · rw [smul_zero, smul_zero]

theorem proj_mv_lift (y : X 3) : L.proj.mv (L.lift.mv y) = y := by
  rw [← Mat.mm_mv, h.proj_lift, Mat.one_mv]

theorem proj_rayAt (y : X 3) (t : ℝ) : L.proj.mv (L.rayAt y t) = y := by
  rw [rayAt, Mat.mv_add, Mat.mv_smul, h.proj_mv_lift, h.proj_ray, smul_zero, add_zero]

theorem ext_proj {x y : X 4} (t : x 0 = y 0) (p : L.proj.mv x = L.proj.mv y) : x = y := by
  let f : X 4 →ₗ[ℝ] X 4 :=
    { toFun := fun x => X.cons (x 0) (L.proj.mv x)
      map_add' := fun _ _ => by simp only [Mat.mv_add, Pi.add_apply, X.cons_add]
      map_smul' := fun _ _ => by
        simp only [Mat.mv_smul, Pi.smul_apply, smul_eq_mul, X.cons_smul, RingHom.id_apply] }
  have hi : Function.Injective f := by
    apply LinearMap.injective_iff_surjective.mpr
    intro z
    refine ⟨L.rayAt (X.tail z) (z 0 / L.freq), ?_⟩
    change X.cons _ _ = _
    rw [rayAt_time, h.proj_rayAt, div_mul_cancel₀ _ h.freq_ne, X.cons_tail]
  exact hi (congrArg₂ X.cons t p)

theorem rayAt_proj (x : X 4) : L.rayAt (L.proj.mv x) (x 0 / L.freq) = x :=
  h.ext_proj (by rw [rayAt_time, div_mul_cancel₀ _ h.freq_ne]) (h.proj_rayAt ..)

theorem lift_proj {x : X 4} (hx : x 0 = 0) : L.lift.mv (L.proj.mv x) = x :=
  h.ext_proj (by simp [hx]) (h.proj_mv_lift _)

theorem proj_ker {x : X 4} : L.proj.mv x = 0 ↔ ∃ t : ℝ, x = t • L.ray := by
  constructor
  · intro hx
    exact ⟨_, by simpa [rayAt, hx] using (h.rayAt_proj x).symm⟩
  · rintro ⟨t, rfl⟩
    rw [Mat.mv_smul, h.proj_ray, smul_zero]

end Ok

@[fun_prop]
theorem continuousAt_lift {L : Label} (h : L.freq ≠ 0) : ContinuousAt lift L := by
  refine Mat.smooth_tp.continuous.continuousAt.comp
    (f := fun L : Label => ![X.cons 0 L.e₁, X.cons 0 L.e₂, X.cons 0 (L.freq⁻¹ • L.dir)]) ?_
  apply continuousAt_pi.mpr
  intro i
  fin_cases i
  · change ContinuousAt (fun L : Label => X.cons 0 L.e₁) L
    fun_prop
  · change ContinuousAt (fun L : Label => X.cons 0 L.e₂) L
    fun_prop
  · change ContinuousAt (fun L : Label => X.cons 0 (L.freq⁻¹ • L.dir)) L
    fun_prop (disch := assumption)

/-- Direction label of a nonzero null momentum. -/
def bearing (x : X 4) : X 3 := (-x 0)⁻¹ • X.tail x

theorem len_bearing {x : X 4} (h : (mink 3).bil x x = 0) (hx : x 0 < 0) :
    len (bearing x) = 1 := by
  have pos := neg_pos.mpr hx
  have e : len (X.tail x) = -x 0 := by
    rw [mink_bil, neg_add_eq_zero] at h
    exact (sq_eq_sq₀ (len_nonneg _) pos.le).mp (by rw [len_sq_dot, neg_sq, pow_two, h])
  rw [bearing, len_smul, abs_of_pos (inv_pos.mpr pos), e, inv_mul_cancel₀ pos.ne']

theorem Ok.bearing_cov {L : Label} (h : L.Ok) : bearing L.cov = L.dir := by
  simp [bearing, h.freq_ne]

theorem Ok.smooth_bearing {L : Label} (h : L.Ok) : CAt ⊤ bearing L.cov := by
  unfold CAt bearing
  fun_prop (disch := simpa using h.freq_ne)

end Label

namespace Far

lemma sgn_cases {n : ℕ} (i : RayId n) : sgn i = 1 ∨ sgn i = -1 := by
  cases i
  · right; rfl
  · rw [sgn, sign]; split <;> simp

end Far

namespace Collision

open Far
variable {n : ℕ} (P : Collision n)

/-- Collision from its legs, output at `none`. -/
def ofLegs (L : RayId n → Label) : Collision n := ⟨fun j => L (some j), L none⟩

@[simp] theorem atLeg_none : P.atLeg none = P.out := rfl
@[simp] theorem atLeg_some (j : Fin n) : P.atLeg (some j) = P.leaf j := rfl
@[simp] theorem ofLegs_atLeg : ofLegs P.atLeg = P := rfl
@[simp] theorem atLeg_ofLegs (L : RayId n → Label) : (ofLegs L).atLeg = L := by
  funext i; cases i <;> rfl

theorem ext_leg {P Q : Collision n} (h : ∀ i, P.atLeg i = Q.atLeg i) : P = Q :=
  congrArg ofLegs (funext h)

theorem norm_atLeg_le (i : RayId n) : ‖P.atLeg i‖ ≤ ‖P‖ := by
  cases i
  · exact le_max_right _ _
  · exact (norm_le_pi_norm P.leaf _).trans (le_max_left _ _)

theorem dist_atLeg_le (Q : Collision n) (i : RayId n) :
    dist (P.atLeg i) (Q.atLeg i) ≤ dist P Q := by
  rw [dist_eq_norm, dist_eq_norm]
  cases i
  · exact (P - Q).norm_atLeg_le none
  · exact (P - Q).norm_atLeg_le (some _)

theorem dist_le_iff {P Q : Collision n} {d : ℝ} :
    dist P Q ≤ d ↔ ∀ i, dist (P.atLeg i) (Q.atLeg i) ≤ d := by
  constructor
  · exact fun h i => (P.dist_atLeg_le Q i).trans h
  · intro h
    have hd := dist_nonneg.trans (h none)
    rw [dist_eq_norm, norm_eq, max_le_iff, pi_norm_le_iff_of_nonneg hd]
    simp_rw [dist_eq_norm] at h
    exact ⟨fun j => h (some j), h none⟩

@[fun_prop]
lemma continuous_ofLegs : Continuous (@ofLegs n) := by unfold ofLegs; fun_prop

@[fun_prop]
lemma continuous_atLeg (i : RayId n) :
    Continuous fun P : Collision n => P.atLeg i := by
  cases i
  · exact continuous_out
  · exact (continuous_apply _).comp continuous_leaf

@[fun_prop]
lemma continuous_leg (i : RayId n) :
    Continuous fun P : Collision n => P.leg i := by unfold leg; fun_prop

@[fun_prop]
lemma continuous_comb (c : RayId n → ℤ) :
    Continuous fun P : Collision n => P.comb c := by unfold comb; fun_prop

theorem sum_leg_eq :
    ∑ i, P.leg i = (∑ j, sign j • (P.leaf j).cov) - P.out.cov := by
  rw [Fintype.sum_option, leg, sgn, atLeg_none, neg_smul, one_smul, sub_eq_add_neg, add_comm]
  rfl

namespace Ok
variable {P} (h : P.Ok)
include h

theorem atLeg (i : RayId n) : (P.atLeg i).Ok := by
  cases i
  · exact h.out
  · exact h.leaf _

theorem sum_leg : ∑ i, P.leg i = 0 := by rw [sum_leg_eq, h.resonance, sub_self]

theorem dir_ne {i j : RayId n} (hne : i ≠ j) : (P.atLeg i).dir ≠ (P.atLeg j).dir := by
  cases i <;> cases j
  · contradiction
  · exact (h.sep _).symm
  · exact h.sep _
  · exact fun e => hne (congrArg some (h.inj e))

theorem leg_null (i : RayId n) : (mink 3).bil (P.leg i) (P.leg i) = 0 := by
  rw [leg, ← Int.cast_smul_eq_zsmul ℝ, Mat.bil_smul_left, Mat.bil_smul_right,
    (h.atLeg i).null_cov, smul_zero, smul_zero]

theorem leg_pair_of_dir_ne {Q : Collision n} (hq : Q.Ok) {i j : RayId n}
    (hne : (P.atLeg i).dir ≠ (Q.atLeg j).dir) :
    (mink 3).bil (P.leg i) (Q.leg j) ≠ 0 := by
  have s (i : RayId n) : (sgn i : ℝ) ≠ 0 := by rcases sgn_cases i with e | e <;> simp [e]
  simp only [leg, ← Int.cast_smul_eq_zsmul ℝ, Mat.bil_smul_left, Mat.bil_smul_right]
  exact mul_ne_zero (s _) (mul_ne_zero (s _) ((h.atLeg i).bil_cov_ne (hq.atLeg j) hne))

theorem leg_pair {i j : RayId n} (hne : i ≠ j) :
    (mink 3).bil (P.leg i) (P.leg j) ≠ 0 :=
  h.leg_pair_of_dir_ne h (h.dir_ne hne)

end Ok

theorem ok_iff :
    P.Ok ↔ (n = 3 ∨ n = 4) ∧ (∀ i, (P.atLeg i).Ok) ∧
      (∀ i j, i ≠ j → (P.atLeg i).dir ≠ (P.atLeg j).dir) ∧ ∑ i, P.leg i = 0 := by
  constructor
  · exact fun h => ⟨h.arity, h.atLeg, fun _ _ => h.dir_ne, h.sum_leg⟩
  · rintro ⟨h, hL, hne, hs⟩
    refine ⟨h, fun j => hL (some j), hL none, ?_, fun j => hne (some j) none (by simp), ?_⟩
    · intro i j e
      by_contra hn
      exact hne _ _ (Option.some.inj.mt hn) e
    · rwa [sum_leg_eq, sub_eq_zero] at hs

section Reverse

def revPerm : Equiv.Perm (RayId 3) :=
  (Equiv.swap none (some 0)).trans (Equiv.swap (some 1) (some 2))

variable (C : Collision 3)

theorem atLeg_reverse (i : RayId 3) : C.reverse.atLeg i = C.atLeg (revPerm i) := by
  cases i
  · rfl
  · rename_i j; fin_cases j <;> rfl

theorem leg_reverse (i : RayId 3) : C.reverse.leg i = -C.leg (revPerm i) := by
  have s : sgn i = -sgn (revPerm i) := by
    cases i
    · rfl
    · rename_i j; fin_cases j <;> rfl
  rw [leg, leg, atLeg_reverse, s, neg_smul]

theorem comb_reverse (c : RayId 3 → ℤ) :
    C.reverse.comb c = -C.comb (fun j => c (revPerm.symm j)) := by
  unfold comb
  rw [← Equiv.sum_comp revPerm (fun j => c (revPerm.symm j) • C.leg j)]
  simp_rw [leg_reverse, smul_neg, Finset.sum_neg_distrib, Equiv.symm_apply_apply]

variable {C}

theorem Ok.reverse (h : C.Ok) : C.reverse.Ok := by
  rw [ok_iff]
  refine ⟨h.arity, ?_, ?_, ?_⟩
  · intro i; rw [atLeg_reverse]; exact h.atLeg _
  · intro i j e; rw [atLeg_reverse, atLeg_reverse]; exact h.dir_ne (revPerm.injective.ne e)
  · simp only [leg_reverse, Finset.sum_neg_distrib, Equiv.sum_comp, h.sum_leg, neg_zero]

end Reverse

theorem Generic.reverse {P : Collision 3} (h : P.Generic) : P.reverse.Generic where
  toOk := h.toOk.reverse
  orth i c e := by
    rw [leg_reverse, comb_reverse, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg] at e
    obtain ⟨a, ha⟩ := h.orth _ _ e
    refine ⟨a, fun j ne => ?_⟩
    simpa using ha (revPerm j) (revPerm.injective.ne ne)
  sq c e := by
    rw [comb_reverse, Mat.bil_neg_left, Mat.bil_neg_right, neg_neg] at e
    obtain ⟨i, a, ha⟩ := h.sq _ e
    obtain ⟨i, rfl⟩ := revPerm.surjective i
    refine ⟨i, a, fun j ne => ?_⟩
    simpa using ha (revPerm j) (revPerm.injective.ne ne)

end Collision

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
