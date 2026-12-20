module
public import OAI.NumberTheory.HeckeWeil.T.Volume.Mean
public import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Volume left action
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (View soft)
open Filter
open scoped Classical

variable {K R D X : Type} [Field K] [Finite R] [Finite D] [Finite X]

open Gen

variable {C : Tariff K} {r : ℝ} {g : Gen K R}

namespace Tariff

variable (C : Tariff K)
variable {I : Type} [Fintype I]

lemma marks_sum (w : R → ℝ) (f : I → R → K) :
    C.marks w (∑ i, f i) ≤ soft (C.c + C.c) (fun i => C.marks w (f i)) := by
  let := Fintype.ofFinite R
  simp_rw [marks_eq, Finset.sum_apply]
  have h := soft_mix C.c_nonneg (le_add_of_nonneg_right C.c_nonneg)
    (fun x i => C.scalar (f i x) + ↑(w x))
  refine le_trans ?_ h
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  exact add_le_add_left (C.scalar_sum _) _

lemma toll_sum (w : R → ℝ) (v : D → ℝ) (A : I → Matrix D R K) :
    C.toll w v (∑ i, A i) ≤ soft (C.c + C.c) (fun i => C.toll w v (A i)) := by
  let := Fintype.ofFinite R
  refine (C.toll_le_iff ..).mpr fun T => ?_
  have eq : mv (∑ i, A i) T = ∑ i, mv (A i) T := by
    ext
    simp only [mv_apply, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [eq, ← soft_const_add]
  exact (C.marks_sum ..).trans (OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono (add_nonneg C.c_nonneg C.c_nonneg)
    fun i => C.marks_mv ..)

lemma toll_tri (w : R → ℝ) (v : D → ℝ) (A B : Matrix D R K) :
    C.uncharge (C.toll w v (A + B)) ≤ C.uncharge (C.toll w v A) + C.uncharge (C.toll w v B) := by
  have h := C.toll_sum w v (fun i : Bool => if i then A else B)
  have e : C.c + C.c ≤ C.lam := by
    unfold Tariff.c; split <;> linarith [C.pos]
  replace h := C.uncharge_strictMono.monotone (h.trans
    (soft_mono_width (add_nonneg C.c_nonneg C.c_nonneg) e _))
  simpa [C.uncharge_soft] using h

variable [DecidableEq R]

/-- Scalar tariff in ℝ. -/
def amount (a : K) := C.lam * Real.log (C.abv a)

lemma scalar_le_amount (a : K) : C.scalar a ≤ ↑(C.amount a) := by
  by_cases h : a = 0
  · simp [h]
  exact le_of_eq (C.scalar_of_ne h)

lemma toll_diag (d : R → K) :
    C.toll (C.amount ∘ d) 0 (Matrix.diagonal d) ≤ 0 := by
  let := Fintype.ofFinite R
  refine (C.toll_le_iff ..).mpr fun T => ?_
  rw [add_zero, marks_eq, mv_diagonal, marks_eq]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  rw [Pi.zero_apply, WithBot.coe_zero, add_zero, scalar_mul, add_comm]
  exact add_le_add_right (C.scalar_le_amount _) _

lemma toll_single (w : R → ℝ) (i j : R) (a : K) :
    C.toll w w (Matrix.single i j a) ≤ ↑(C.amount a + (w i - w j)) := by
  refine (C.toll_bound ..).trans ?_
  rw [show (fun p : R × R => Matrix.single i j a p.1 p.2) = Pi.single (i, j) a by
    ext; simp [Pi.single_apply, Matrix.single, eq_comm, Prod.ext_iff],
    marks_single, WithBot.coe_add]
  exact add_le_add_left (C.scalar_le_amount _) _

lemma cheap_transvection {i j : R} (hne : i ≠ j) (a : K) {ε : ℝ} (he : 0 < ε) :
    ∃ w, C.toll w w (Matrix.transvection i j a) ≤ ↑ε := by
  let δ := C.uncharge (ε : WithBot ℝ) - 1
  have hp : 0 < δ := by
    apply sub_pos.mpr
    rw [← C.uncharge_zero]
    exact C.uncharge_strictMono (by exact_mod_cast he)
  let w (k : R) := if k = i then C.lam * Real.log δ - C.amount a else 0
  have t : C.toll w w (Matrix.single i j a) ≤ C.charge δ := by
    refine (C.toll_single ..).trans ?_
    rw [C.charge_of_ne hp.ne', WithBot.coe_le_coe]; simp [w, hne.symm]
  refine ⟨w, C.uncharge_strictMono.le_iff_le.mp ((C.toll_tri w w 1 _).trans ?_)⟩
  refine (add_le_add (C.uncharge_strictMono.monotone (C.toll_one _))
    (C.uncharge_strictMono.monotone t)).trans ?_
  rw [C.uncharge_zero, C.uncharge_charge hp.le]; unfold δ; simp

end Tariff

namespace Gen.Full

lemma left_det [Fintype R] [DecidableEq R] (hg : g.Full) {A : Matrix R R K} (ha : A.det ≠ 0) :
    (g.left A).Full :=
  hg.left (Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha)))

end Gen.Full

namespace Price

variable (P : Price Site C) (r)

variable {V : View Site X} {u : X → ℝ}

lemma deck_turn (T : Matrix R X K) (a : Site) (w : R → ℝ) :
    P.deck V u T a w = P.score (V.prod (View.atom a R))
      (pairScore u w) (fun i => T i.2 i.1) :=
  P.sc_iso (Equiv.prodComm ..) (fun _ _ _ => and_comm) (fun _ => add_comm ..) (fun _ => rfl)

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis
variable [Fintype R] (hv : V.Separates) (hu : V.Score u)
include hv hu

lemma deck_left (T : Matrix R X K) (A : Matrix D R K) (a : Site) (w v) :
    P.deck V u (A * T) a v ≤ P.deck V u T a w + C.toll w v A := by
  rw [deck_turn, deck_turn]
  exact P.sc_slot hv hu (Ctx.slotScore a w) (Ctx.slotScore a v)
    (IsLocal.atom a A) (fun _ _ => (mv_apply ..).symm)

lemma balance_left (T : Matrix R X K) (A : Matrix R R K) (w v) :
    P.balance V u (A * T) v ≤ P.balance V u T w + C.toll w v A := by
  refine le_of_tendsto_of_tendsto' (P.balance_limit hu _ v)
    ((P.balance_limit hu T w).add_const _) fun J => ?_
  unfold due; rw [add_right_comm _ _ (C.toll ..)]
  exact add_le_add (P.deck_left hv hu ..) le_rfl

variable [DecidableEq R]

section
variable [Nonempty R]

lemma balance_det_le {A : Matrix R R K} (ha : A.det ≠ 0) :
    ∀ T, P.balance V u (A * T) 0 ≤
      P.balance V u T 0 + ↑(C.amount A.det / Nat.card R) := by
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero
    (fun M : Matrix R R K => ∀ T, P.balance V u (M * T) 0 ≤
      P.balance V u T 0 + ↑(C.amount M.det / Nat.card R)) A ha ?_ ?_ ?_
  · intro d hd T
    refine (P.balance_left hv hu _ _ (C.amount ∘ d) 0).trans
      ((add_le_of_nonpos_right (C.toll_diag d)).trans ?_)
    rw [Matrix.det_diagonal] at hd ⊢
    rw [P.balance_fee hv hu T (C.amount ∘ d)]
    unfold Tariff.amount
    rw [map_prod, Real.log_prod (fun i hi => show C.abv (d i) ≠ 0 by
      simpa using Finset.prod_ne_zero_iff.mp hd i hi), Finset.mul_sum]
    exact le_rfl
  · intro t T
    rw [t.det, Tariff.amount, map_one, Real.log_one, mul_zero, zero_div]
    refine ge_of_tendsto (((WithBot.continuous_coe.tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).const_add _) ?_
    filter_upwards [self_mem_nhdsWithin] with ε he
    obtain ⟨w, hw⟩ := C.cheap_transvection t.hij t.c he
    have h := (P.balance_left hv hu T t.toMatrix w w).trans (add_le_add le_rfl hw)
    rw [P.balance_fee hv hu _ w, P.balance_fee hv hu T w,
      add_right_comm (P.balance V u T 0),
      WithBot.add_le_add_iff_right WithBot.coe_ne_bot] at h
    exact h
  · intro M N hm hn im inn T
    rw [Matrix.mul_assoc]
    refine (im _).trans ((add_le_add (inn T) le_rfl).trans ?_)
    rw [add_assoc, ← WithBot.coe_add, Matrix.det_mul]
    unfold Tariff.amount
    rw [map_mul, Real.log_mul (by simpa) (by simpa)]
    exact le_of_eq (by congr 2; ring)

lemma balance_det {A : Matrix R R K} (ha : A.det ≠ 0) (T) :
    P.balance V u (A * T) 0 = P.balance V u T 0 + ↑(C.amount A.det / Nat.card R) := by
  refine le_antisymm (P.balance_det_le hv hu ha T) ?_
  have hn : A⁻¹.det ≠ 0 := by simp [Matrix.det_nonsing_inv, ha]
  have h := P.balance_det_le hv hu hn (A * T)
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ha), Matrix.one_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Tariff.amount, map_inv₀, Real.log_inv] at h
  refine (add_le_add h le_rfl).trans ?_
  rw [add_assoc, ← WithBot.coe_add, Tariff.amount, mul_neg, neg_div, neg_add_cancel,
    WithBot.coe_zero, add_zero]

end

omit hv hu

lemma t_left (hg : g.Full) {A : Matrix R R K} (ha : A.det ≠ 0) :
    P.total r (g.left A) = P.total r g + C.amount A.det := by
  cases isEmpty_or_nonempty R
  · simp [total, Tariff.amount, Matrix.det_isEmpty]
  have e : P.vol r (g.left A) = P.vol r g + C.amount A.det / Nat.card R := by
    rw [← WithBot.coe_eq_coe, WithBot.coe_add,
      ← P.balance_vol r (hg.left_det ha), ← P.balance_vol r hg]
    exact P.balance_det (sep_map g.sep _) (g.hs.map _) ha g.T
  rw [total, total, e, mul_add, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')]

end Price

lemma Law.t_left [Fintype R] [DecidableEq R] (L : Law Site C) (r : ℝ)
    (hg : g.Full) {A : Matrix R R K} (ha : A.det ≠ 0) :
    L.total r (g.left A) = L.total r g + C.amount A.det := by
  simp only [← L.avg_total, Price.t_left _ _ hg ha, L.avg_add, L.const]

end OAI.NumberTheory.HeckeWeil.T
