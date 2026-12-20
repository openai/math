module
public import OAI.NumberTheory.HeckeWeil.T.Bridge.Rebate

/-!
# Simultaneous segment swap lemma
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor Arith
open scoped Classical

variable {I : Type} [Fintype I]

section
variable {K U V : Type} [Field K] [Finite U] [Finite V] {C : Tariff K}

lemma Price.choi_group (P : Price Site C) {L : I → Layout Site U} {M : I → Layout Site V}
    (A : Matrix V U K) {c : ℝ} (h : ∀ i, P.choi (L i).view (M i).view A ≤ ↑c) :
    P.choi (Layout.pi L).view (Layout.pi M).view (tpiMat (fun _ => A)) ≤
      ↑(Fintype.card I * c) := by
  calc
    _ = ∑ i, P.choi (L i).view (M i).view A := by
      unfold choi
      rw [← P.rules.vval_pi]
      symm
      exact P.rules.vval_iso (Equiv.arrowProdEquivProdArrow ..)
        (fun _ _ _ => forall_and) (fun _ => rfl)
    _ ≤ ∑ _i : I, (↑c : WithBot ℝ) := Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by rw [← WithBot.coe_sum]; simp
end

variable {K : Type} [Field K]

namespace Shuttle

/-- Apply a gate to each pair. -/
def attach (T : (I → X) → K) := mv (tpiMat (fun _ => gate K)) T

lemma decode [CharZero K] (T : (I → X) → K) :
    mv (tpiMat (fun _ => back K)) (attach T) = T := by
  have : tpiMat (fun _ : I => back K) * tpiMat (fun _ : I => gate K) = 1 := by
    ext x y
    calc
      _ = ∏ i, (back K * gate K) (x i) (y i) := by
        simp [Matrix.mul_apply, tpiMat, Finset.prod_univ_sum, Finset.prod_mul_distrib]
      _ = _ := by simp [back_gate, Matrix.one_apply, Finset.prod_boole, ← funext_iff]
  rw [attach, ← mul_mv, this, one_mv]

lemma abv_attach (v : AbsoluteValue K ℝ) (T : (I → X) → K) (y : I → Y) :
    v (attach T y) = v (T (fun i => (y i).1)) := by
  rw [attach, mv_apply, Fintype.sum_eq_single (fun i => (y i).1)]
  · simp [tpiMat, gate, map_prod, abv_phase]
  · intro x ne
    obtain ⟨i, h⟩ := Function.ne_iff.mp ne
    rw [tpiMat, Matrix.of_apply, Finset.prod_eq_zero (Finset.mem_univ i), zero_mul]
    simp [gate, Ne.symm h]

lemma attach_fee (C : Tariff K) :
    C.feeOp (tpiMat (fun _ : I => gate K)) ≤ ↑(Fintype.card I * (C.c * Real.log 2)) := by
  refine (C.feeOp_le ..).mpr fun T => ?_
  rw [← attach, C.mass_eq, C.mass_eq,
    ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_equiv _ (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Bool)).symm,
    soft_prod, ← OAI.NumberTheory.ExtendedRiemannHypothesis.soft_add_const]
  refine OAI.NumberTheory.ExtendedRiemannHypothesis.soft_mono C.c_nonneg fun x => ?_
  rw [mul_left_comm (Fintype.card I : ℝ) C.c]
  simp [Tariff.scalar, abv_attach, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_const, Real.log_pow]

section
variable {J : Type} [Finite J]

/-- Grouped pairs layout. -/
def pairs (a b : J → Site) := Layout.pi (fun i => pair (a i) (b i))

/-- Grouped triples layout. -/
def triples (a b : J → Site) := Layout.pi (fun i => triple (a i) (b i))

end

variable [NumberField K] {H : ExactPrice Site K} {t : ℝ} {ht : 0 < t}
variable {S : Finset (Place K)} {d : ℝ} {a b : I → Site}
variable {T : (I → X) → K}

lemma attach_sound (h : Sound S T) : Sound S (attach T) where
  nz e := h.nz (by rw [← decode T, e, mv_zero])
  ok v o y := by rw [abv_attach]; exact h.ok v o _

lemma recover (H : ExactPrice Site K) (h : Sound S T) (hab : ∀ i, dist (a i) (b i) = d) :
    H.law.cash (pairs b a).view T ≤ H.law.cash (triples a b).view (attach T) +
      Fintype.card I * (d * Real.log 2) := by
  refine H.law.cash_mono (pairs b a).separates_view (triples a b).separates_view
    h.nz (attach_sound h).nz (fun P _ => ?_)
  have ap := P.apply_le_choi not_false (triples a b).separates_view
    (pairs b a).view (tpiMat (fun _ => back K)) (attach T)
  rw [decode, add_comm] at ap
  refine ap.trans (add_le_add le_rfl (P.choi_group _ (fun i => ?_)))
  simpa [hab] using back_price K (a i) (b i) P

lemma attach_local (τ : Thermal H big ht) (h : Sound S T) (hd : 0 < d)
    (hab : ∀ i, dist (a i) (b i) = d) (v : Place K) :
    (τ.localLaw v).cash (triples a b).view (emb v ∘ attach T) ≤
      (τ.localLaw v).cash (pairs a b).view (emb v ∘ T) +
      Fintype.card I * ((d + coupon v d t) * Real.log 2) := by
  refine (τ.localLaw v).cash_mono (triples a b).separates_view (pairs a b).separates_view
    (emb_ne _ (attach_sound h).nz) (emb_ne _ h.nz) (fun P hp => ?_)
  let A := tpiMat (fun _ : I => gate K)
  have m : A.map (emb v) = tpiMat (fun _ => gate (Kv v)) := by
    rw [← map_gate K (emb v)]
    ext; simp [A, tpiMat]
  have : emb v ∘ attach T = mv (A.map (emb v)) (emb v ∘ T) := by
    ext; simp [attach, A, mv_apply]
  rw [this, P.rules.vval_view, P.rules.vval_view]
  by_cases hv : v.IsInf
  · refine (Price.Cost.bound ((τ.compatible v P hp).inherit_cost
      (H.cost_choi not_false _ _ A)) _).trans (add_le_add le_rfl ?_)
    have eq : coupon v d t = (localTariff v ht).c := by
      rw [coupon_inf hv, (localTariff v ht).c_arch hv]; rfl
    rw [eq, add_mul, mul_add, WithBot.coe_add, m, ← Tariff.feeOp]
    exact add_le_add (H.choi_group _ (fun i => gate_cold _ hd (hab i))) (attach_fee _)
  · rw [m, coupon_fin hv]
    exact (P.dense_choi hv _ _ _ _).trans (add_le_add le_rfl
      (P.choi_group _ (fun i => gate_price _ hv hd (hab i) (two_cost hv ht))))

/-- Charge per nat to move two legs in opposite directions by `d`. -/
def fare (S : Finset (Place K)) (d t : ℝ) := 2 * d * weight S - t / 2 + t ^ 2 / d

lemma packet (τ : Thermal H big ht) (hS : Admissible S) (h : Sound S T) (hd : 0 < d)
    (hab : ∀ i, dist (a i) (b i) = d) :
    τ.debt S (pairs a b).view (pairs b a).view T ≤
      fare S d t * (Fintype.card I * Real.log 2) := by
  have base := τ.debt_self hS (triples a b).separates_view (attach_sound h)
  have r := mul_le_mul_of_nonneg_left (recover H h hab) (weight_nn S)
  have s := Finset.sum_le_sum (s := S) (fun v _ =>
    mul_le_mul_of_nonneg_left (attach_local τ h hd hab v) v.weight_pos.le)
  simp only [mul_add, Finset.sum_add_distrib] at s
  have eq (v : Place K) : v.weight * (Fintype.card I * ((d + coupon v d t) * Real.log 2)) =
      (v.weight * d + v.weight * coupon v d t) * (Fintype.card I * Real.log 2) := by ring
  simp_rw [eq] at s
  rw [← Finset.sum_mul, Finset.sum_add_distrib, sum_coupon hS, ← Finset.sum_mul, ← weight] at s
  unfold Thermal.debt at base ⊢
  unfold fare
  linear_combination base + r + s

end Shuttle

end OAI.NumberTheory.HeckeWeil.T
