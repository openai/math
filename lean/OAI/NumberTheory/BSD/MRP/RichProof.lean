module

public import OAI.NumberTheory.BSD.MRP.Rich
import OAI.NumberTheory.BSD.MRP.PermCostLift
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Rich recording, proof

Apply `Recording` to the lifted permutation. The cost bound multiplies
by at most the squared slot count; with slot type fixed it is enough
to let n be large. We pool on the *original* permutation, using the
absolute width bound for arbitrary charges.
-/
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.MRP
open ShaFiniteness Stage Obj HeckeWeil.AR Filter
open scoped Real

namespace Stencil

variable {C : Stage} [C.Full] [C.Tensor] {R : Type} [Fintype R] [LinearOrder R] {Y : C.Obj}

private theorem mono_bounds {S : Type} [Fintype S] {ok : R → S → Prop} [∀ t s, Decidable (ok t s)]
    {D : Stencil Y ok} {X : S → C.Obj} {F : (C.pi X).Flt} {e f : ℝ}
    (h : D.Bounds F e) (le : e ≤ f) : D.Bounds F f where
  width c := (h.width c).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right le Y.vol_nonneg) (Real.sqrt_nonneg _))
  mean z := (h.mean z).trans (mul_le_mul_of_nonneg_right le (Real.sqrt_nonneg _))

private theorem sqrt_bound {x y n s e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hn : 0 ≤ n)
    (hs : 0 ≤ s) (he : 0 ≤ e) :
    e * √n * y * √(x*s) ≤ e * y / 2 * (x*n + s) := by
  have h : 2 * (√n * √(x*s)) ≤ x*n + s := by cash [sq_nonneg (x*n-s)]
  cash

variable {K : ℝ} {n : ℕ} {r : Sep.Record C K n} {ok : R → r.S → Prop}
  [∀ t s, Decidable (ok t s)] {D : Stencil Y ok} {e : ℝ}

open Finset

private theorem pooled
    (h : D.Bounds r.flag (e * √n)) (he : 0 ≤ e) :
    Y.vol * (sectors r.X).pooled n r.π r.flag -
      ∑ t, (sectors (D.lanes r.X t)).pooled n (r.π ∘ Subtype.val) (D.grade r.flag t)
    ≤ e * Y.vol * ((C.pi r.X).vol * n) := by
  classical
  have pt (z : Fin n → r.P ⊕ r.P → Bool) :=
    (le_abs_self _).trans ((h.width (∑ i, Sep.charge r.π (z i))).trans
      (sqrt_bound ((C.pi r.X).vol_nonneg) Y.vol_nonneg (Nat.cast_nonneg _)
        (sum_nonneg fun s _ => mul_nonneg (sq_nonneg _) (r.X s).vol_nonneg) he))
  have cmp (t : R) (z : Fin n → r.P ⊕ r.P → Bool) :
      ((∑ i, Sep.charge r.π (z i)) ∘ (Subtype.val : {s // ok t s} → _))
        = ∑ i, Sep.charge (r.π ∘ Subtype.val) (z i) := by
    funext s
    rw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]
    rfl
  have h' := expect_le_expect (s := univ) (fun z _ => pt z)
  simp only [cmp, expect_sub_distrib, expect_sum_comm, ← mul_expect, expect_add_distrib,
    expect_const univ_nonempty, ← expect_mul, Sep.expect_sum_charge_sq, ← Finset.mul_sum,
    ← vol_pi] at h'
  simp only [Blocks.pooled_eq]
  exact h'.trans_eq (by ring)

private theorem lower {x y z n k e p : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hn : 0 ≤ n) (hk : 0 < k) (he : e ≤ 1 / (2*k))
    (hz : y*p - z ≤ e*y*(x*n)) (hp : x*n/k ≤ p) :
    x*y*n/(2*k) ≤ z := by
  field_simp at he hp ⊢
  cash [mul_le_mul_of_nonneg_right he (show 0 ≤ y*x*n by positivity),
    mul_le_mul_of_nonneg_left hp hy, mul_le_mul_of_nonneg_left hz hk.le]

private theorem richOut
    (l : D.Laws r.X) (h : D.Bounds r.flag (e * √n)) (he : 0 ≤ e)
    (hK : 0 < K) (heK : e ≤ 1 / (2 * K)) {ε : ℝ} (hε : e ≤ ε) :
    D.RichOut r ε :=
  RichOut.build l (mono_bounds h (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _)))
    (lower r.vol_pos Y.vol_nonneg (Nat.cast_nonneg _) hK heK (pooled h he) r.lower)

end Stencil

private theorem proj {C : Stage} [C.Full] {K : ℝ} {n : ℕ}
    (r : Sep.Record C K n) {J : Type} (a b : J × r.P) (t : ℝ) :
    (maskHom r.X {s | r.liftPerm J s a = b}).map (cut r.flag t) ≤ cut r.flag (t - r.L) := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨v,j⟩
  simp only [Sep.Record.liftPerm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Prod.mk.injEq]
  by_cases h : u = v
  · simp only [h, true_and]
    exact r.proj i j t
  · simp [h]

private theorem shift {C : Stage} [C.Full] {K : ℝ} {n : ℕ} (hK : 0 < K)
    (r : Sep.Record C K n) (J : Type) [Fintype J] [Nonempty J] :
    r.L * √(Fintype.card (J × r.P)) ≤ K * Fintype.card J * √n := by
  refine (mul_le_mul_of_nonneg_right r.L_le (Real.sqrt_nonneg _)).trans ?_
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, ← Real.sqrt_mul (by positivity)]
  have hp : 0 < (Fintype.card r.P : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hj : 1 ≤ (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos (α := J)
  rw [show n / (Fintype.card r.P : ℝ) * (Fintype.card J * Fintype.card r.P)
      = (Fintype.card J : ℝ) * n by field_simp,
    Real.sqrt_mul (by positivity), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_left (by positivity) |>.mpr (by cash only [hj])) hK.le)
    (Real.sqrt_nonneg _)

private theorem cost {x k m s p n : ℝ} (hx : 0 < x) (hk : 1 ≤ k) (hs : 0 < s)
    (hn : 1/s^2 ≤ n) (hp : p ≤ x*k) :
    m^2*p ≤ s^2 * (k*m*√n)^2 * x := by
  have ht : k ≤ s^2*n*k^2 := by
    have hz : 1 ≤ n * s^2 := (div_le_iff₀ (by positivity)).mp hn
    cash only [hk, mul_le_mul_of_nonneg_right hz (sq_nonneg k)]
  have hr := mul_le_mul_of_nonneg_left ht (show 0 ≤ x*m^2 by positivity)
  rw [mul_pow (k*m), Real.sq_sqrt (le_trans (by positivity) hn)]
  cash

public theorem richRecording [Recording] [Stencil.Grading] : RichRecording where
  estimate {K ε} hK hε J Ω _ _ _ _ := by
    have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
    let e := min ε (1/(2*K))
    have he : 0 < e := lt_min hε (by positivity)
    let M := K * Fintype.card J
    have hm : 0 < M := mul_pos hk (Nat.cast_pos.mpr Fintype.card_pos)
    obtain ⟨δ,hδ,good⟩ := Recording.estimate Ω (e/M) (div_pos he hm)
    refine ⟨δ,hδ,fun m => ?_⟩
    obtain ⟨σ,hσ,run⟩ := good m
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/σ^2)),
      eventually_gt_atTop 0] with n hn hn'
    intro C _ _ _ _ _ _ r B D hD hA
    have h := run hD hA r.vol_pos r.L_pos (mul_pos hm (Real.sqrt_pos.mpr (by positivity)))
      (shift hk r J) (proj r) ((permCost_lift r.π r.flag J).trans (cost r.vol_pos hK hσ hn r.cost))
    rw [← mul_assoc, div_mul_cancel₀ _ hm.ne'] at h
    exact Stencil.richOut
      (Stencil.Grading.laws (Recording.valid hD (r.liftPerm J)) _)
      h he.le hk (min_le_right _ _) (min_le_left _ _)

end OAI.NumberTheory.BSD.MRP
