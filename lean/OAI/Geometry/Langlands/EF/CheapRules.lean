module

public import OAI.Geometry.Langlands.EF.Cheap
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# Rules for Cheap

See `OAI.Geometry.Langlands.EF.Cheap`.
-/

noncomputable section

namespace OAI.Geometry.Langlands.EF
open NumberTheory.Langlands.Tensor

variable {k : ℕ} {A B C D : Type}

private theorem logCard {m n : ℕ} (h : m ≤ 2 ^ n) :
    Real.log m ≤ n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hp
  · simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h)

public section

namespace CheapCtx

section
variable [Finite A] [Finite C] {r s : ℝ} {t : (Axis k → A) → C → ℚ}

theorem mono (h : CheapCtx r t) (hs : r ≤ s) : CheapCtx s t := by
  intro X p hp f L hL hf
  refine (h p hp f L hL hf).trans (WithBot.coe_le_coe.mpr ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hL) (by positivity)

theorem zero : CheapCtx r (fun _ : Axis k → A => fun _ : C => 0) := by
  intro X p hp f L hL hf
  exact (hp.bot_iff.mpr rfl).trans_le bot_le

theorem smul (h : CheapCtx r t) (x : ℚ) : CheapCtx r (fun a c => x * t a c) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [zero_mul]
    exact zero
  intro X p hp f L hL hf
  rw [show Function.uncurry _ = fun i => x * t i.1 i.2 from rfl,
      hp.smul, Tariff.charge_trivial hx, zero_add]
  exact h p hp f L hL hf

private theorem gap_le {X : Type} (p : Price X ℚ) (f : Flat k → X) (L : ℝ)
    (hf : ∀ x y, p.gap .trivial (f x) (f y) ≤ L * dist x y) (i : Axis k) :
    p.gap .trivial (f 0) (f (axisVec i)) ≤ L := by
  have he : ‖axisVec i‖ = 1 := by
    rcases i with ⟨i,_|_⟩ <;> simp [axisVec]
  simpa [he] using hf 0 (axisVec i)

/-- The log number of summands is charged at most `2k` per bit. -/
theorem sum {ι : Type} [Fintype ι] {w : ι → (Axis k → A) → C → ℚ}
    (h : ∀ i, CheapCtx r (w i)) {n : ℕ} (hn : Fintype.card ι ≤ 2 ^ n) :
    CheapCtx (r + 2*k*n) (fun a c => ∑ i, w i a c) := by
  classical
  intro X p hp f L hL hf
  let g : Option (Axis k) → X := fun i => i.elim (f 0) (fun a => f (axisVec a))
  let z := Finset.univ.image g
  let F : Format X ((Axis k → A) × C) :=
    .prod (.pi fun i => .single (f (axisVec i))) (.single (f 0))
  have hz : z.Nonempty := Finset.univ_nonempty.image _
  have hon : F.On z := by
    intro x hx a b
    simp only [F,Format.prod_eqAt,Format.pi_eqAt,Format.single_eqAt]
    constructor
    · rintro i rfl
      exact (hx (Finset.mem_image.mpr ⟨some i, Finset.mem_univ _, rfl⟩)).elim
    · rintro rfl
      exact (hx (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩)).elim
  have hw : p.width .trivial z ≤ 2*k*L := by
    refine (hp.width_star z (f 0)).trans ?_
    refine (Finset.sum_image_le_of_nonneg (fun y _ => hp.gap_nonneg _ y)).trans ?_
    rw [Fintype.sum_option, show g none = f 0 from rfl, hp.gap_self, zero_add]
    refine (Finset.sum_le_sum (fun i _ => gap_le p f L hf i)).trans ?_
    simp [mul_comm]
  have hs := hp.sum_le z hz hon (fun i => Function.uncurry (w i))
  simp only [Tariff.side_trivial, mul_zero, add_zero, finsum_eq_sum_of_fintype] at hs
  refine hs.trans ((soft_le (hp.width_nonneg z) (fun i => h i p hp f L hL hf)).trans ?_)
  rw [← WithBot.coe_add, WithBot.coe_le_coe, Nat.card_eq_fintype_card]
  have hm := (mul_le_mul_of_nonneg_left (logCard hn) (hp.width_nonneg z)).trans
    (mul_le_mul_of_nonneg_right hw (by positivity))
  linarith

/-- Any tensor costs at most the star to the center. -/
theorem star {n : ℕ} (hn : Nat.card A ≤ 2 ^ n) : CheapCtx (2*k*(n:ℝ)) t := by
  classical
  intro X p hp f L hL hf
  let x := f 0
  let y := fun i => f (axisVec i)
  let w := Function.uncurry t
  have h := Price.CostLE.pi (fun i => hp.move_cost x (y i) A) (.single x) w
  rw [piM_one, act_one, ← WithBot.coe_sum] at h
  refine h.trans ?_
  have e : Format.prod (Format.pi (fun _ : Axis k => Format.single x)) (.single x) =
      (Format.single x : Format X ((Axis k → A) × C)) := by
    ext z a b
    simp only [Format.prod_eqAt, Format.pi_eqAt, Format.single_eqAt]
    constructor
    · exact fun h hx => Prod.ext (funext fun i => h.1 i hx) (h.2 hx)
    · exact fun h => ⟨fun i hx => by rw [h hx], fun hx => by rw [h hx]⟩
  rw [e, hp.single]
  have hvec : Tariff.trivial.vec w ≤ 0 := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (Tariff.vec_trivial hw).le
  refine (add_le_add_left hvec _).trans ?_
  rw [zero_add, WithBot.coe_le_coe]
  refine (Finset.sum_le_sum (fun i _ =>
    (mul_le_mul_of_nonneg_left (logCard hn) (hp.gap_nonneg x (y i))).trans
      (mul_le_mul_of_nonneg_right (gap_le p f L hf i) (by positivity)))).trans ?_
  simp
  exact le_of_eq (by ring)

variable [Finite B] [Finite D]

/-- Apply a matrix to the center leg. -/
theorem center (h : CheapCtx r t) (m : D → C → ℚ) :
    CheapCtx r (fun a d => ∑ᶠ c, m d c * t a c) := by
  classical
  intro X p hp f L hL hf
  let F : Format X (Axis k → A) := .pi (fun i => .single (f (axisVec i)))
  let M : Matrix D C ℚ := Matrix.of m
  let I : Matrix (Axis k → A) (Axis k → A) ℚ := 1
  have hm := (hp.matrix (f 0) M).mono (Tariff.op_trivial_le M)
  have ho := ((show p.CostLE F F I 0 from .one).outer hm).eval (Function.uncurry t)
  have e : onVec (outerM I M) (Function.uncurry t) =
      Function.uncurry (fun a d => ∑ᶠ c, m d c * t a c) := by
    let := Fintype.ofFinite A
    let := Fintype.ofFinite C
    funext z
    simp only [onVec, finsum_eq_sum_of_fintype, Fintype.sum_prod_type, outerM_apply,
      I, M, Matrix.of_apply, Matrix.one_apply, Function.uncurry]
    rw [Finset.sum_eq_single z.1]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  rw [e, add_zero, add_zero] at ho
  exact ho.trans (h p hp f L hL hf)

/-- Apply axis-local matrices. -/
theorem axes (h : CheapCtx r t) (m : Axis k → B → A → ℚ) :
    CheapCtx r (fun b c => ∑ᶠ a, (∏ i, m i (b i) (a i)) * t a c) := by
  classical
  intro X p hp f L hL hf
  have hm := hp.legs (fun i => f (axisVec i)) (fun i => Matrix.of (m i))
  have ha := hm.mono (Finset.sum_nonpos (fun i _ => Tariff.op_trivial_le _))
    (.single (f 0)) (Function.uncurry t)
  rw [add_zero] at ha
  have hh := ha.trans (h p hp f L hL hf)
  have e : act (piM (fun i => Matrix.of (m i))) (Function.uncurry t) =
      Function.uncurry (fun b c => ∑ᶠ a, (∏ i, m i (b i) (a i)) * t a c) := by
    funext z
    simp only [act, piM_apply, Matrix.of_apply, Function.uncurry, finprod_eq_prod_of_fintype]
  rw [e] at hh
  exact hh

/-- Axis-local restrictions (including repetition and zero extension). -/
theorem test (h : CheapCtx r t) (g : Axis k → B → A) (P : Axis k → B → Prop)
    [∀ i, DecidablePred (P i)] :
    CheapCtx r (fun b c => if ∀ i, P i (b i) then t (fun i => g i (b i)) c else 0) := by
  classical
  convert h.axes (fun i b a => if P i b ∧ a = g i b then 1 else 0) using 1
  let := Fintype.ofFinite A
  funext b c
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_single (fun i => g i (b i))]
  · split
    · next hb => simp [hb]
    · next hb =>
        obtain ⟨i, hi⟩ := not_forall.mp hb
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun h => hi h.1)), zero_mul]
  · intro a _ ha
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (fun h => hi h.2)), zero_mul]
  · simp

theorem pull (h : CheapCtx r t) (g : Axis k → B → A) (g₀ : D → C) :
    CheapCtx r (fun b d => t (fun i => g i (b i)) (g₀ d)) := by
  classical
  let := Fintype.ofFinite C
  simpa [finsum_eq_sum_of_fintype] using
    (h.test g (fun _ _ => True)).center (fun d c => if c = g₀ d then 1 else 0)

theorem mul (h : CheapCtx r t) {v : (Axis k → B) → D → ℚ} (hv : CheapCtx s v) :
    CheapCtx (r+s) (fun a : Axis k → A × B => fun c : C × D =>
      t (fun i => (a i).1) c.1 * v (fun i => (a i).2) c.2) := by
  intro X p hp f L hL hf
  rw [add_mul, add_mul, WithBot.coe_add]
  refine le_trans ?_ (add_le_add (h p hp f L hL hf) (hv p hp f L hL hf))
  rw [← hp.prod]
  let e : ((Axis k → A × B) × C × D) ≃ ((Axis k → A) × C) × ((Axis k → B) × D) :=
    { toFun := fun acd =>
        (((fun i => (acd.1 i).1), acd.2.1), ((fun i => (acd.1 i).2), acd.2.2))
      invFun := fun p => ((fun i => (p.1.1 i, p.2.1 i)), p.1.2, p.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (p.eval_equiv e ?_ ?_).le
  case refine_2 => exact fun _ => rfl
  intro x a b
  simp only [Format.prod_eqAt, Format.pi_eqAt, Format.single_eqAt, e, Equiv.coe_fn_mk,
    Prod.ext_iff, imp_and, forall_and]
  tauto

end

theorem prod {ι : Type} [Fintype ι] {A C : ι → Type}
    [∀ i, Finite (A i)] [∀ i, Finite (C i)] {r : ι → ℝ}
    {t : ∀ i, (Axis k → A i) → C i → ℚ} (h : ∀ i, CheapCtx (r i) (t i)) :
    CheapCtx (∑ i, r i) (fun a : Axis k → ∀ i, A i => fun c : ∀ i, C i =>
      ∏ i, t i (fun j => a j i) (c i)) := by
  intro X p hp f L hL hf
  rw [Finset.sum_mul, Finset.sum_mul, WithBot.coe_sum]
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => h i p hp f L hL hf))
  rw [← hp.pi]
  let e : (Axis k → ∀ i, A i) × (∀ i, C i) ≃ (∀ i, (Axis k → A i) × C i) :=
    { toFun := fun a i => ((fun j => a.1 j i), a.2 i)
      invFun := fun a => ((fun j i => (a i).1 j), fun i => (a i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine (p.eval_equiv e ?_ ?_).le
  · intro x a b
    simp only [Format.prod_eqAt, Format.pi_eqAt, Format.single_eqAt, e, Equiv.coe_fn_mk]
    symm
    constructor
    · exact fun h i => ⟨fun j hj => congrFun (h.1 j hj) i, fun hx => congrFun (h.2 hx) i⟩
    · exact fun h => ⟨fun j hj => funext fun i => (h i).1 j hj,
        fun hx => funext fun i => (h i).2 hx⟩
  · intro a
    simp [Function.uncurry, tpi, e, finprod_eq_prod_of_fintype]

end CheapCtx

namespace Cheap

section
variable [Finite A] {r s : ℝ} {t : (Axis k → A) → ℚ}

theorem iff_ctx : Cheap r t ↔ CheapCtx r (fun a (_ : Unit) => t a) := by
  unfold Cheap CheapCtx
  apply forall_congr' ; intro X
  apply forall_congr' ; intro p
  repeat' (apply forall_congr'; intro)
  apply iff_of_eq
  congr 1
  refine p.eval_equiv (Equiv.prodPUnit (Axis k → A)).symm ?_ ?_
  case refine_2 => exact fun _ => rfl
  exact fun _ _ _ => and_iff_left (Format.eqAt_refl ..)

theorem mono (h : Cheap r t) (hs : r ≤ s) : Cheap s t :=
  iff_ctx.mpr ((iff_ctx.mp h).mono hs)

theorem zero : Cheap r (fun _ : Axis k → A => 0) :=
  iff_ctx.mpr .zero

theorem smul (h : Cheap r t) (x : ℚ) : Cheap r (fun a => x * t a) :=
  iff_ctx.mpr ((iff_ctx.mp h).smul x)

theorem sum {ι : Type} [Fintype ι] {w : ι → (Axis k → A) → ℚ}
    (h : ∀ i, Cheap r (w i)) {n : ℕ} (hn : Fintype.card ι ≤ 2 ^ n) :
    Cheap (r + 2*k*n) (fun a => ∑ i, w i a) :=
  iff_ctx.mpr (CheapCtx.sum (fun i => iff_ctx.mp (h i)) hn)

theorem star {n : ℕ} (hn : Nat.card A ≤ 2 ^ n) : Cheap (2*k*(n:ℝ)) t :=
  iff_ctx.mpr (.star hn)

variable [Finite B]

theorem axes (h : Cheap r t) (m : Axis k → B → A → ℚ) :
    Cheap r (fun b => ∑ᶠ a, (∏ i, m i (b i) (a i)) * t a) :=
  iff_ctx.mpr ((iff_ctx.mp h).axes m)

theorem test (h : Cheap r t) (g : Axis k → B → A) (P : Axis k → B → Prop)
    [∀ i, DecidablePred (P i)] :
    Cheap r (fun b => if ∀ i, P i (b i) then t (fun i => g i (b i)) else 0) :=
  iff_ctx.mpr ((iff_ctx.mp h).test g P)

theorem pull (h : Cheap r t) (g : Axis k → B → A) :
    Cheap r (fun b => t (fun i => g i (b i))) :=
  iff_ctx.mpr ((iff_ctx.mp h).pull g id)

theorem mul (h : Cheap r t) {v : (Axis k → B) → ℚ} (hv : Cheap s v) :
    Cheap (r+s) (fun a : Axis k → A × B => t (fun i => (a i).1) * v (fun i => (a i).2)) :=
  iff_ctx.mpr (((iff_ctx.mp h).mul (iff_ctx.mp hv)).pull (fun _ => id) (fun _ => ((),())))

end

theorem prod {ι : Type} [Fintype ι] {A : ι → Type} [∀ i, Finite (A i)] {r : ι → ℝ}
    {t : ∀ i, (Axis k → A i) → ℚ} (h : ∀ i, Cheap (r i) (t i)) :
    Cheap (∑ i, r i) (fun a : Axis k → ∀ i, A i => ∏ i, t i (fun j => a j i)) :=
  iff_ctx.mpr ((CheapCtx.prod (fun i => iff_ctx.mp (h i))).pull
    (fun _ => id) (fun _ _ => ()))

end Cheap

end
end OAI.Geometry.Langlands.EF
