module

public import OAI.NumberTheory.BSD.C14.Signed.Key
public import OAI.NumberTheory.ShaFiniteness.Flags.Prob
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C14.Signed
open ShaFiniteness
open scoped BigOperators

variable {A B C : Type*}

section

def pdf (f : A → B) (b : B) : ℝ := frac (fun a => f a = b)

def Uniform (f : A → B) : Prop := ∀ b, pdf f b = (Nat.card B : ℝ)⁻¹


lemma Uniform.pre {f : A → B} (h : Uniform f) (e : C ≃ A) :
    Uniform (f ∘ e) := fun b =>
  (frac_equiv e (fun a => f a = b)).trans (h b)

lemma Uniform.map {f : A → B} (h : Uniform f) (e : B ≃ C) :
    Uniform (e ∘ f) := by
  intro c
  rw [← Nat.card_congr e]
  exact (frac_congr (fun a => e.eq_symm_apply.symm)).trans (h _)

variable [Fintype A]

lemma frac_eq (p : A → Prop) [DecidablePred p] :
    frac p = 𝔼 a, if p a then (1 : ℝ) else 0 := by
  rw [frac_sum, ← Finset.sum_div, Finset.expect_eq_sum_div_card, Finset.card_univ,
    Nat.card_eq_fintype_card]

lemma pdf_eq [DecidableEq B] (f : A → B) (b : B) :
    pdf f b = 𝔼 a, if f a = b then (1 : ℝ) else 0 := frac_eq _

variable [Fintype B]

lemma expect_comp (f : A → B) (g : B → ℝ) :
    𝔼 a, g (f a) = ∑ b, pdf f b * g b := by
  classical
  simp_rw [pdf_eq, Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  simp [ite_mul]

variable [Nonempty A]

lemma sum_pdf (f : A → B) : ∑ b, pdf f b = 1 := by
  simpa using (expect_comp f (fun _ => 1)).symm

lemma uniform_of_symm {f : A → B}
    (h : ∀ b c : B, ∃ e : A ≃ A, ∀ a, f (e a) = b ↔ f a = c) : Uniform f := by
  intro c
  have eq (b) : pdf f b = pdf f c := by
    obtain ⟨e, he⟩ := h b c
    exact (frac_equiv e (fun a => f a = b)).symm.trans (frac_congr he)
  have : Nonempty B := ⟨c⟩
  rw [Nat.card_eq_fintype_card, ← one_div, eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm]
  calc
    _ = ∑ _b : B, pdf f c := by simp
    _ = ∑ b, pdf f b := Finset.sum_congr rfl (fun b _ => (eq b).symm)
    _ = 1 := sum_pdf _

lemma exists_uniform (h : Nat.card B ∣ Nat.card A) :
    ∃ f : A → B, Uniform f := by
  classical
  obtain ⟨k, hk⟩ := h
  obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card A = Nat.card (B × Fin k) by
    simpa [Nat.card_prod] using hk)
  refine ⟨Prod.fst ∘ e, Uniform.pre ?_ e⟩
  have := Nonempty.map e inferInstance
  refine uniform_of_symm (fun b c => ⟨Equiv.prodCongr (Equiv.swap c b) (Equiv.refl _), ?_⟩)
  intro a
  change Equiv.swap c b a.1 = b ↔ _
  rw [← Equiv.eq_symm_apply]
  simp

lemma repair (h : Nat.card B ∣ Nat.card A) (f : A → B) :
    ∃ g : A → B, Uniform g ∧ frac (fun a => f a ≠ g a) ≤
      ∑ b, |pdf f b - (Nat.card B : ℝ)⁻¹| := by
  classical
  obtain ⟨g, (hg : Uniform g), opt⟩ := Set.exists_min_image {g | Uniform g}
    (fun g => frac (fun a => f a ≠ g a)) (Set.toFinite _) (exists_uniform h)
  refine ⟨g, hg, ?_⟩
  have pair (x y : A) (hx : f x ≠ g x) (hy : f y ≠ g y) (eq : f x = g y) : False := by
    refine (opt _ (hg.pre (Equiv.swap x y))).not_gt ?_
    rw [frac_eq, frac_eq]
    apply Finset.expect_lt_expect
    · intro a _
      by_cases ax : a = x
      · rw [ax, ite_eq_left hx]; split <;> norm_num
      by_cases ay : a = y
      · rw [ay, ite_eq_left hy]; split <;> norm_num
      simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ax ay, le_refl]
    · refine ⟨x, Finset.mem_univ _, ?_⟩
      rw [ite_eq_left hx]
      simp [eq]
  let w (b : B) : ℝ := if ∃ a, f a ≠ g a ∧ f a = b then 1 else 0
  have count (a : A) : (if f a ≠ g a then (1 : ℝ) else 0) = w (f a) - w (g a) := by
    by_cases ha : f a = g a
    · simp [ha]
    have wf : w (f a) = 1 := ite_eq_left ⟨a, ha, rfl⟩
    have wg : w (g a) = 0 := ite_eq_right (by rintro ⟨x, hx, e⟩; exact pair x a hx ha e)
    rw [ite_eq_left ha, wf, wg, sub_zero]
  rw [frac_eq]
  simp_rw [count]
  rw [Finset.expect_sub_distrib, expect_comp, expect_comp, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro b _
  rw [← sub_mul, hg b]
  unfold w; split
  · rw [mul_one]; exact le_abs_self _
  · rw [mul_zero]; exact abs_nonneg _

def loss (f : A → B) : ℝ := ∑ b, |pdf f b - (Nat.card B : ℝ)⁻¹|

omit [Fintype A] [Nonempty A] in
lemma loss_map (f : A → B) (e : B ≃ B) : loss (e ∘ f) = loss f :=
  (Fintype.sum_equiv e _ _ (fun b => by
    have : pdf (e ∘ f) (e b) = pdf f b :=
      frac_congr (fun _ => e.injective.eq_iff)
    rw [this])).symm

lemma loss_sq_le (f : A → B) :
    loss f ^ 2 ≤ Nat.card B * ((𝔼 a, pdf f (f a)) - (Nat.card B : ℝ)⁻¹) := by
  rw [expect_comp]
  let m : ℝ := (Nat.card B : ℝ)⁻¹
  have : Nonempty B := Nonempty.map f inferInstance
  have inv : (Fintype.card B : ℝ) * m = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  calc
    _ ≤ (Fintype.card B : ℝ) * ∑ b, (pdf f b - m)^2 := by
      simpa [loss, m] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : B => (1 : ℝ)) (fun b => |pdf f b - m|)
    _ = _ := by
      rw [← Nat.card_eq_fintype_card]
      congr 1
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, sum_pdf]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq m, ← mul_assoc, inv]
      simp only [sq]
      dsimp [m]
      ring

end

lemma uniform_add [AddGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (f : A → B)
    (add : ∀ a b, f (a + b) = f a + f b) (surj : Function.Surjective f) : Uniform f :=
  uniform_of_symm (fun b c => by
    obtain ⟨a, ha⟩ := surj (b - c)
    refine ⟨Equiv.addRight a, fun x => ?_⟩
    change f (x + a) = _ ↔ _
    rw [add, ha, ← eq_sub_iff_add_eq, sub_sub_cancel])

variable {u : Param}

def parity (x : u.Box) (i : Fin u.d) : ZMod 2 := ↑(x i).val

lemma parity_uniform (u : Param) : Uniform (@parity u) := by
  have even : 2 ∣ u.W := by
    rw [u.W_dyadic]
    exact dvd_pow_self _ (mul_pos (by decide) u.t_pos).ne'
  apply uniform_add
  · intro x y
    funext i
    simp only [parity, Pi.add_apply, Fin.val_add]
    have cast (z : ℕ) : ((z % u.W : ℕ) : ZMod 2) = z := by
      conv_rhs => rw [← Nat.mod_add_div z u.W]
      rw [Nat.cast_add, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr even, zero_mul, add_zero]
    rw [cast, Nat.cast_add]
  · intro b
    refine ⟨fun i => ⟨(b i).val, lt_of_lt_of_le (b i).val_lt (Nat.le_of_dvd u.W_pos even)⟩, ?_⟩
    funext i
    exact ZMod.natCast_zmod_val (b i)

lemma horiz_uniform {x y : u.Box} (h : parity x ≠ parity y) :
    Uniform (fun r : Key u => horiz r x - horiz r y) := by
  simp only [horiz, ← Finset.sum_sub_distrib, ← sub_smul]
  apply uniform_add
  · intros; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  · obtain ⟨i, hi⟩ : ∃ i, parity x i ≠ parity y i :=
      not_forall.mp fun e => h (funext e)
    let z : ℤ := (x i : ℤ) - (y i : ℤ)
    have odd : Odd z := by
      apply Int.not_even_iff_odd.mp
      intro he
      have cast : (z : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using even_iff_two_dvd.mp he)
      rw [show z = _ - _ from rfl, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at cast
      exact hi (sub_eq_zero.mp cast)
    obtain ⟨a, b, e⟩ : IsCoprime z (u.D : ℤ) := by
      rw [u.D_dyadic, Nat.cast_pow, Nat.cast_ofNat]
      obtain ⟨k, hk⟩ := odd
      exact IsCoprime.pow_right ⟨1, -k, by rw [hk]; ring⟩
    intro c
    refine ⟨fun j => if j = i then a • c else 0, ?_⟩
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change z • a • c = c
    rw [← mul_smul, mul_comm, eq_sub_iff_add_eq.mpr e, sub_smul, one_smul, mul_smul]
    have dz : (u.D : ℤ) • c = 0 := by
      apply Prod.ext
      · rw [Prod.smul_fst, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl
      · rw [Prod.smul_snd, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]; rfl
    rw [dz, smul_zero, sub_zero]

lemma horiz_collision (u : Param) :
    𝔼 r : Key u, 𝔼 x, pdf (horiz r) (horiz r x) ≤
      (Nat.card u.Γ : ℝ)⁻¹ + ((2 : ℝ) ^ u.d)⁻¹ := by
  classical
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  simp_rw [pdf_eq]
  rw [Finset.expect_comm]
  calc
    _ ≤ 𝔼 y : u.Box, ((Nat.card u.Γ : ℝ)⁻¹ +
        if parity y = parity x then (1 : ℝ) else 0) := by
      apply Finset.expect_le_expect
      intro y _
      split
      · apply Finset.expect_le Finset.univ_nonempty
        intro r _
        have : (0 : ℝ) ≤ (Nat.card u.Γ : ℝ)⁻¹ := by positivity
        split <;> linarith
      · rename_i h
        rw [add_zero]
        exact le_of_eq (by simpa [pdf_eq, sub_eq_zero] using horiz_uniform h 0)
    _ = _ := by
      rw [Finset.expect_add_distrib, ← pdf_eq, parity_uniform, Nat.card_fun]
      simp [ZMod.card]

lemma loss_small (u : Param) :
    𝔼 r : Key u, loss (horiz r) ^ 2 ≤ u.P ^ (-400000 : ℝ) := by
  refine le_trans (Finset.expect_le_expect (fun r _ => loss_sq_le (horiz r))) ?_
  rw [← Finset.mul_expect, Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty]
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (horiz_collision u)) (by positivity)) ?_
  rw [u.card_Γ, Nat.cast_pow]
  money

/-- Keys with near-perfect repair. -/
def GoodKey (r : Key u) : Prop := loss (horiz r) ≤ u.P ^ (-100000 : ℝ)

lemma bad_keys (u : Param) :
    frac (fun r : Key u => ¬ GoodKey r) ≤ u.P ^ (-100000 : ℝ) := by
  classical
  have t : 0 < u.P ^ (-100000 : ℝ) := Real.rpow_pos_of_pos u.P_pos _
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos t)
  refine le_trans ?_ (le_trans (loss_small u) (by money))
  rw [frac_eq, Finset.expect_mul]
  apply Finset.expect_le_expect
  intro r _
  split
  · rename_i h
    rw [one_mul]
    exact sq_le_sq' (by linarith [lt_of_not_ge h]) (lt_of_not_ge h).le
  · rw [zero_mul]; positivity

lemma key_dvd (u : Param) : Nat.card u.Γ ∣ Nat.card u.Box := by
  rw [u.card_Γ, Param.Box, Nat.card_fun, Nat.card_fin, Nat.card_fin, u.D_dyadic, u.W_dyadic,
    ← pow_mul, ← pow_mul]
  apply pow_dvd_pow
  money

lemma twins_horiz {r s : Key u} (h : Twins r s) :
    ∃ e : u.Γ ≃ u.Γ, e ∘ horiz r = horiz s := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.toEquiv, ?_⟩
  funext x
  change e (horiz _ _) = horiz _ _
  simp only [horiz, map_sum, map_zsmul, he]

lemma goodKey_twins {r s : Key u} (h : Twins r s) : GoodKey r ↔ GoodKey s := by
  obtain ⟨e, he⟩ := twins_horiz h
  rw [GoodKey, GoodKey, ← he, loss_map]

def rep (r : Key u) := (Quotient.mk (twinSetoid u) r).out

lemma rep_twins (r : Key u) : Twins (rep r) r :=
  @Quotient.exact _ (twinSetoid u) _ _ (Quotient.out_eq _)

def recode (r : Key u) := (twins_horiz (rep_twins r)).choose

def raw (r : Key u) := (repair (key_dvd u) (horiz r)).choose

/-- Balanced reading of a box, with partition invariant on twins. -/
def repaired (r : Key u) : u.Box → u.Γ := recode r ∘ raw (rep r)

lemma repaired_uniform (r : Key u) : Uniform (repaired r) :=
  (repair (key_dvd u) (horiz (rep r))).choose_spec.1.map _

lemma repaired_twins {r s : Key u} (h : Twins r s) :
    ∃ e : u.Γ ≃ u.Γ, e ∘ repaired r = repaired s := by
  have eq : rep r = rep s := congrArg Quotient.out (Quotient.sound h)
  refine ⟨(recode r).symm.trans (recode s), ?_⟩
  funext x
  simp [repaired, eq]

lemma repaired_error {r : Key u} (h : GoodKey r) :
    frac (fun x => horiz r x ≠ repaired r x) ≤ u.P ^ (-100000 : ℝ) := by
  have eq : recode r ∘ horiz (rep r) = horiz r :=
    (twins_horiz (rep_twins r)).choose_spec
  rw [← eq]
  calc
    _ = frac (fun x => horiz (rep r) x ≠ raw (rep r) x) :=
      frac_congr (fun _ => not_congr (recode r).injective.eq_iff)
    _ ≤ loss (horiz (rep r)) := (repair (key_dvd u) _).choose_spec.2
    _ ≤ _ := (goodKey_twins (rep_twins r)).mpr h

end OAI.NumberTheory.BSD.C14.Signed
