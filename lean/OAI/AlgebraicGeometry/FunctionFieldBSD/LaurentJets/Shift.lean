module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Resize

/-!
# Shifting exponents, division and support projections
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}


variable {D : Dir} {m : ℤ}

/-- Translate exponents and then crop. -/
def shift (a b : ℤ) : Jet k S d w →ₗ[k] Jet k S d w :=
  assemble (fun i j ↦ cf (i-a) (j-b)) fun z ↦ by
    obtain ⟨m,hm⟩ := z.bdd_cf
    exact ⟨m+b, fun _ _ _ he ↦ le_sub_iff_add_le.mp (hm _ _ he)⟩

lemma cf_shift (a b : ℤ) (hp : Box d w i j) (z : Jet k S d w) :
    cf i j (shift a b z) = cf (i-a) (j-b) z :=
  cf_assemble _ _ hp z

lemma Bound.shift (h : z.Bound D m) (a b : ℤ) :
    (shift a b z).Bound D (m + D.wt a b) := by
  intro i j he
  rw [cf_shift _ _ (cf_box he)] at he
  have := h he
  cases D <;> simp only [Dir.wt] at * <;> omega

lemma mono_mul_shift (hp : Pos w i j)
    (h : ∀ a b, cf a b z ≠ 0 → Pos w (a-i) (b-j)) :
    mono i j * shift (-i) (-j) z = z := by
  refine ext_box fun a b hab ↦ ?_
  rw [cf_mono_mul hp hab]
  by_cases hb : Box d w (a-i) (b-j)
  · rw [cf_shift _ _ hb]; simp
  rw [cf_zero_of_not_box hb]
  symm
  by_contra he
  exact hb (hab.of_sub (h _ _ he) (by simpa))

lemma e_pow_mul_shift {a : ℕ} (h : z.X a) :
    e^a * shift (-a) a z = z := by
  rw [e_pow]
  conv_lhs => rhs; arg 1; arg 2; rw [← neg_neg (a : ℤ)]
  apply mono_mul_shift (by unfold Pos; omega)
  intro i j he
  have := h he
  have := (cf_box he).pos
  simp only [Dir.wt, Pos] at *
  omega

lemma x_pow_mul_shift {a : ℕ} {z : Jet k S d} (h : z.X a) :
    x^a * shift (-a) 0 z = z := by
  rw [x_pow]
  exact mono_mul_shift (j := 0) (by simp)
    fun i j he ↦ pos_none.mpr (sub_nonneg.mpr (h he))

lemma e_pow_dvd {a : ℕ} : e^a ∣ z ↔ z.X a := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [e_pow]
    exact Bound.mul_X_right bound_mono _
  · exact fun h ↦ ⟨_, (e_pow_mul_shift h).symm⟩

lemma x_pow_dvd {a : ℕ} {z : Jet k S d} : x^a ∣ z ↔ z.X a := by
  constructor
  · rintro ⟨u,rfl⟩
    rw [x_pow]
    exact Bound.mul_X_right bound_mono _
  · exact fun h ↦ ⟨_, (x_pow_mul_shift h).symm⟩

lemma x_pow_mul_eq_zero {a : ℕ} {z : Jet k S d} :
    x^a * z = 0 ↔ z.X ((d : ℤ)-a) := by
  constructor
  · intro h i j he
    change (d : ℤ)-a ≤ i
    by_contra! hn
    have hp : Box d none (i+a) j :=
      box_none.mpr ⟨add_nonneg (cf_box he).1 (by omega), by omega⟩
    have hx := cf_x_pow_mul a hp z
    rw [h, map_zero, add_sub_cancel_right] at hx
    exact he hx.symm
  · intro h
    exact ((X_x.pow a).mul h).vanish (by omega)

lemma x_pow_mul_eq_iff_cut {d' a : ℕ} (hd : d'+a = d) (z z' : Jet k S d) :
    x^a * z = x^a * z' ↔ cut (by omega : d' ≤ d) z = cut (by omega : d' ≤ d) z' := by
  rw [← sub_eq_zero, ← mul_sub, x_pow_mul_eq_zero,
    show (d : ℤ)-a = d' by omega, ← cut_eq_zero (by omega : d' ≤ d), map_sub, sub_eq_zero]

lemma t_mul_shift {a : ℕ} (h : z.Hor a) : t a * shift 0 (-a) z = z := by
  apply mono_mul_shift (i := 0) (j := a) (by unfold Pos; omega)
  intro i j he
  have := h he
  have := (cf_box he).pos
  simp only [Dir.wt, Pos] at *
  omega

lemma t_dvd {b a : ℕ} {z : Band k S d b} : t a ∣ z ↔ z.Hor a :=
  ⟨by rintro ⟨_,rfl⟩; exact hor_t.mul_right (hor_band _), fun h ↦ ⟨_, (t_mul_shift h).symm⟩⟩

section Mask
open scoped Classical
variable (P : ℤ → ℤ → Prop)

/-- Keep a chosen region of coefficients. -/
def mask : Jet k S d w →ₗ[k] Jet k S d w :=
  assemble (fun i j ↦ if P i j then cf i j else 0) fun z ↦ by
    obtain ⟨m,hm⟩ := z.bdd_cf
    refine ⟨m, fun i j _ he ↦ ?_⟩
    dsimp only at he
    split_ifs at he
    · exact hm _ _ he
    · exact (he rfl).elim

lemma cf_mask [Decidable (P i j)] (z : Jet k S d w) :
    cf i j (mask P z) = if P i j then cf i j z else 0 := by
  by_cases hp : Box d w i j
  · rw [mask, cf_assemble _ _ hp]
    split_ifs <;> rfl
  rw [cf_zero_of_not_box hp, cf_zero_of_not_box hp, ite_self]

lemma cf_mask_ne (h : cf i j (mask P z) ≠ 0) : P i j ∧ cf i j z ≠ 0 := by
  rw [cf_mask] at h
  split_ifs at h with hp
  · exact ⟨hp,h⟩
  · exact (h rfl).elim

lemma Bound.mask (h : z.Bound D m) : (mask P z).Bound D m :=
  fun _ _ he ↦ h (cf_mask_ne P he).2

end Mask
end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
