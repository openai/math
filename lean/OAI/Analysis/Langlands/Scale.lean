module

public import OAI.Analysis.Langlands.GrowthBasic

/-!
# Growth relative to a scale

Cf. Paper 7, `R:scale`. Typically `Huge s`; then

* `Moderate s x`: `|x| ≤ s ^ n` for some standard `n`,
* `Negligible s x`: `|x| ≤ s ^ (-n)` for every standard `n`,
* `Subpower s x`: `|x| ≤ s ^ δ` for every standard `δ > 0`.

These definitions work at any `s`: invariant under replacing `s` with `|s|`; if
`Limited s`, moderate = subpower = limited and negligible = infinitesimal.
-/

@[expose] public section

namespace OAI.Analysis.Langlands

section Ring

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y z s t : K}

/-- Bounded by polynomial growth in `s`. -/
def Moderate (s x : K) : Prop := ∃ n : ℕ, x ≼ₙ s ^ n

/-- Infinitesimal even multiplied by every power of `s`. -/
def Negligible (s x : K) : Prop := ∀ n : ℕ, Infinitesimal (x * s ^ n)

/-- `t` dominates any power of `s`. No sign condition; implies that `t` is unlimited. -/
def PowerGap (s t : K) : Prop := ∀ n : ℕ, s ^ n ≺ₙ t

/-- Bounded by sub-power growth in `s`. -/
def Subpower (s x : K) : Prop := Limited x ∨ PowerGap x s

lemma not_moderate : ¬ Moderate s x ↔ PowerGap s x := by simp [Moderate, PowerGap]

lemma not_powerGap : ¬ PowerGap s x ↔ Moderate s x := by rw [← not_moderate, not_not]

/-! ### Moderate -/

lemma LeO.moderate (h : x ≼ₙ y) : Moderate y x := ⟨1, by simpa⟩
lemma Limited.moderate (h : Limited x) : Moderate s x := ⟨0, by rw [pow_zero]; exact h⟩

lemma Moderate.mono (hy : Moderate s y) (h : x ≼ₙ y) : Moderate s x :=
  hy.imp fun _ g => h.trans g

@[simp] lemma moderate_self : Moderate s s := LeO.rfl.moderate
@[simp] lemma moderate_zero : Moderate s 0 := limited_zero.moderate
@[simp] lemma moderate_one : Moderate s 1 := limited_one.moderate
@[simp] lemma moderate_neg : Moderate s (-x) ↔ Moderate s x := by simp [Moderate]
@[simp] lemma moderate_abs : Moderate s |x| ↔ Moderate s x := by simp [Moderate]

lemma Moderate.abs (h : Moderate s x) : Moderate s |x| := moderate_abs.mpr h
lemma Moderate.neg (h : Moderate s x) : Moderate s (-x) := moderate_neg.mpr h

lemma Moderate.of_abs_le (hy : Moderate s y) (h : |x| ≤ |y|) : Moderate s x :=
  hy.mono (leO_of_abs_le h)
lemma Moderate.of_le (hy : Moderate s y) (hx : 0 ≤ x) (h : x ≤ y) : Moderate s x :=
  hy.mono (leO_of_le hx h)

lemma leO_total (x y : K) : x ≼ₙ y ∨ y ≼ₙ x := le_total _ _

lemma moderate_total (s t : K) : Moderate s t ∨ Moderate t s :=
  (leO_total t s).imp LeO.moderate LeO.moderate

lemma Moderate.add (hx : Moderate s x) (hy : Moderate s y) : Moderate s (x + y) := by
  rcases leO_total x y with h | h
  · exact hy.mono (h.add .rfl)
  · exact hx.mono (LeO.rfl.add h)

lemma Moderate.sub (hx : Moderate s x) (hy : Moderate s y) : Moderate s (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma Moderate.mul (hx : Moderate s x) (hy : Moderate s y) : Moderate s (x * y) := by
  obtain ⟨n, h⟩ := hx
  obtain ⟨m, g⟩ := hy
  exact ⟨n + m, pow_add s n m ▸ h.mul g⟩

lemma Moderate.pow (hx : Moderate s x) (n : ℕ) : Moderate s (x ^ n) := by
  obtain ⟨m, h⟩ := hx
  exact ⟨m * n, pow_mul s m n ▸ h.pow n⟩

lemma Moderate.trans (h : Moderate s t) (g : Moderate t x) : Moderate s x := by
  obtain ⟨n, hx⟩ := g
  exact (h.pow n).mono hx

lemma Moderate.limited (h : Moderate s x) (g : Limited s) : Limited x := by
  obtain ⟨n, hx⟩ := h
  exact (g.pow n).mono hx

lemma Limited.moderate_iff (h : Limited s) : Moderate s x ↔ Limited x :=
  ⟨(·.limited h), Limited.moderate⟩

lemma Huge.moderate_iff (h : Huge s) : Moderate s x ↔ ∃ n : ℕ, |x| ≤ s ^ n := by
  constructor
  · rintro ⟨n, g⟩
    have hm : s ^ n ≺ₙ s ^ (n + 1) := by
      simpa [pow_succ] using
        (LeO.refl (s ^ n)).mul_ltO h.one_ltO (pow_ne_zero n h.pos.ne')
    exact ⟨_, ((abs_ltO.mpr (g.trans_lt hm)).lt (pow_nonneg h.pos.le _)).le⟩
  · rintro ⟨n, g⟩
    exact ⟨n, leO_of_abs_le (g.trans (le_abs_self _))⟩

/-! ### Power gaps -/

lemma PowerGap.ltO (h : PowerGap s t) : s ≺ₙ t := pow_one s ▸ h 1
lemma PowerGap.moderate (h : PowerGap s t) : Moderate t s := h.ltO.le.moderate
lemma PowerGap.not_limited (h : PowerGap s t) : ¬ Limited t :=
  not_leO.mpr (pow_zero s ▸ h 0)
lemma PowerGap.not_moderate (h : PowerGap s t) : ¬ Moderate s t := Langlands.not_moderate.mpr h

lemma PowerGap.mono_left (h : PowerGap s t) (g : Moderate s x) : PowerGap x t :=
  Langlands.not_moderate.mp fun hx => h.not_moderate (g.trans hx)
lemma PowerGap.mono_right (h : PowerGap s t) (g : Moderate x t) : PowerGap s x :=
  Langlands.not_moderate.mp fun hx => h.not_moderate (hx.trans g)
lemma PowerGap.trans (h : PowerGap s t) (g : PowerGap t x) : PowerGap s x :=
  h.mono_right g.moderate

/-! ### Subpower -/

lemma Limited.subpower (h : Limited x) : Subpower s x := .inl h
lemma PowerGap.subpower (h : PowerGap x s) : Subpower s x := .inr h
lemma Subpower.moderate (h : Subpower s x) : Moderate s x :=
  Or.elim h Limited.moderate PowerGap.moderate

lemma Subpower.trans_moderate (h : Subpower s x) (g : Moderate x y) : Subpower s y := by
  rcases h with h | h
  · exact (g.limited h).subpower
  · exact (h.mono_left g).subpower

lemma Moderate.trans_subpower (h : Moderate s x) (g : Subpower x y) : Subpower s y :=
  Or.elim g Limited.subpower fun p => (p.mono_right h).subpower

lemma Subpower.mono (hy : Subpower s y) (h : x ≼ₙ y) : Subpower s x :=
  hy.trans_moderate h.moderate

@[simp] lemma subpower_zero : Subpower s 0 := limited_zero.subpower
@[simp] lemma subpower_one : Subpower s 1 := limited_one.subpower
@[simp] lemma subpower_neg : Subpower s (-x) ↔ Subpower s x :=
  ⟨(·.mono (leO_neg.mpr .rfl)), (·.mono (neg_leO.mpr .rfl))⟩
@[simp] lemma subpower_abs : Subpower s |x| ↔ Subpower s x :=
  ⟨(·.mono (leO_abs.mpr .rfl)), (·.mono (abs_leO.mpr .rfl))⟩

lemma Subpower.abs (h : Subpower s x) : Subpower s |x| := subpower_abs.mpr h
lemma Subpower.neg (h : Subpower s x) : Subpower s (-x) := subpower_neg.mpr h

lemma Subpower.add (hx : Subpower s x) (hy : Subpower s y) : Subpower s (x + y) := by
  rcases leO_total x y with h | h
  · exact hy.mono (h.add .rfl)
  · exact hx.mono (LeO.rfl.add h)

lemma Subpower.sub (hx : Subpower s x) (hy : Subpower s y) : Subpower s (x - y) :=
  sub_eq_add_neg x y ▸ hx.add hy.neg

lemma Subpower.mul (hx : Subpower s x) (hy : Subpower s y) : Subpower s (x * y) := by
  rcases moderate_total x y with h | h
  · exact hx.trans_moderate (moderate_self.mul h)
  · exact hy.trans_moderate (h.mul moderate_self)

lemma Subpower.pow (hx : Subpower s x) (n : ℕ) : Subpower s (x ^ n) :=
  hx.trans_moderate (moderate_self.pow n)

lemma Limited.subpower_iff (h : Limited s) : Subpower s x ↔ Limited x :=
  ⟨(·.moderate.limited h), Limited.subpower⟩

lemma subpower_iff_powerGap (h : ¬ Limited s) : Subpower s x ↔ PowerGap x s := by
  refine ⟨?_, PowerGap.subpower⟩
  rintro (hx | hx)
  · exact not_moderate.mp (fun hy => h (hy.limited hx))
  · exact hx

lemma Huge.subpower_iff (h : Huge s) : Subpower s x ↔ ∀ n : ℕ, |x| ^ n ≤ s := by
  rw [subpower_iff_powerGap h.not_limited]
  constructor
  · intro g n
    rw [← abs_pow]
    exact ((abs_ltO.mpr (g n)).lt h.pos.le).le
  · intro g n
    apply not_leO.mp
    intro hbad
    have hn := hbad.pow 2
    rw [← pow_mul, sq] at hn
    have hge : x ^ (n * 2) ≼ₙ s :=
      leO_of_abs_le ((abs_pow x (n * 2) ▸ g (n * 2)).trans (le_abs_self s))
    have hlt : s ≺ₙ s * s := by
      simpa using h.one_ltO.mul_leO (LeO.refl s) h.pos.ne'
    exact not_leO.mpr hlt (hn.trans hge)

/-! ### Negligible -/

lemma Negligible.infinitesimal (h : Negligible s x) : Infinitesimal x := by simpa using h 0
lemma Negligible.limited (h : Negligible s x) : Limited x := h.infinitesimal.limited
lemma Negligible.subpower (h : Negligible s x) : Subpower s x := h.limited.subpower
lemma Negligible.moderate (h : Negligible s x) : Moderate s x := h.limited.moderate

lemma Negligible.mono (hy : Negligible s y) (h : x ≼ₙ y) : Negligible s x :=
  fun n => (hy n).mono (h.mul .rfl)

@[simp] lemma negligible_zero : Negligible s 0 := by simp [Negligible]
@[simp] lemma not_negligible_one : ¬ Negligible s 1 :=
  fun h => not_infinitesimal_one h.infinitesimal
@[simp] lemma negligible_neg : Negligible s (-x) ↔ Negligible s x :=
  ⟨(·.mono (leO_neg.mpr .rfl)), (·.mono (neg_leO.mpr .rfl))⟩
@[simp] lemma negligible_abs : Negligible s |x| ↔ Negligible s x :=
  ⟨(·.mono (leO_abs.mpr .rfl)), (·.mono (abs_leO.mpr .rfl))⟩

lemma Negligible.abs (h : Negligible s x) : Negligible s |x| := negligible_abs.mpr h
lemma Negligible.neg (h : Negligible s x) : Negligible s (-x) := negligible_neg.mpr h

lemma Negligible.add (hx : Negligible s x) (hy : Negligible s y) :
    Negligible s (x + y) :=
  fun n => add_mul x y (s ^ n) ▸ (hx n).add (hy n)

lemma Negligible.sub (hx : Negligible s x) (hy : Negligible s y) :
    Negligible s (x - y) :=
  fun n => sub_mul x y (s ^ n) ▸ (hx n).sub (hy n)

lemma Negligible.mul_moderate (hx : Negligible s x) (hy : Moderate s y) :
    Negligible s (x * y) := by
  obtain ⟨m, h⟩ := hy
  intro n
  have g := hx (m + n)
  rw [pow_add, ← mul_assoc] at g
  exact g.mono ((LeO.rfl.mul h).mul .rfl)

lemma Moderate.mul_negligible (hx : Moderate s x) (hy : Negligible s y) :
    Negligible s (x * y) :=
  mul_comm x y ▸ hy.mul_moderate hx

lemma Moderate.of_negligible (h : Moderate s t) (hx : Negligible s x) : Negligible t x :=
  fun n => (hx.mul_moderate (h.pow n)).infinitesimal

lemma Limited.negligible_iff (h : Limited s) : Negligible s x ↔ Infinitesimal x :=
  ⟨Negligible.infinitesimal, fun g n => g.mul_limited (h.pow n)⟩

end Ring

section Field

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {x y s : K}

/-! ### Inversion -/

lemma negligible_iff (hx : x ≠ 0) : Negligible s x ↔ ¬ Moderate s x⁻¹ := by
  rw [not_moderate]
  unfold Negligible PowerGap
  apply forall_congr'
  intro n
  rw [mul_comm, ← div_inv_eq_mul, infinitesimal_div (inv_ne_zero hx)]

lemma negligible_inv (hx : x ≠ 0) : Negligible s x⁻¹ ↔ ¬ Moderate s x := by
  rw [negligible_iff (inv_ne_zero hx), inv_inv]

lemma moderate_inv (hx : ¬ Negligible s x) : Moderate s x⁻¹ :=
  not_not.mp fun h => hx <| (negligible_iff (fun h0 : x = 0 => hx (h0 ▸ negligible_zero))).mpr h

lemma Moderate.div (hx : Moderate s x) (hy : ¬ Negligible s y) : Moderate s (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul (moderate_inv hy)

lemma Negligible.div (hx : Negligible s x) (hy : ¬ Negligible s y) :
    Negligible s (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul_moderate (moderate_inv hy)

lemma Huge.negligible_iff (h : Huge s) :
    Negligible s x ↔ ∀ n : ℕ, |x| ≤ (s ^ n)⁻¹ := by
  constructor
  · intro g n
    have hsn := pow_pos h.pos n
    rw [← one_div, le_div_iff₀ hsn]
    have h' := (g n).abs
    rw [abs_mul, abs_of_pos hsn] at h'
    exact (LtO.lt h' zero_le_one).le
  · intro g n
    have hn : Limited (|x| * s ^ (n + 1)) := by
      apply limited_one.of_le (mul_nonneg (abs_nonneg _) (pow_nonneg h.pos.le _))
      rw [← le_div_iff₀ (pow_pos h.pos _), one_div]
      exact g _
    have ha := hn.mul_infinitesimal h.infinitesimal_inv
    rw [pow_succ, ← mul_assoc, mul_assoc, mul_inv_cancel₀ h.pos.ne', mul_one] at ha
    apply infinitesimal_abs.mp
    rwa [abs_mul, abs_of_pos (pow_pos h.pos _)]

end Field

end OAI.Analysis.Langlands
