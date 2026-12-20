module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.Core

/-!
# Monomials and basic coefficient calculus
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Surf

namespace Jet

variable {k S : Type} [Field k] {d : ℕ} {w : Option ℕ}
variable {z z' : Jet k S d w} {i j : ℤ}

lemma cf_one :
    cf i j (1 : Jet k S d w) = if Box d w i j ∧ i = 0 ∧ j = 0 then 1 else 0 := by
  by_cases h : Box d w i j
  · simp only [cf_one_of_box h, h, true_and]
  · simp only [cf_zero_of_not_box h, h, false_and, ↓reduceIte]

/-- In-range coefficients bounded below in vertical degree. -/
def Bounded (d : ℕ) (w : Option ℕ) (a : ℤ → ℤ → S → k) : Prop :=
  ∃ m, ∀ i j, Box d w i j → a i j ≠ 0 → m ≤ j

/-- Assemble a jet from coefficients; use `cf_ofCf` with a bound. -/
def ofCf (a : ℤ → ℤ → S → k) : Jet k S d w := by
  classical
  exact if h : Bounded d w a then (exists_cf a h).choose else 0

lemma cf_ofCf {a : ℤ → ℤ → S → k} (ha : Bounded d w a) (h : Box d w i j) :
    cf i j (ofCf a : Jet k S d w) = a i j := by
  rw [ofCf, dite_eq_left ha]
  exact (exists_cf a ha).choose_spec i j h

lemma bounded_band {b : ℕ} (a : ℤ → ℤ → S → k) : Bounded d (some b) a := by
  refine ⟨-(d : ℤ), fun i j h _ ↦ ?_⟩
  rw [box_some] at h
  omega

lemma cf_ofCf_band {b : ℕ} (a : ℤ → ℤ → S → k) (h : Box d (some b) i j) :
    cf i j (ofCf a : Band k S d b) = a i j :=
  cf_ofCf (bounded_band a) h

section
variable {M : Type*} [AddCommMonoid M] [Module k M]
  (f : ℤ → ℤ → M →ₗ[k] (S → k))

/-- Linear map given by coefficients. -/
def assemble (hf : ∀ m, Bounded d w (fun i j ↦ f i j m)) : M →ₗ[k] Jet k S d w where
  toFun m := ofCf fun i j ↦ f i j m
  map_add' m n := ext_box fun _ _ h ↦ by
    rw [map_add, cf_ofCf (hf _) h, cf_ofCf (hf _) h, cf_ofCf (hf _) h, map_add]
  map_smul' c m := ext_box fun _ _ h ↦ by
    rw [map_smul, cf_ofCf (hf _) h, cf_ofCf (hf _) h, map_smul]; rfl

lemma cf_assemble (hf) (h : Box d w i j) (m : M) :
    cf i j (assemble f hf m : Jet k S d w) = f i j m :=
  cf_ofCf (hf m) h

end

variable {a b : ℤ}

/-- Monomial with coefficient. -/
def single (a b : ℤ) : (S → k) →ₗ[k] Jet k S d w :=
  assemble (fun i j ↦ if i = a ∧ j = b then LinearMap.id else 0) fun _ ↦
    ⟨b, fun i j _ h ↦ by
      dsimp only at h
      split_ifs at h with he
      · exact le_of_eq he.2.symm
      · exact (h rfl).elim⟩

lemma cf_single (c : S → k) : cf i j (single a b c : Jet k S d w) =
    if Box d w i j ∧ i = a ∧ j = b then c else 0 := by
  by_cases h : Box d w i j
  · unfold single
    calc
      _ = (if i = a ∧ j = b then (LinearMap.id : (S → k) →ₗ[k] (S → k)) else 0) c :=
        cf_assemble _ _ h c
      _ = _ := by
        simp only [and_iff_right h]
        split_ifs <;> rfl
  · rw [cf_zero_of_not_box h, ite_eq_right (fun he ↦ h he.1)]

/-- Monomial x^a t^b (zero if out of range). -/
def mono (a b : ℤ) : Jet k S d w := single a b 1

lemma cf_mono : cf i j (mono a b : Jet k S d w) =
    if Box d w i j ∧ i = a ∧ j = b then 1 else 0 := cf_single _

@[simp] lemma mono_zero : (mono 0 0 : Jet k S d w) = 1 :=
  ext fun _ _ ↦ by rw [cf_mono, cf_one]

lemma mono_eq_zero (h : ¬ Box d w a b) : (mono a b : Jet k S d w) = 0 := by
  refine ext fun _ _ ↦ ?_
  rw [cf_mono, map_zero, ite_eq_right]
  rintro ⟨hp, rfl, rfl⟩
  exact h hp

lemma cf_single_mul (hp : Pos w a b) (h : Box d w i j) (c : S → k)
    (z : Jet k S d w) :
    cf i j (single a b c * z) = c * cf (i-a) (j-b) z := by
  rw [cf_mul h, finsum_eq_single _ (a,b)]
  · dsimp only
    by_cases he : cf (i-a) (j-b) z = 0
    · rw [he, mul_zero, mul_zero]
    rw [cf_single, ite_eq_left ⟨h.of_sub hp (cf_box he).pos, rfl, rfl⟩]
  · rintro ⟨a',b'⟩ hn
    rw [cf_single, ite_eq_right (fun he ↦ hn (Prod.ext he.2.1 he.2.2)), zero_mul]

lemma cf_mono_mul (hp : Pos w a b) (h : Box d w i j) (z : Jet k S d w) :
    cf i j (mono a b * z) = cf (i-a) (j-b) z := by
  rw [mono, cf_single_mul hp h, one_mul]

lemma single_mul (hp : Pos w a b) (hq : Pos w i j) (c c' : S → k) :
    (single a b c * single i j c' : Jet k S d w) = single (a+i) (b+j) (c*c') := by
  refine ext_box fun u v h ↦ ?_
  rw [cf_single_mul hp h, cf_single, cf_single]
  have he : (Box d w (u-a) (v-b) ∧ u-a = i ∧ v-b = j) ↔
      (Box d w u v ∧ u = a+i ∧ v = b+j) := by
    simp only [Pos, Box] at *
    omega
  simp only [he]
  split_ifs
  · rfl
  · rw [mul_zero]

lemma mono_mul (hp : Pos w a b) (hq : Pos w i j) :
    (mono a b * mono i j : Jet k S d w) = mono (a+i) (b+j) := by
  simp only [mono, single_mul hp hq, one_mul]

@[simp] lemma pos_zero : Pos w 0 0 := by simp [Pos]

/-- Constants at the marks. -/
def cn : (S → k) →ₐ[k] Jet k S d w :=
  AlgHom.ofLinearMap (single 0 0) mono_zero fun _ _ ↦ by rw [single_mul pos_zero pos_zero, add_zero]

lemma cf_cn (c : S → k) : cf i j (cn c : Jet k S d w) =
    if Box d w i j ∧ i = 0 ∧ j = 0 then c else 0 := cf_single _

@[simp] lemma cf_cn_mul (c : S → k) (z : Jet k S d w) :
    cf i j (cn c * z) = c * cf i j z := by
  by_cases h : Box d w i j
  · simpa only [sub_zero] using! cf_single_mul pos_zero h c z
  · rw [cf_zero_of_not_box h, cf_zero_of_not_box h, mul_zero]

lemma cn_mul_mono (c : S → k) :
    (cn c * mono i j : Jet k S d w) = single i j c := by
  refine ext fun u v ↦ ?_
  rw [cf_cn_mul, cf_mono, cf_single]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

/-- Normal direction thickness parameter. -/
def x : Jet k S d w := mono 1 0
/-- Power of the mark parameter (negative exponents for jets, zero there for bands). -/
def t (a : ℤ) : Jet k S d w := mono 0 a
/-- Dilated normal parameter x/t. -/
def e : Jet k S d w := mono 1 (-1)

lemma x_pow (n : ℕ) : (x^n : Jet k S d w) = mono n 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, x, mono_mul, add_zero, Nat.cast_succ]
    all_goals unfold Pos; omega

lemma e_pow (n : ℕ) : (e^n : Jet k S d w) = mono n (-n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, e, mono_mul, Nat.cast_succ, neg_add]
    all_goals unfold Pos; omega

@[simp] lemma t_zero : (t 0 : Jet k S d w) = 1 := mono_zero

lemma t_mul (a b : ℤ) : (t a * t b : Jet k S d) = t (a+b) :=
  mono_mul (by simp) (by simp)

lemma t_mul_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (t a * t b : Jet k S d w) = t (a+b) :=
  mono_mul (by simp [Pos, ha]) (by simp [Pos, hb])

lemma t_pow (a : ℤ) (n : ℕ) : (t a ^ n : Jet k S d) = t (a*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, t_mul, Nat.cast_succ, mul_add, mul_one]

lemma t_pow_one (n : ℕ) : (t 1 ^ n : Jet k S d w) = t n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, t_mul_nonneg (by omega) (by omega), Nat.cast_succ]

lemma t_isUnit (a : ℤ) : IsUnit (t a : Jet k S d) :=
  isUnit_iff_exists_inv.mpr ⟨t (-a), by rw [t_mul, add_neg_cancel, t_zero]⟩

lemma t_mul_e : (t 1 * e : Jet k S d w) = x :=
  mono_mul (by simp [Pos]) (by simp [Pos])

lemma x_pow_zero : (x^d : Jet k S d w) = 0 := by
  rw [x_pow, mono_eq_zero (by simp [Box])]

lemma e_pow_zero : (e^d : Jet k S d w) = 0 := by
  rw [e_pow, mono_eq_zero (by simp [Box])]

lemma t_band_zero (b : ℕ) : (t b : Band k S d b) = 0 :=
  mono_eq_zero (by simp)

lemma cf_x_pow_mul (n : ℕ) (h : Box d w i j) (z : Jet k S d w) :
    cf i j (x^n * z) = cf (i-n) j z := by
  rw [x_pow, cf_mono_mul (by unfold Pos; omega) h, sub_zero]

@[simp] lemma cf_t_mul (a : ℤ) (z : Jet k S d) :
    cf i j (t a * z) = cf i (j-a) z := by
  by_cases h : Box d none i j
  · rw [t, cf_mono_mul (by simp) h, sub_zero]
  · rw [cf_zero_of_not_box h, cf_zero_of_not_box (by simpa using h)]

lemma supp_mul {z z' : Jet k S d w} (h : cf i j (z*z') ≠ 0) :
    ∃ a b : ℤ, cf a b z ≠ 0 ∧ cf (i-a) (j-b) z' ≠ 0 := by
  by_contra! hf
  apply h
  rw [cf_mul (cf_box h)]
  refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
  by_cases hp : cf p.1 p.2 z = 0
  · rw [hp, zero_mul]
  · rw [hf _ _ hp, mul_zero]

end Jet
end OAI.AlgebraicGeometry.FunctionFieldBSD.Surf
