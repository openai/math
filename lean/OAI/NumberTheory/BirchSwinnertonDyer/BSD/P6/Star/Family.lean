module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Basic

/-!
# Star elliptic curves

`E d` is the congruent-number curve. `E4` is the auxiliary
curve for calibration, `y²=x³+4x` (not `E 4`).

For points over **ℚ itself**, to simplify x-coordinates remember
`simp only` (or `simp [-Algebra.algebraMap_self]`): otherwise simp
changes the implicit cubic argument of `x` by `WeierstrassCurve.map_id`
and some rewrites don't fire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common Common.Cubic

/-- Integral equation for E_d. -/
def model (d : ℕ) : WeierstrassCurve ℤ := ⟨0, 0, 0, -(d : ℤ)^2, 0⟩

/-- Rational equation. -/
def W (d : ℕ) := (model d).map (algebraMap ℤ ℚ)

open WeierstrassCurve

@[simp] theorem discr_model (d : ℕ) : (model d).Δ = 64 * d^6 := by
  simp [model, Δ, b₂,b₄,b₆,b₈]
  ring

variable (d : ℕ)

@[simp] theorem discr_W : (W d).Δ = 64 * d^6 := by simp [W]

@[simp] theorem W_a₁ : (W d).a₁ = 0 := by simp [W, model]
@[simp] theorem W_a₂ : (W d).a₂ = 0 := by simp [W, model]
@[simp] theorem W_a₃ : (W d).a₃ = 0 := by simp [W, model]
@[simp] theorem W_a₄ : (W d).a₄ = -(d : ℚ)^2 := by simp [W, model]
@[simp] theorem W_a₆ : (W d).a₆ = 0 := by simp [W, model]

instance [NeZero d] : (W d).IsElliptic := by
  constructor
  rw [discr_W, isUnit_iff_ne_zero]
  exact mul_ne_zero (by decide) (pow_ne_zero _ (by exact_mod_cast NeZero.ne d))

variable [NeZero d]

/-- Congruent-number curve. -/
abbrev E : EC ℚ := ec (W d)

variable {K F : Type} [Field K] [Field F] [Algebra ℚ K] [Algebra ℚ F]

omit [NeZero d] in
theorem eqnE_iff (a b : K) :
    ((W d).map (algebraMap ℚ K)).toAffine.Equation a b ↔ b^2 = a^3 - d^2*a := by
  simp [Affine.equation_iff, sub_eq_add_neg]

def pt (a b : K) (e : b^2 = a^3 - d^2*a) : (E d).pts K :=
  aff _ _ a b ((eqnE_iff ..).mpr e)

variable {d}

theorem eqnE (P : (E d).pts K) : y P^2 = x P^3 - d^2*x P := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  · exact (eqnE_iff ..).mp (equation hne)

theorem eqnE_fact (P : (E d).pts K) :
    y P^2 = x P * (x P - d) * (x P + d) := by rw [eqnE]; ring

@[simp] theorem y_neg_E (P : (E d).pts K) : y (-P) = -y P := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  · simp [y_neg hne]

variable (d)

section
variable (a b : K) (e : b^2 = a^3 - d^2*a)

@[simp] theorem x_pt : x (pt d a b e) = a := by simp [pt]
@[simp] theorem y_pt : y (pt d a b e) = b := by simp [pt]
@[simp] theorem pt_ne : pt d a b e ≠ 0 := by unfold pt; apply aff_ne_zero

@[simp] theorem map_pt (i : K →ₐ[ℚ] F) :
    (E d).mapPts i (pt d a b e) = pt d (i a) (i b) (by simpa using congr_arg i e) := by
  exact map_aff _ _ i.comp_algebraMap ..

end

variable (K)

def D : (E d).pts K := pt d 0 0 (by ring)

@[simp] theorem x_D : x (D d K) = 0 := x_pt ..
@[simp] theorem y_D : y (D d K) = 0 := y_pt ..
@[simp] theorem D_ne : D d K ≠ 0 := by simp [D]

@[simp] theorem map_D (i : K →ₐ[ℚ] F) :
    (E d).mapPts i (D d K) = D d F := by
  simp [D]

def Dplus : (E d).pts K := pt d d 0 (by ring)

@[simp] theorem x_Dplus : x (Dplus d K) = d := x_pt ..
@[simp] theorem y_Dplus : y (Dplus d K) = 0 := y_pt ..
@[simp] theorem Dplus_ne : Dplus d K ≠ 0 := by simp [Dplus]

@[simp] theorem map_Dplus (i : K →ₐ[ℚ] F) :
    (E d).mapPts i (Dplus d K) = Dplus d F := by
  simp [Dplus]

def Dminus : (E d).pts K := pt d (-d) 0 (by ring)

@[simp] theorem x_Dminus : x (Dminus d K) = -d := x_pt ..
@[simp] theorem y_Dminus : y (Dminus d K) = 0 := y_pt ..
@[simp] theorem Dminus_ne : Dminus d K ≠ 0 := by simp [Dminus]

@[simp] theorem map_Dminus (i : K →ₐ[ℚ] F) :
    (E d).mapPts i (Dminus d K) = Dminus d F := by
  simp [Dminus]

private theorem cz : CharZero K := Algebra.charZero_of_charZero ℚ K

theorem dne : (d : K) ≠ 0 := by
  have := cz K
  exact_mod_cast NeZero.ne d

variable {d K}

theorem dup_zero_E (P : (E d).pts K) : P+P = 0 ↔ y P = 0 := by
  have := cz K
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  · simpa using dup_zero_iff hne

theorem two_E (P : (E d).pts K) :
    P+P = 0 ↔ P = 0 ∨ P = D d K ∨ P = Dplus d K ∨ P = Dminus d K := by
  rw [dup_zero_E]
  constructor
  · intro hy
    rcases eq_or_ne P 0 with rfl|hne
    · exact .inl rfl
    right
    have := (eqnE_fact P).symm
    simp [hy,sub_eq_zero,add_eq_zero_iff_eq_neg] at this
    rcases this with ((hx|hx)|hx)
    · left; exact xy_ext hne (D_ne d K) (by simpa) (by simpa)
    · right; left; exact xy_ext hne (Dplus_ne d K) (by simpa) (by simpa)
    · right; right; exact xy_ext hne (Dminus_ne d K) (by simpa) (by simpa)
  · rintro (rfl|rfl|rfl|rfl) <;> simp

def SumE (P Q : (E d).pts K) (m : K) : Prop :=
  P+Q ≠ 0 ∧
  x (P+Q) = m^2 - x P - x Q ∧
  y (P+Q) = m * (x P - x (P+Q)) - y P

variable {P Q : (E d).pts K}

theorem chordE (m : K) (hP : P ≠ 0) (hQ : Q ≠ 0) (hne : x P ≠ x Q)
    (hm : m * (x P - x Q) = y P - y Q) : SumE P Q m := by
  simpa [SumE, SumXY] using chord m hP hQ hne hm

theorem tangentE (m : K) (hne : y P ≠ 0)
    (hm : m * (2*y P) = 3*x P^2 - d^2) : SumE P P m := by
  have := cz K
  have hP : P ≠ 0 := by rintro rfl; simp at hne
  simpa [SumE, SumXY] using tangent m hP (by simpa)
    (by simpa [sub_eq_add_neg] using hm)

theorem x_eq_zero (P : (E d).pts K) : x P = 0 ↔ P = 0 ∨ P = D d K := by
  constructor
  · intro hx
    rcases eq_or_ne P 0 with rfl|hne
    · exact .inl rfl
    exact .inr (xy_ext hne (D_ne d K) (by simpa)
      (by simpa [hx] using eqnE P))
  · rintro (rfl|rfl) <;> simp

theorem x_add_root (hP : P ≠ 0) (hQ : Q ≠ 0) (hy : y Q = 0) (hx : x P ≠ x Q) :
    x (P+Q) = x Q + (3 * x Q^2 - d^2)/(x P - x Q) := by
  have h := sub_ne_zero.mpr hx
  rw [(chordE (y P / (x P - x Q)) hP hQ hx (by rw [hy, sub_zero, div_mul_cancel₀ _ h])).2.1]
  field_simp
  have := eqnE Q
  rw [hy] at this
  linear_combination eqnE P - this

theorem x_add_D (P : (E d).pts K) :
    x (P + D d K) = -(d:K)^2 / x P := by
  by_cases h : x P = 0
  · rcases (x_eq_zero P).mp h with rfl|rfl
    · simp
    · rw [(dup_zero_E _).mpr (y_D ..)]
      simp
  have hP : P ≠ 0 := by rintro rfl; simp at h
  simpa using x_add_root hP (D_ne d K) (y_D ..) (by simpa)

theorem x_dup (P : (E d).pts K) :
    x (P+P) = ((x P^2 + d^2)/(2*y P))^2 := by
  have := cz K
  rcases eq_or_ne (y P) 0 with h|h
  · simp [(dup_zero_E _).mpr h,h]
  rw [(tangentE _ h (div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h))).2.1]
  field_simp
  linear_combination -8 * x P * eqnE P

theorem x_ne_of_y (h : y P ≠ 0) : x P ≠ 0 := by
  intro he
  rcases (x_eq_zero _).mp he with rfl|rfl <;> simp at h

theorem inv_x (h : P = 0 ∨ y P ≠ 0) :
    (x P)⁻¹ = t P^2 * (1-d^2*((x P)⁻¹)^2) := by
  rcases h with rfl|h
  · simp
  have := x_ne_of_y h
  unfold t
  field_simp
  linear_combination eqnE P

theorem x_add_near (hP : P ≠ 0) (hQ : Q = 0 ∨ y Q ≠ 0)
    (hne : 1 - x P * (x Q)⁻¹ ≠ 0) :
    let u := (x Q)⁻¹
    x (P+Q) = (x P + (x P^2 - d^2)*u - d^2*x P*u^2 +
      2*y P*t Q*(1-d^2*u^2)) / (1 - x P*u)^2 := by
  dsimp only
  rcases hQ with rfl|hQ
  · simp
  have h := x_ne_of_y hQ
  have hx : x P ≠ x Q := by intro he; simp [he,h] at hne
  have q : Q ≠ 0 := by rintro rfl; simp at h
  rw [(chordE _ hP q hx (div_mul_cancel₀ _ (sub_ne_zero.mpr hx))).2.1]
  rw [show 1 - x P * (x Q)⁻¹ = -(x P - x Q)/x Q by field_simp; ring, div_pow, div_pow, neg_sq]
  have := sub_ne_zero.mpr hx
  unfold t
  field_simp
  linear_combination y Q * eqnE P + (y Q - 2 * y P)*eqnE Q

/-! The auxiliary cubic (for the calibration). -/

def w4 : WeierstrassCurve ℚ := ⟨0, 0, 0, 4, 0⟩

instance : w4.IsElliptic := by
  constructor
  rw [isUnit_iff_ne_zero]
  norm_num [w4, Δ, b₂,b₄,b₆,b₈]

@[simp] theorem w4_a₁ : w4.a₁ = 0 := rfl
@[simp] theorem w4_a₂ : w4.a₂ = 0 := rfl
@[simp] theorem w4_a₃ : w4.a₃ = 0 := rfl
@[simp] theorem w4_a₄ : w4.a₄ = 4 := rfl
@[simp] theorem w4_a₆ : w4.a₆ = 0 := rfl

abbrev E4 := ec w4

theorem eqnE4_iff (a b : K) :
    (w4.map (algebraMap ℚ K)).toAffine.Equation a b ↔ b^2 = a^3 + 4*a := by
  simp [Affine.equation_iff]

def pt4 (a b : K) (e : b^2 = a^3 + 4*a) : E4.pts K :=
  aff _ _ a b ((eqnE4_iff ..).mpr e)

@[simp] theorem x_pt4 {a b : K} (e) : x (pt4 a b e) = a := by simp [pt4]
@[simp] theorem y_pt4 {a b : K} (e) : y (pt4 a b e) = b := by simp [pt4]
@[simp] theorem pt4_ne {a b : K} (e) : pt4 a b e ≠ 0 := by unfold pt4; apply aff_ne_zero

theorem eqnE4 (P : E4.pts K) : y P^2 = x P^3 + 4*x P := by
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  · exact (eqnE4_iff ..).mp (equation hne)

theorem dup_zero_E4 (P : E4.pts K) : P+P = 0 ↔ y P = 0 := by
  have := cz K
  rcases eq_or_ne P 0 with rfl|hne
  · simp
  · simpa using dup_zero_iff hne

theorem x_dup_E4 (P : E4.pts K) :
    x (P+P) = (x P^2-4)^2/(4*y P^2) := by
  have := cz K
  rcases eq_or_ne (y P) 0 with h|h
  · simp [(dup_zero_E4 _).mpr h,h]
  have hP : P ≠ 0 := by rintro rfl; simp at h
  have hm := div_mul_cancel₀ (3*x P^2 + 4) (mul_ne_zero two_ne_zero h)
  rw [(tangent ((3*x P^2 + 4)/(2*y P)) hP (by simpa) (by simpa using hm)).2.1]
  simp only [map_a₁, map_a₂,w4_a₁,w4_a₂,map_zero, zero_mul,add_zero,sub_zero]
  rw [show 4*y P^2=(2*y P)^2 by ring, ← div_pow]
  field_simp
  linear_combination -8 * x P * eqnE4 P

/-- Calibration point. -/
def lamp (a : K) (h : a^2+a+2=0) : E4.pts K :=
  pt4 a (a^2) (by linear_combination a * (a-2) * h)

@[simp] theorem x_lamp (a : K) (h) : x (lamp a h) = a := by simp [lamp]
@[simp] theorem y_lamp (a : K) (h) : y (lamp a h) = a^2 := by simp [lamp]
@[simp] theorem lamp_ne (a : K) (h) : lamp a h ≠ 0 := by simp [lamp]

@[simp] theorem map_lamp (i : K →ₐ[ℚ] F) (a : K) (h) :
    E4.mapPts i (lamp a h) = lamp (i a) (by simpa [map_ofNat] using congr_arg i h) := by
  apply xy_ext _ (lamp_ne _ _) <;> simp
  intro he
  have hi := congr_arg x he
  simp only [x_mapPts, x_lamp, x_zero, map_eq_zero] at hi
  rw [hi] at h
  have := cz K
  norm_num at h

/-- Generator modulo torsion for the twist by -7. -/
def G : (E 7).pts ℚ := pt 7 25 (-120) (by norm_num)

@[simp] theorem x_G : x G = 25 := by unfold G; rw [x_pt]
@[simp] theorem y_G : y G = -120 := by unfold G; rw [y_pt]
@[simp] theorem G_ne : G ≠ 0 := by simp [G]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
