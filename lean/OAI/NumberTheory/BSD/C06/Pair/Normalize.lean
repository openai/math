module

public import OAI.NumberTheory.BSD.C06.Pair.Param
public import OAI.NumberTheory.BSD.C06.Pair.Span
public import OAI.NumberTheory.BSD.C06.Poly.Defs

/-!
# Normalization for paired modules

Typical P: dual Euler polynomial of a cone cut imposed at each of
the edges in an active set A.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C06.Pair
open scoped ComplexOrder
open EP

variable {δ s : ℚ} {c : Color} {ι : Type}

/-- Valid widths for the diagonal estimate. -/
structure Ready (δ : ℚ) (A : Finset ι) (a b : ι → ℚ) : Prop where
  left : ∀ i, 0 < a i
  right : ∀ i, 0 < b i
  fits : ∀ i ∈ A, Fits δ (a i) (b i)

/-- Contribution of the active set in the model length. -/
def busy (A : Finset ι) (a b : ι → ℚ) : ℝ :=
  ∏ i ∈ A, ((a i : ℝ) + b i)

/-- Unconstrained pairs. -/
def idle (δ : ℚ) (M : Finset ι) (a b : ι → ℚ) : ℝ :=
  ∏ i ∈ M, (a i : ℝ) * b i / δ

/-- Substitution used to normalize widths. -/
def normalizer (S : Span c ι) (x : Single δ s) : Width :=
  S.diag (fun _ => x.dv) (fun _ => x.dh)

section
variable [Fintype ι]

/-- Normalize the Euler polynomial. -/
def normalize (S : Span c ι) (x : Single δ s) : Poly →ₗ[ℝ] Poly :=
  (x.unit (Fintype.card ι))⁻¹ • pre (normalizer S x)

theorem normalize_eq (S : Span c ι) (x : Single δ s) (P : Poly) :
    normalize S x P = (x.unit (Fintype.card ι))⁻¹ • pre (normalizer S x) P := rfl

variable [DecidableEq ι]

/-- Length prediction (normalized). -/
def signal (δ : ℚ) (A : Finset ι) (a b : ι → ℚ) : ℝ :=
  busy A a b * idle δ (Aᶜ) a b

/-- Law for transfer from the Ice bound. -/
structure DiagLaw (S : Span c ι) (δ : ℚ) (A : Finset ι) (P : Poly) : Prop where
  nonneg {a b} : Ready δ A a b → P.Nonneg (S.diag a b)
  low {a b} : Ready δ A a b →
    (1 - 4 * (δ : ℝ)) ^ A.card * signal δ A a b ≤ P (S.diag a b)
  high {a b} : Ready δ A a b →
    P (S.diag a b) ≤ (1 + 4 * (δ : ℝ)) ^ A.card * signal δ A a b

end

variable {a b : ι → ℚ} {A : Finset ι}

namespace Ready

theorem left_real (h : Ready δ A a b) (i) : 0 < (a i : ℝ) := by exact_mod_cast h.left i

theorem right_real (h : Ready δ A a b) (i) : 0 < (b i : ℝ) := by exact_mod_cast h.right i

theorem mono (h : Ready δ A a b) {A' a' b'} (hA : A' ⊆ A) (ha : a ≤ a') (hb : b ≤ b') :
    Ready δ A' a' b' where
  left i := (h.left i).trans_le (ha i)
  right i := (h.right i).trans_le (hb i)
  fits i hi := (h.fits i (hA hi)).mono
    (by exact_mod_cast ha i) (by exact_mod_cast hb i)

theorem of_fits (h : ∀ i, Fits δ (a i) (b i)) : Ready δ A a b where
  left i := by exact_mod_cast (h i).1
  right i := by exact_mod_cast (h i).2.1
  fits i _ := h i

theorem half (h : Tiny δ) : Ready δ A (fun _ => 1 / 2) (fun _ => 1 / 2) := by
  apply of_fits
  intro _
  push_cast
  exact h.fits_default

theorem big (h : Tiny δ) (ha : ∀ i, 3 * δ ≤ a i) (hb : ∀ i, 3 * δ ≤ b i) :
    Ready δ A a b :=
  of_fits <| fun i => h.fits (by exact_mod_cast ha i) (by exact_mod_cast hb i)

end Ready

theorem busy_pos (A : Finset ι) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    0 < busy A a b :=
  Finset.prod_pos fun i _ => by exact_mod_cast add_pos (ha i) (hb i)

theorem idle_pos (h : Tiny δ) (A : Finset ι) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    0 < idle δ A a b :=
  Finset.prod_pos fun i _ => div_pos (by exact_mod_cast mul_pos (ha i) (hb i)) h.1

theorem signal_pos [Fintype ι] [DecidableEq ι] (h : Tiny δ) (A : Finset ι)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) : 0 < signal δ A a b :=
  mul_pos (busy_pos _ ha hb) (idle_pos h _ ha hb)

theorem idle_congr (δ : ℚ) {a' b'} (ha : ∀ i ∈ A, a i = a' i) (hb : ∀ i ∈ A, b i = b' i) :
    idle δ A a b = idle δ A a' b' :=
  Finset.prod_congr rfl fun i hi => by rw [ha i hi, hb i hi]

@[simp] theorem signal_univ [Fintype ι] [DecidableEq ι] (δ : ℚ) (a b : ι → ℚ) :
    signal δ Finset.univ a b = busy Finset.univ a b := by simp [signal, idle]


section Substitution
variable (S : Span c ι) (x : Single δ s)

theorem normalizer_in : (normalizer S x).In S.scope := S.diag_in _ _

private theorem pullW_of_scalar {J : Scope} {U : Width} (hU : U.In J)
    {V : Width} {t : ℝ} (hd : ∀ i ∈ J, V i i = t) (ho : ∀ ⦃i j⦄, i ≠ j → V i j = 0) :
    pullW V U = t ^ 2 • U := by
  have l : star V * U = t • U := by
    ext i j : 1
    rw [hU.1.mul_apply, Finset.sum_eq_single i]
    · by_cases hi : i ∈ J
      · simp [hd i hi]
      · rw [FMat.smul_apply, hU.1 hi, mul_zero, smul_zero]
    · intro k _ ne
      simp [ho ne]
    · intro hi
      rw [hU.1 hi, mul_zero]
  have r : U * V = t • U := by
    ext i j : 1
    rw [hU.2.mul_apply, Finset.sum_eq_single j]
    · by_cases hj : j ∈ J
      · simp [hd j hj, mul_comm]
      · rw [FMat.smul_apply, hU.2 hj, zero_mul, smul_zero]
    · intro k _ ne
      rw [ho ne, mul_zero]
    · intro hj
      rw [hU.2 hj, zero_mul]
  rw [pullW, l, smul_mul_assoc, r, sq, mul_smul]

theorem pullW_y {U : Width} (hU : U.In S.y.scope) :
    pullW (normalizer S x) U = (s : ℝ) • U := by
  have e : (x.dv : ℝ) ^ 2 = s := by exact_mod_cast x.dv_sq
  rw [← e]
  apply pullW_of_scalar hU _ (fun _ _ => S.diag_off _ _)
  intro i hi
  obtain ⟨i, rfl⟩ := S.y.mem_scope_iff.mp hi
  simp

theorem pullW_z {U : Width} (hU : U.In S.z.scope) :
    pullW (normalizer S x) U = ((x.r : ℝ) * s) • U := by
  have e : (x.dh : ℝ) ^ 2 = (x.r : ℝ) * s := by exact_mod_cast x.dh_sq
  rw [← e]
  apply pullW_of_scalar hU _ (fun _ _ => S.diag_off _ _)
  intro i hi
  obtain ⟨i, rfl⟩ := S.z.mem_scope_iff.mp hi
  simp

theorem pullW_split {U V : Width} (hU : U.In S.y.scope) (hV : V.In S.z.scope) :
    pullW (normalizer S x) (U + V) =
      (s : ℝ) • U + ((x.r : ℝ) * s) • V := by
  rw [← pullW_y S x hU, ← pullW_z S x hV]
  simp only [pullW, mul_add, add_mul]

theorem pullW_diag (a b) :
    pullW (normalizer S x) (S.diag a b) =
      S.diag (s • a) ((x.r * s) • b) := by
  unfold Span.diag
  rw [pullW_split S x (S.y.diag_in _) (S.z.diag_in _),
    Row.diag_smul, Row.diag_smul, Rat.cast_mul]

theorem normalizer_good : GoodSubst (normalizer S x) := by
  have out {i j : Axis} (hj : j.div = false) : normalizer S x i j = 0 :=
    (normalizer_in S x).2 (fun h => Bool.false_ne_true (hj.symm.trans (S.allDiv h)))
  have off {i j : Axis} (h : i ≠ j) : normalizer S x i j = 0 := S.diag_off _ _ h
  have rat (i j) : ∃ t : ℚ, normalizer S x i j = t := by
    rcases eq_or_ne i j with rfl | ne
    · by_cases hi : i ∈ S.scope
      · rcases S.mem_scope_iff.mp hi with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · exact ⟨x.dv, S.diag_y _ _ _⟩
        · exact ⟨x.dh, S.diag_z _ _ _⟩
      · exact ⟨0, by rw [(normalizer_in S x).1 hi, Rat.cast_zero]⟩
    · exact ⟨0, by rw [off ne, Rat.cast_zero]⟩
  exact {
    cross := fun _ _ ne => off (fun e => ne (congrArg _ e))
    real := by
      intro i j _
      obtain ⟨t, e⟩ := rat i j
      simp [e]
    rat := by
      intro i j
      obtain ⟨t, e⟩ := rat i j
      simp [e]
    int := by
      intro i j hj
      rw [out (by simpa using hj)]
      exact ZI.zero_mem
    lower := fun _ _ _ hj => out (by simpa using hj)
    ordinary := fun _ _ _ hj _ ne => (ne (out hj)).elim
  }

end Substitution

namespace Single
variable [Fintype ι] (x : Single δ s)

private theorem scaled_one (a b : ℚ) :
    ((s * a : ℚ) : ℝ) * ((x.r * s * b : ℚ) : ℝ) =
      ((δ : ℝ) * x.r * s^2) * ((a : ℝ) * b / δ) := by
  have := x.small.1.ne'
  push_cast
  field_simp

theorem scaled_ambient (a b : ι → ℚ) :
    (x.B.m * (∏ i, ((s • a) i : ℝ))) * (∏ i, (((x.r * s) • b) i : ℝ)) =
      x.unit (Fintype.card ι) * idle δ Finset.univ a b := by
  simp only [unit, idle, mul_assoc x.B.m]
  congr 1
  rw [← Finset.prod_mul_distrib]
  simp only [Pi.smul_apply, smul_eq_mul, scaled_one x, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, mul_pow]

end Single

end OAI.NumberTheory.BSD.C06.Pair
