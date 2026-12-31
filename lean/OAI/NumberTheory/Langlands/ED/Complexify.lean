module

public import OAI.NumberTheory.Langlands.ED.Poly
public import OAI.NumberTheory.Langlands.ED.Width.WidthBasic
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.ED.WidthReal

/-!
# Complexification of widths

Extending additive maps and polynomial identities.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open scoped ComplexStarModule

variable {d : Type}

namespace Width

/-- Width as complex matrix. -/
def mat (W : Width d) : Matrix d d ℂ := W.complex.val

theorem star_mat (W : Width d) : star W.mat = W.mat := W.complex.property

@[simp] theorem mat_zero : (0 : Width d).mat = 0 := by rw [mat, complex_zero]; rfl

theorem mat_one [Fintype d] [DecidableEq d] : (1 : Width d).mat = 1 := by
  rw [mat, complex_one]; rfl

@[simp] theorem mat_add (W V : Width d) : (W + V).mat = W.mat + V.mat := by
  rw [mat, complex_add]; rfl

@[simp] theorem mat_smul (q : ℚ) (W : Width d) : (q • W).mat = (q : ℂ) • W.mat := by
  rw [mat, complex_smul, Rat.cast_smul_eq_qsmul]; rfl

@[simp] theorem mat_sub (W V : Width d) : (W - V).mat = W.mat - V.mat := by
  rw [mat, complex_sub]; rfl

@[simp] theorem mat_neg (W : Width d) : (-W).mat = -W.mat := by simpa using mat_sub 0 W

theorem mat_nsmul (n : ℕ) (W : Width d) : (n • W).mat = (n : ℂ) • W.mat := by
  simpa only [Nat.cast_smul_eq_nsmul, Rat.cast_natCast] using mat_smul n W

theorem mat_sq (x : d → GaussRat) :
    (sq x).mat = dir (GaussRat.toComplex ∘ x) (GaussRat.toComplex ∘ x) := by
  rw [mat, complex_sq]; rfl

theorem exists_extend_mat [Finite d] (f : Width d →+ ℂ) :
    ∃ g : Matrix d d ℂ →ₗ[ℂ] ℂ, ∀ W : Width d, g W.mat = f W := by
  obtain ⟨g,h⟩ := exists_extend f
  let l : Matrix d d ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun x => g (ℜ x) + Complex.I * g (ℑ x)
      map_add' := by intros; simp; ring
      map_smul' := by
        intro c x
        rw [realPart_smul, imaginaryPart_smul]
        simp
        conv_rhs => rw [← Complex.re_add_im c]
        linear_combination (- (c.im : ℂ) * g (ℑ x)) * Complex.I_mul_I }
  exact ⟨l,fun W => by simp [l, mat, h, -complex_val]⟩

end Width

theorem IsEuler.eval [Division] [Fintype d] {C : Ac} {f : C → ℝ} {D : Set (Width d)}
    {A : Diagram d C} {P : Matrix d d ℂ → ℂ}
    (h : IsEuler f D A P) {W : Width d} (hw : W ∈ D) :
    P W.mat = f (A W) := h.agrees W hw

namespace Poly

variable {P Q : Matrix d d ℂ → ℂ}

theorem ext_hermitian (hp : Poly P) (hq : Poly Q)
    (h : ∀ W : Width d ℂ, P W.val = Q W.val) : P = Q := by
  funext W
  rw [← realPart_add_I_smul_imaginaryPart W]
  refine congrFun ((hp.line _ _).ext_real (hq.line _ _) (fun r => ?_)) Complex.I
  rw [Complex.coe_smul]
  exact h (ℜ W + r • ℑ W)

variable [Finite d]

theorem ext_mat (hp : Poly P) (hq : Poly Q)
    (h : ∀ W : Width d, P W.mat = Q W.mat) : P = Q := by
  refine hp.ext_hermitian hq (fun W => Width.denseRange_complex.induction_on W
    (isClosed_eq (hp.continuous.comp continuous_subtype_val)
      (hq.continuous.comp continuous_subtype_val)) h)

theorem ext_upper (hp : Poly P) (hq : Poly Q)
    {D : Set (Width d)} (hd : Upper D) (h : ∀ W ∈ D, P W.mat = Q W.mat) : P = Q := by
  apply hp.ext_mat hq
  intro W
  classical
  let := Fintype.ofFinite d
  obtain ⟨V,hV⟩ := hd.nonempty
  have h := (hp.line W.mat (1 : Width d).mat).ext_nat (hq.line _ _) (by
    filter_upwards [Width.positive_one.eventually_nsmul_sub (V - W)] with n hn
    rw [← Width.mat_nsmul, ← Width.mat_add]
    exact h _ (hd.up hV (by convert hn.nonneg using 1; abel)))
  simpa using congrFun h 0

end Poly
end OAI.NumberTheory.Langlands.ED
