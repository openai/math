module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Ortho
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Hol
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Orthonormal frames in real-analytic families and normal gauge.
Use the analytic inverse function theorem to factor close to the identity
as exp(signed-skew) times a filtration-preserving factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace IFT

open scoped ContDiff in
private lemma tangentInverse {K E : Type*} [RCLike K]
    [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
    {f : E → E} {y : E} (hf : AnalyticAt K f 0) (he : f 0 = y)
    (hd : HasFDerivAt f (.id K E) 0) :
    ∃ g : E → E, AnalyticAt K g y ∧ g y = 0 ∧ HasFDerivAt g (.id K E) y ∧
      ∀ᶠ z in 𝓝 y, f (g z) = z := by
  subst y
  have hc : ContDiffAt K ω f 0 := hf.contDiffAt
  change HasFDerivAt f (ContinuousLinearEquiv.refl K E : E →L[K] E) 0 at hd
  have hn : ω ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd hn
  exact ⟨_,(hc.to_localInverse hd hn).analyticAt,hc.localInverse_apply_image hd hn,
    hs.to_localInverse.hasFDerivAt,hs.eventually_right_inverse⟩

variable {K : Type*} [RCLike K] [NormedAlgebra K ℂ]

local notation "M" => Matrix ι ι ℂ

lemma factor {w : ι → ℤ} (P : M →L[K] M)
    (hP : ∀ A i j, w i < w j → P A i j = A i j)
    {f : M → M} (hf : AnalyticAt K f 0) (hf0 : f 0 = 1)
    (hd : HasFDerivAt f (.id K _) 0) :
    ∃ p : M → M, AnalyticAt K p 1 ∧ p 1 = 0 ∧ HasFDerivAt p P 1 ∧
      (∀ A, ∃ L, p A = P L) ∧
      ∀ᶠ g in 𝓝 1, Frames w (colFil w g) (f (p g)) := by
  let F := fun L => f (P L) * (1 + (L - P L))
  have hF0 : F 0 = 1 := by simp [F,hf0]
  have hF : AnalyticAt K F 0 :=
    (hf.comp_of_eq (P.analyticAt _) (map_zero _)).mul
      (analyticAt_const.add (analyticAt_id.sub (P.analyticAt _)))
  have dF : HasFDerivAt F (.id K _) 0 := by
    have hd' : HasFDerivAt f (.id K _) (P 0) := by rwa [map_zero]
    have hd₁ : HasFDerivAt (fun L => f (P L)) P 0 := hd'.comp _ P.hasFDerivAt
    have hd₂ : HasFDerivAt (fun L => 1 + (L - P L)) (.id K _ - P) 0 :=
      ((hasFDerivAt_id _).sub P.hasFDerivAt).const_add 1
    refine (hd₁.mul' hd₂).congr_fderiv ?_
    ext1 L
    simp [hf0]
  obtain ⟨G,hG,hG1,dG,hFG⟩ := tangentInverse hF hF0 dF
  refine ⟨fun g => P (G g), (P.analyticAt _).comp hG, by simp [hG1],
          P.hasFDerivAt.comp _ dG, fun g => ⟨G g,rfl⟩, ?_⟩
  have hu : ∀ᶠ g : M in 𝓝 1, IsUnit g := Units.isOpen.mem_nhds isUnit_one
  filter_upwards [hFG,hu] with g hg ug
  let A := f (P (G g))
  let B := 1 + (G g - P (G g))
  change A * B = g at hg
  have ua : IsUnit A := IsUnit.of_mul_eq_one (B * g⁻¹)
    (by rw [← mul_assoc,hg,mat_mul_inv ug])
  have ub : IsUnit B := by
    have eq : A⁻¹ * g = B := calc
      _ = A⁻¹ * (A * B) := by rw [hg]
      _ = B := mat_inv_mul_cancel ua _
    exact eq ▸ (mat_inv_unit ua).mul ug
  have zero (i j : ι) (h : w i < w j) : B i j = 0 := by
    have ne : i ≠ j := ne_of_apply_ne _ h.ne
    simp [B,hP _ _ _ h,one_apply,ne]
  have h := (frames_colFil w ua).mul_right ub zero
  rw [hg] at h
  exact ⟨ua,h.flag.symm⟩

/-- Strictly lowering part. -/
def lower (w : ι → ℤ) : M →L[ℂ] M := LinearMap.toContinuousLinearMap
  { toFun := fun A => of fun i j => if w i < w j then A i j else 0
    map_add' := by intro A B; ext; simp; split <;> simp
    map_smul' := by intro c A; ext; simp }

omit [DecidableEq ι] in
lemma lower_apply (w : ι → ℤ) (A : M) (i j : ι) :
    lower w A i j = if w i < w j then A i j else 0 := rfl

open NormedSpace

private def skew (w : ι → ℤ) : M →L[ℝ] M := LinearMap.toContinuousLinearMap
  { toFun := fun A => lower w A - signature w * (lower w A)ᴴ * signature w
    map_add' := by
      intro A B
      rw [map_add, conjTranspose_add, mul_add, add_mul]
      abel
    map_smul' := by
      intro c A
      have e : lower w (c • A) = c • lower w A :=
        ((lower w).restrictScalars ℝ).map_smul _ _
      rw [e, conjTranspose_smul, star_trivial, mul_smul_comm, smul_mul_assoc,
          ← smul_sub, RingHom.id_apply] }

variable (w : ι → ℤ)

private lemma skew_eq (A : M) : skew w A =
    lower w A - signature w * (lower w A)ᴴ * signature w := rfl

private lemma skew_lower (A : M) (i j : ι) (h : w i < w j) :
    skew w A i j = A i j := by
  rw [skew_eq]
  simp [lower_apply,h,signature,mul_diagonal,diagonal_mul,not_lt_of_ge h.le]

private lemma skew_exp (A : M) :
    (exp (skew w A))ᴴ * signature w * exp (skew w A) = signature w := by
  have hh : SemiconjBy (signature w) (skew w A) (-(skew w A)ᴴ) := by
    rw [skew_eq, SemiconjBy, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
        signature_adj, conjTranspose_conjTranspose,neg_sub,mul_sub,sub_mul]
    congr 1
    · rw [mul_assoc (signature w), mul_assoc, signature_sq,mul_one]
    · rw [← mul_assoc, ← mul_assoc, signature_sq, one_mul]
  have t := hh.exp_neg_mul_mul_exp_eq_self
  rw [neg_neg] at t
  rwa [← star_eq_conjTranspose, star_exp]

private lemma skew_lower_adj (A : M)
    (h : ∀ i j, w i ≠ w j - 1 → lower w A i j = 0) (v : ℂ) :
    skew w (v • A) = v • lower w A + conj v • (lower w A)ᴴ := by
  have e : (lower w A)ᴴ * signature w = - (signature w * (lower w A)ᴴ) := by
    ext i j
    rw [signature,mul_diagonal,neg_apply,diagonal_mul,conjTranspose_apply]
    by_cases he : w j = w i - 1
    · rw [he,zpow_sub₀ (by norm_num : (-1:ℂ) ≠ 0)]
      simp [mul_comm,div_neg]
    · simp [h _ _ he]
  rw [skew_eq,map_smul,conjTranspose_smul,mul_smul_comm,smul_mul_assoc,
      mul_assoc,e,mul_neg,← mul_assoc,signature_sq,one_mul,smul_neg,sub_neg_eq_add]
  rfl

private lemma orthChart :
    ∃ q : M → M, AnalyticAt ℝ q 1 ∧ q 1 = 1 ∧ HasFDerivAt q (skew w) 1 ∧
      ∀ᶠ g in 𝓝 1, Ortho w (signature w) (colFil w g) (q g) := by
  obtain ⟨p,hp,hp₀,dp,rp,h⟩ :=
    factor (skew w) (skew_lower w) (exp_analytic _) exp_zero hasFDerivAt_exp_zero
  have de : HasFDerivAt exp (.id ℝ _) (p 1) := hp₀.symm ▸ hasFDerivAt_exp_zero
  refine ⟨_,(exp_analytic _).comp hp,by simp [hp₀], de.comp _ dp,?_⟩
  filter_upwards [h] with g hg
  refine ⟨hg,?_⟩
  obtain ⟨L,e⟩ := rp g
  rw [Function.comp_apply,e]
  exact skew_exp w L

end IFT

open IFT
local notation "M" => Matrix ι ι ℂ

/-- Analytic normal frame through any prescribed orthonormal frame. -/
lemma GoodAt.normal {w : ι → ℤ} {B : M} {F : ℂ → Fil ι} {z : ℂ}
    (hz : GoodAt w B F z) {g₀ : M} (hg : Ortho w B (F z) g₀) :
    ∃ g R, NormalAt w B F z g R ∧ g z = g₀ := by
  obtain ⟨f,hfz,hf,hF⟩ := hz.hol.through hg.toFrames
  let A := g₀⁻¹ * deriv f z
  have adj (i j : ι) (hne : w i ≠ w j - 1) : lower w A i j = 0 := by
    have dh := (horizAt_iff_columns hf hF).mp hz.horiz j
    rw [(deriv_col hf.differentiableAt.hasDerivAt j).deriv] at dh
    rw [lower_apply]
    split
    · exact hg.toFrames.mem_iff.mp dh i (by omega)
    · rfl
  let b := fun t => g₀⁻¹ * f t
  have hb : AnalyticAt ℝ b z := (analyticAt_const.mul hf).restrictScalars
  have hb1 : b z = 1 := by simp [b,hfz,mat_inv_mul hg.isUnit]
  have db : HasDerivAt b A z :=
    hf.differentiableAt.hasDerivAt.const_mul _
  obtain ⟨q,hq,hq1,dq,oq⟩ := orthChart w
  refine ⟨fun t => g₀ * q (b t), lower w A,
          ⟨?_,analyticAt_const.mul (hq.comp_of_eq hb hb1),?_,adj⟩,
          by simp only [hb1,hq1,mul_one]⟩
  · have ht : Tendsto b (𝓝 z) (𝓝 1) := hb1 ▸ hb.continuousAt
    filter_upwards [ht.eventually oq,hF] with t ot ft
    have h := ot.push hg.isUnit hg.pairing
    have e : g₀ * b t = f t := mat_mul_cancel hg.isUnit _
    rwa [pushFil_colFil,e,← ft.flag] at h
  · intro v
    rw [hb1,hq1,mul_one,← skew_lower_adj w A adj]
    rw [← hb1] at dq
    have chain := (dq.comp z (db.hasFDerivAt.restrictScalars ℝ)).const_mul g₀
    exact DFunLike.congr_fun chain.fderiv v

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS
