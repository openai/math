module

public import OAI.NumberTheory.Langlands.ED.Physical.Compass
public import OAI.NumberTheory.Langlands.ED.Physical.Spark.Embark
public import OAI.NumberTheory.Langlands.ED.Scalar.AmbientSkew
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Dictum

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Physical

open ArithmeticIntersections
open scoped ComplexConjugate

open scoped InnerProductSpace

private lemma diagonal_score {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : (Bool → ℂ) →ₗ[ℂ] E) (hv : ∀ i, ‖v (axis i)‖ = 1) (A B : ℚ) :
    1 + score v (diagonal A B + reset) = (A:ℝ) + (B:ℝ) := by
  have h (i) : scoreC v (Width.sq (mark i)).mat = 1 := by
    rw [Width.mat,scoreC_width,score_sq, ← axis,hv]
    simp
  change 1 + (scoreC v (diagonal A B + reset).mat).re = _
  rw [diagonal, reset, Width.mat_add, map_add, Width.mat_add, map_add,
    Width.mat_smul, Width.mat_smul, Width.mat_neg,
    map_neg,map_smul,map_smul,h,h]
  simp

open scoped InnerProductSpace
open FundamentalCurve

variable [Division]
variable {R : Arith} [R.NeutralTensor] {s : Scalar R} {P : PrimePlaces R}
variable {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {l : t.Label G} {m : PrimeMotion P G}

omit [R.NeutralTensor] in
lemma omega_fits {H : Submodule ℂ s.H} {Q : QuatStr H}
    (hf : s.skew.Fits H.subtypeₗᵢ Q) (x y : H) :
    s.omega x y = Q.omega x y := by
  rw [Q.omega_apply,s.omega_apply]
  change ⟪s.skew.J (H.subtypeₗᵢ x), _⟫_ℂ = _
  rw [hf]; rfl

omit [Division] in
private lemma jump_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [Nontrivial E] (Q : QuatStr E) (q : Labels) :
    ∃ v : (Bool → ℂ) →ₗ[ℂ] E, (∀ i, ‖v (axis i)‖ = 1) ∧
     face Q (v (axis true)) (v (axis false)) = q.val := by
  obtain ⟨x,hx⟩ : ∃ x : E, ‖x‖ = 1 := by
    obtain ⟨w,hw⟩ := exists_ne (0 : E)
    refine ⟨(‖w‖ : ℂ)⁻¹ • w,?_⟩
    simp [norm_smul,hw]
  let y := turn Q q.val x
  let v : (Bool → ℂ) →ₗ[ℂ] E :=
    (LinearMap.proj false).smulRight x + (LinearMap.proj true).smulRight y
  have a : v (axis false) = x := by simp [v,axis,mark]
  have b : v (axis true) = y := by simp [v,axis,mark]
  refine ⟨v, ?_, ?_⟩
  · rintro (_|_)
    · rw [a,hx]
    · rw [b]; exact turn_unit Q q.property hx
  · rw [a,b]; exact face_gap Q hx q.val

theorem jump [Nontrivial (m.height s true)]
    (h : WindUp.Dictum l m s true)
    (q : Labels) :
    ∃ X, Spark s q X := by
  obtain ⟨Q,hf⟩ := h.quat
  obtain ⟨v,n,b⟩ := jump_pair Q q
  obtain ⟨F,f⟩ := h.fixed.parade v
  have c := h.clear_parade f (w := 1) one_pos
  refine ⟨⟨F.domain 1,F.T 1⟩, c.vertical, ?_, ?_⟩
  · intro A B hab
    have l : 1 + F.shift (diagonal A B + reset) = (A : ℝ) + (B : ℝ) := by
      rw [f.shift_eq,diagonal_score v n]
    have d : diagonal A B + reset ∈ F.domain 1 := by
      change 0 < 1 + F.shift _
      rw [l]
      exact_mod_cast hab
    exact ⟨d,(c.rank d).trans (diagonal_score v n A B)⟩
  · change Label.mk (vgram (F.domain _) (F.T _) _ _) (s.vomega (F.domain _) (F.T _) _ _) = _
    rw [c.omega,c.gram,omega_fits hf]
    exact b

end OAI.NumberTheory.Langlands.ED.Physical
