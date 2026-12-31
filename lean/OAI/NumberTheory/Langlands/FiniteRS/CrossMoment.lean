module

public import OAI.NumberTheory.Langlands.FiniteRS.CrossCore
public import OAI.NumberTheory.Langlands.FiniteRS.CrossBounds
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth
import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! # Moments of the crossing operator -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct Matrix.Norms.Elementwise

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

abbrev Levi (a b : ℕ) (K : Type) [CommRing K] := MGL a K × MGL b K

section
omit [LocalFld K] [IsUltrametricDist K]

def act (d : Levi a b K) (Y : Matrix (Fin a) (Fin b) K) :=
  d.1.val * Y * d.2⁻¹.val

lemma act_one (Y : Matrix (Fin a) (Fin b) K) : act 1 Y = Y := by simp [act]

lemma act_mul (d e : Levi a b K) (Y) : act (d*e) Y = act d (act e Y) := by
  simp only [act, Prod.fst_mul, Prod.snd_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

lemma continuous_act (d : Levi a b K) : Continuous (act d) :=
  (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

lemma block_rad (h : a+b=n) (d : Levi a b K) (Y) :
    block₂ a b h d * rad₂ a b h Y = rad₂ a b h (act d Y) * block₂ a b h d :=
  block₂_mul_rad₂ ..

lemma rad_block (h : a+b=n) (d : Levi a b K) (Y) :
    rad₂ a b h Y * block₂ a b h d = block₂ a b h d * rad₂ a b h (act d⁻¹ Y) := by
  rw [block_rad, ← act_mul, mul_inv_cancel, act_one]
end

omit [LocalFld K] in
lemma norm_act (d : Levi a b K) (h : d.1 ∈ maxK a K) (h' : d.2 ∈ maxK b K) (Y) :
    ‖act d Y‖ = ‖Y‖ := by
  have le (e : Levi a b K) (ha : e.1 ∈ maxK a K) (hb : e.2 ∈ maxK b K) (X) :
      ‖act e X‖ ≤ ‖X‖ := by
    refine (ultra_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((Matrix.norm_le_iff zero_le_one).mpr
        (norm_le_one_of_mem_maxK ((maxK b K).inv_mem hb)))).trans ?_)
    exact (ultra_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((Matrix.norm_le_iff zero_le_one).mpr (norm_le_one_of_mem_maxK ha)))
  apply le_antisymm (le d h h' Y)
  simpa only [← act_mul, inv_mul_cancel, act_one] using
    le d⁻¹ ((maxK a K).inv_mem h) ((maxK b K).inv_mem h') (act d Y)

section
variable [MeasurableSpace K] [BorelSpace K] [Analysis]

lemma integral_act (d : Levi a b K) (F : Matrix (Fin a) (Fin b) K → ℂ) :
    ∫ Y, F (act d⁻¹ Y) ∂rect ψ = (deltaHalf d : ℂ)^2 * ∫ Y, F Y ∂rect ψ := by
  have emb : MeasurableEmbedding (act d⁻¹) := by
    let e : Matrix (Fin a) (Fin b) K ≃ᵐ Matrix (Fin a) (Fin b) K :=
      { toFun := act d⁻¹
        invFun := act d
        left_inv X := by rw [← act_mul, mul_inv_cancel, act_one]
        right_inv X := by rw [← act_mul, inv_mul_cancel, act_one]
        measurable_toFun := (continuous_act _).measurable
        measurable_invFun := (continuous_act _).measurable }
    exact e.measurableEmbedding
  have l := @Jacobian.left K _ inferInstance _ _ _ _ d.1⁻¹ (rect (b:=b) ψ) _
  have r := @Jacobian.right K _ inferInstance _ _ _ _ d.2 (rect (a:=a) ψ) _
  have map : MeasurePreserving (act d⁻¹) (rect ψ)
      (leftFactor b d.1⁻¹ • leftFactor a d.2 • rect ψ) := by
    have eq : act d⁻¹ = (· * d.2.val) ∘ (d.1⁻¹.val * ·) := by ext; simp [act]
    rw [eq]
    refine ⟨r.1.comp l.1, ?_⟩
    rw [← Measure.map_map r.1 l.1, l.map_eq, Measure.map_smul _ r.1.aemeasurable, r.map_eq]
  rw [map.integral_comp emb F, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    leftFactor_smul, leftFactor_smul, ← mul_assoc]
  congr 1
  obtain ⟨x,y⟩ := d
  rw [deltaHalf_nu, mul_pow, sq, sq, ← nu_add, ← nu_add,
    show (b:ℂ)/2 + b/2 = b by ring, show -(a:ℂ)/2 + -a/2 = -a by ring]
  congr 1
  rw [nu_neg]
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, inv_mul_cancel, map_one])

end

/-- Moment evaluation, encoding a tensor in the upper induction fiber via Whittaker values. -/
def obs (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) : π.outer σ →ₗ[ℂ] ℂ :=
  (deltaHalf d : ℂ) • (tensorEval L.val S.val).comp ((π.outer σ).ρ d)

omit [IsUltrametricDist K] in
lemma obs_eq (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) (v) :
    obs L S d v = (deltaHalf d : ℂ) * tensorEval L.val S.val ((π.outer σ).ρ d v) := rfl

omit [IsUltrametricDist K] in
lemma obs_mul (L : wh ψ π) (S : wh ψ σ) (d e : Levi a b K) (v) :
    obs L S (d*e) v = obs L S d ((deltaHalf e : ℂ) • (π.outer σ).ρ e v) := by
  rw [map_smul, smul_eq_mul, obs_eq, obs_eq, map_mul, Units.val_mul, map_mul]
  rw [mul_comm (deltaHalf d : ℂ), mul_assoc]
  rfl

def observe (ψ : AddCharacter K) (π : SmRep (MGL a K)) (σ : SmRep (MGL b K)) :
    π.outer σ →ₗ[ℂ] (wh ψ π → wh ψ σ → Levi a b K → ℂ) where
  toFun v L S d := obs L S d v
  map_add' _ _ := by ext; exact map_add _ _ _
  map_smul' _ _ := by ext; exact map_smul _ _ _

variable [MeasurableSpace K] [BorelSpace K] (h : a+b=n)

def moment (ψ : AddCharacter K) (f : lowerProdAt h π σ)
    (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) :=
  ∫ Y, ev h π σ L.val S.val (rad₂ a b h Y * block₂ a b h d) f ∂rect ψ

lemma change_obs [Analysis] (F : Matrix (Fin a) (Fin b) K → ℂ)
    (f : lowerProdAt h π σ) (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) :
    (∫ Y, F (act d⁻¹ Y) *
      ev h π σ L.val S.val (rad₂ a b h Y * block₂ a b h d) f ∂rect ψ) =
    ∫ Y, F Y * obs L S d (lowerEval h π σ (rad₂ a b h Y) f) ∂rect ψ := by
  simp_rw [rad_block]
  rw [integral_act d (fun Y => F Y *
    ev h π σ L.val S.val (block₂ a b h d * rad₂ a b h Y) f)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  dsimp only
  rw [ev_eq, lowerEval_block, map_smul, smul_eq_mul, obs_eq, mul_left_comm _ (F Y),
    ← mul_assoc (_ ^ 2), sq, mul_assoc _ _ (_⁻¹),
    mul_inv_cancel₀ (Units.ne_zero _), mul_one]
  rfl

lemma moment_obs [Analysis] (f : lowerProdAt h π σ)
    (L : wh ψ π) (S : wh ψ σ) (d : Levi a b K) :
    moment h ψ f L S d = ∫ Y, obs L S d (lowerEval h π σ (rad₂ a b h Y) f) ∂rect ψ := by
  simpa only [one_mul, moment] using change_obs h (fun _ => 1) f L S d

lemma moment_block (f : lowerProdAt h π σ)
    (L : wh ψ π) (S : wh ψ σ) (d e : Levi a b K) :
    moment h ψ ((lowerProdAt h π σ).ρ (block₂ a b h e) f) L S d =
    moment h ψ f L S (d*e) := by simp only [moment, ev_ρ, mul_assoc, map_mul]

lemma moment_rad (f : lowerProdAt h π σ) (Z) :
    moment h ψ ((lowerProdAt h π σ).ρ (rad₂ a b h Z) f) = moment h ψ f := by
  funext L S d
  have eq Y : rad₂ a b h Y * block₂ a b h d * rad₂ a b h Z =
      rad₂ a b h (Y + act d Z) * block₂ a b h d := by
    rw [mul_assoc, block_rad, rad₂_add, mul_assoc]
  simp only [moment, ev_ρ, eq]
  exact integral_add_right_eq_self
    (fun Y => ev h π σ L.val S.val (rad₂ a b h Y * block₂ a b h d) f) _

lemma conv_rad (hc : Converges h ψ π σ) (f : lowerProdAt h π σ)
    (L : wh ψ π) (S : wh ψ σ) (g : MGL n K) :
    Integrable (fun Y => ev h π σ L.val S.val (rad₂ a b h Y * g) f) (rect ψ) := by
  refine (hc L S f ((swap₂ b a (rev h))⁻¹ * g)).congr (Eventually.of_forall fun Y => ?_)
  dsimp only
  rw [cross, mul_assoc, mul_inv_cancel_left]

lemma moment_add (hc : Converges h ψ π σ) (f f' : lowerProdAt h π σ) :
    moment h ψ (f+f') = moment h ψ f + moment h ψ f' := by
  funext L S d
  simp only [Pi.add_apply, moment, map_add]
  exact integral_add (conv_rad h hc _ _ _ _) (conv_rad h hc _ _ _ _)

lemma moment_smul (f : lowerProdAt h π σ) (c : ℂ) :
    moment h ψ (c • f) = c • moment h ψ f := by
  funext L S d
  simp only [moment, map_smul, Pi.smul_apply, integral_smul]
end OAI.NumberTheory.Langlands.FiniteRS
