module

public import OAI.NumberTheory.Langlands.FiniteRS.EqualOps
public import OAI.NumberTheory.Langlands.FiniteRS.Criterion
import OAI.NumberTheory.Langlands.FiniteRS.CompareCross
import OAI.NumberTheory.Langlands.FiniteRS.JacquetGrowth

/-!
# Change of additive character

At equal rank m, compare ratio for ψ and ψₐ by applying FE twice,
to W and to W(D −), D = diag(a^{m−1},...,1), z = scalar(a).
Primal integral: substitute D⁻¹ x. Dual (after writing as primal via tilde):
substitute D⁻¹ x z⁻¹. The quotient measure in the new FE is chosen
to match exactly this substitution. `shift_raw` records the factors directly
in terms of determinant norms. The needed scalar identity uses `flip_scale`
with g=1 rather than computing det D explicitly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Matrix.GeneralLinearGroup Filter _root_.MeasureTheory BZ MGL

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : ℕ} {ψ : AddCharacter K} {π τ : SmRep (MGL m K)}
  {W W' : MGL m K → ℂ} {Φ : (Fin m → K) → ℂ}

variable (K) in
class FourierScale [MeasurableSpace K] [BorelSpace K] : Prop where
  scale {ψ : AddCharacter K} (hψ : ψ ≠ 1) (a : Kˣ)
      {m : ℕ} {Φ : (Fin m → K) → ℂ} (hΦ : IsLocalSB Φ) (y) :
    (ψ.scale a).fourierVec Φ y =
      nu (1/2) (scalar (Fin m) a) * ψ.fourierVec Φ ((a:K) • y)

variable (a : Kˣ)

abbrev scaleW (W : MGL m K → ℂ) (a : Kˣ) := fun g => W (scaleDiag m a * g)

local notation "z" => scalar (Fin m) a
local notation "D" => scaleDiag m a


section
omit [LocalFld K] [IsUltrametricDist K]

lemma row_diag (g : MGL m K) : lastRow (D * g) = lastRow g := by
  ext i
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [lastRow_apply,lastRow_apply,scaleDiag_apply,diag_mul_apply]
    simp

lemma row_scalar (g : MGL m K) : lastRow (g * z) = (a:K) • lastRow g := by
  ext i
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [lastRow_apply,← diag_const,mul_diag_apply,mul_comm,Pi.smul_apply,lastRow_apply]
    rfl

lemma flip_scale (g : MGL m K) :
    D * flip (D⁻¹ * g * z⁻¹) = scalar (Fin m) (a^m) * flip g := by
  have e : D * long m K * D * z = scalar (Fin m) (a^m) * long m K := by
    rw [mul_assoc,scaleDiag_apply,mul_assoc,← mul_assoc (long ..),long_mul_diag,
      mul_assoc, ← scalar_commute a (long ..), ← diag_const, ← diag_const,
      ← mul_assoc _ _ (long ..), ← map_mul, ← mul_assoc _ _ (long ..), ← map_mul]
    congr 2
    ext1 i
    simp only [Pi.mul_apply,Function.comp_apply,Fin.rev_rev,
      ← pow_add, ← pow_succ]
    rw [show i.rev.val + (i.val + 1) = m by simp [Fin.rev]]
  rw [flip,flip,map_mul,map_inv,contragredient_scalar,inv_inv,map_mul,map_inv,
    mul_assoc, ← scalar_commute a (contragredient g)]
  rw [← mul_assoc (scalar _ _) _ (contragredient g), ← e]
  simp [mul_assoc, scaleDiag_apply, contragredient_diag]

end

omit [LocalFld K] [IsUltrametricDist K] in
lemma scaleW_mem (hw : W ∈ Whittaker ψ π) : scaleW W a ∈ Whittaker (ψ.scale a) π := by
  refine Whittaker_induction_on hw ?_ ?_ ?_ ?_
  · intro L v
    rw [show scaleW (whFn L v) a = whFn (whScale L a) v from
      funext fun g => (whFn_whScale ..).symm]
    exact whFn_mem _ _
  · exact (Whittaker _ _).zero_mem
  · exact fun _ _ => (Whittaker _ _).add_mem
  · exact fun c _ => (Whittaker _ _).smul_mem c

variable [MeasurableSpace K] [BorelSpace K] {μ : Measure (MGL m K)}

omit [IsUltrametricDist K] in
lemma IsMeasure.shift_diag (hμ : IsMeasure μ) :
    IsMeasure (μ.map (D * ·)) := by
  have := hμ.sigmaFinite
  obtain ⟨dn, dg, ⟨_, _⟩, hg, h⟩ := hμ.qhaar
  have := hg.haar
  let e : (unip m K) ≃ₜ* (unip m K) :=
    { toFun := scaleUnip a
      invFun := scaleUnip a⁻¹
      left_inv := by intro u; ext : 1; simp [scaleUnip, mul_assoc]
      right_inv := by intro u; ext : 1; simp [scaleUnip, mul_assoc]
      map_mul' := by intros; ext : 1; simp [scaleUnip,mul_assoc]
      continuous_toFun := ((continuous_subtype_val.const_mul _).mul_const _).subtype_mk _
      continuous_invFun := ((continuous_subtype_val.const_mul _).mul_const _).subtype_mk _ }
  have : SecondCountableTopology (unip m K) :=
    inferInstanceAs (SecondCountableTopology ↥(unip m K : Set (MGL m K)))
  refine ⟨(Homeomorph.mulLeft D).measurableEmbedding.sigmaFinite_map, dn.map e, dg,
    ⟨inferInstance, e.isHaarMeasure_map _⟩, hg, h.map_preserving measurable_subtype_coe
      (measurePreserving_mul_left _ _) (r := e) ⟨e.continuous.measurable,rfl⟩ ?_⟩
  intro u g
  change D * (u.val * g) = _
  rw [← mul_assoc, scaleDiag_mul,mul_assoc]
  rfl

lemma Good.shift (g : Good (d:=0) ψ π τ μ) :
    Good (d:=0) (ψ.scale a) π τ (μ.map (D⁻¹ * ·)) :=
  have h : ψ.scale a ≠ 1 := by simpa using g.char
  ⟨g.pos,g.left.change h,g.right.change (inv_ne_one.mpr h),
    by rw [← map_inv]; exact g.measure.shift_diag _⟩

variable [Analysis]

lemma Good.shift_primal (g : Good (d:=0) ψ π τ μ) (t : Tests (d:=0) ψ π τ W W' Φ)
    (L R : MGL m K) {ψ' π' τ' V V' F}
    (g' : Good (d:=0) ψ' π' τ' (μ.map (L * ·))) (t' : Tests (d:=0) ψ' π' τ' V V' F)
    (c : ℂ) (e : ∀ x, V (L*x*R) * V' (L*x*R) * F (lastRow (L*x*R)) =
      c * (W x * W' x * Φ (lastRow x))) :
    primalZ (d:=0) (μ.map (L * ·)) V V' F =
      Mer.const c * (nuMer (L*R) * primalZ (d:=0) μ W W' Φ) := by
  apply mer_ext right_neBot
  filter_upwards [g.primal_right, g'.primal_right] with s h h'
  have f := (t'.primal_lc s).continuous
  have a : Measurable (L * ·) := measurable_const.mul measurable_id
  have b : Continuous (fun x => primal V V' F s (x * R)) :=
    f.comp (continuous_id.mul continuous_const)
  rw [(h' t').eq, ← (g'.measure.right f.measurable (t'.primal_inv s) R).integral_eq,
    integral_map a.aemeasurable b.aestronglyMeasurable,
    Mer.const_mul_apply, Mer.mul_apply (nuMer_reg ..) (h t).reg, (h t).eq,nuMer_apply,
    ← integral_const_mul, ← integral_const_mul]
  simp only [primal_equal,RS.ieqFn,e,map_mul]
  apply integral_congr_ae
  filter_upwards; intro x; ring


variable [FourierScale K] {ω χ : LocalChar K}

private lemma shift_raw (g : Good (d:=0) ψ π τ μ)
    (hπ : HasCentral π ω) (hτ : HasCentral τ χ) :
    eqRatio (ψ.scale a) π τ * nuMer D⁻¹ =
      Mer.const ((ω (a^m) : ℂ) * χ (a^m) * nu (1/2) z) *
        (Mer.reflect 1 (nuMer (D⁻¹*z⁻¹)) * eqRatio ψ π τ) := by
  obtain ⟨W,W',Φ,t,e⟩ := g.test
  have g' := g.shift a
  have inv : (ψ.scale a)⁻¹ = ψ⁻¹.scale a := by ext; simp
  have t' : Tests (d:=0) (ψ.scale a) π τ (scaleW (m:=m) W a) (scaleW W' a) Φ :=
    ⟨scaleW_mem a t.hw,by rw [inv]; exact scaleW_mem a t.hw',t.sb⟩
  have p := g.shift_primal t D⁻¹ 1 g' t' 1 (by
    intro x
    simp only [mul_one,scaleW,mul_inv_cancel_left,one_mul]
    rw [← map_inv,row_diag])
  have q := g.dual_pair.shift_primal (g.tilde_tests t) D⁻¹ z⁻¹ g'.dual_pair
    (g'.tilde_tests t') ((ω (a^m) : ℂ) * χ (a^m) * nu (1/2) z) (by
      intro x
      have ht (V : MGL m K → ℂ) (y) : RS.tilde V y = V (flip y) := rfl
      simp only [ht, scaleW, flip_scale, wh_center hπ t.hw, wh_center hτ t.hw',
        FourierScale.scale g.char a t.sb]
      rw [← map_inv, ← map_inv, row_scalar, row_diag, ← mul_smul, Units.mul_inv, one_smul]
      ring)
  have f := g'.eq_fe t'
  rwa [p,q,map_mul,map_mul (Mer.reflect 1),
    Mer.reflect_const,g.eq_fe t,e,mul_one,mul_one,mul_one,map_one,
    one_mul,eq_comm] at f

abbrev scaleFactor :=
  (MerUnits.expLinear (Real.log (modulus K a))).translate (-(1/2))

section
omit [Analysis] [MeasurableSpace K] [BorelSpace K] [FourierScale K]

omit [IsUltrametricDist K] in
lemma scaleFactor_apply (m : ℕ) (s : ℂ) :
    (scaleFactor a ^ (m*m)).val s =
      nu (s + -(1/2)) (scalar (Fin m) (a^m)) := by
  change (scaleFactor a ^ (m*m)) s = _
  rw [MerUnits.pow_apply, scaleFactor, MerUnits.translate_apply, MerUnits.expLinear_apply,
    ← normPow_det, det_scalar, Fintype.card_fin, ← pow_mul, map_pow, Units.val_pow_eq_pow_val,
    LocalChar.coe_normPow, mul_comm _ (s + _)]

private lemma factor_eq :
    Mer.const (nu (1/2) z) * Mer.reflect 1 (nuMer (D⁻¹*z⁻¹)) =
      (scaleFactor a ^ (m*m)).val * nuMer D⁻¹ := by
  apply good_ext
  filter_upwards [good_reg (scaleFactor a ^ (m*m)).val] with s h
  rw [Mer.const_mul_apply,Mer.reflect_apply,nuMer_apply,Mer.mul_apply h (nuMer_reg ..),
    nuMer_apply,scaleFactor_apply]
  set t := s + -(1/2)
  have e := congrArg (nu t) (flip_scale a (1 : MGL m K))
  rw [mul_one,map_mul,map_mul (nu t) (scalar _ _),nu_flip,nu_flip,map_one,mul_one] at e
  rw [← e, show 1-s = -t+1/2 by unfold t; ring, nu_add, show s = t+1/2 by unfold t; ring,
    nu_add _ t (1/2)]
  rw [map_mul (nu (1/2))]
  have c (u) (x : MGL m K) : nu u x * nu u x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel,map_one]
  linear_combination
    (nu (-t) (D⁻¹*z⁻¹) * nu (1/2) D⁻¹) * c (1/2) z -
    (nu (-t) (D⁻¹*z⁻¹) * nu (1/2) D⁻¹) * c t D

end

lemma Good.ratio_scale (g : Good (d:=0) ψ π τ μ)
    (hπ : HasCentral π ω) (hτ : HasCentral τ χ) :
    eqRatio (ψ.scale a) π τ =
      Mer.const ((ω a : ℂ)^m * (χ a : ℂ)^m) *
        (scaleFactor a ^ (m*m)).val * eqRatio ψ π τ := by
  have hz : nuMer D⁻¹ ≠ 0 := by
    intro h
    have e := nuMer_apply D⁻¹ 0
    rw [h] at e
    simp at e
  apply mul_right_cancel₀ hz
  rw [shift_raw a g hπ hτ,map_mul,map_pow,map_pow,Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val,mul_assoc,← mul_assoc (Mer.const (nu _ _)),factor_eq]
  ring
end OAI.NumberTheory.Langlands.FiniteRS
