module

public import OAI.NumberTheory.Langlands.ArchRS.GJ.EvalFE
public import OAI.NumberTheory.Langlands.ArchRS.GJ.Projection
public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.Arch.ModerateGrowth.Growth
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.MGL.BasicLemmas
import OAI.NumberTheory.Langlands.Parabolic

/-!
# GJ integral on the principal series
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArchRS.GJ

open Arch MGL Filter _root_.MeasureTheory
open scoped SchwartzMap Matrix.Norms.Elementwise Topology
attribute [local instance low] archAlgebra LocalFld.finiteDimensional
set_option autoImplicit false

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

local notation "s₁" => Blocks.ones n
local notation "S" => Blocks.lowerSpec s₁ K
variable (χ : Fin n → LocalChar K)

/-- Evaluation functional. -/
def ev : (principal χ).Smooth →L[ℂ] ℂ :=
  ((s₁).leviLine χ).sVal.comp ((S).eval _)

section

variable [HasArchInd]

lemma separates_ev : Separates (ev χ) := by
  intro v hv
  apply (S).sect_injective
  funext g
  obtain ⟨p, k, rfl⟩ := (S).factorization g
  rw [(S).sect_emb, (S).sect_emb]
  have he : (S).sect ((s₁).leviLine χ) v k.val = 0 := hv k
  have he' : (S).sect ((s₁).leviLine χ) 0 k.val = 0 :=
    map_zero ((S).sectAt _ _)
  rw [he, he']

lemma transforms_ev (v : (principal χ).Smooth) :
    Transforms .lo χ (coeff (ev χ) v) := by
  intro t u g
  let p : (s₁).lower K := ⟨elem .lo t u, by
    rw [Blocks.mem_lower_iff_transpose]
    change transpose (diag t * transpose u) ∈ MGL.borel n K
    rw [transpose_mul, transpose_transpose, transpose_diag]
    exact (MGL.borel n K).mul_mem (unip_le_borel u.prop) (diag_mem_borel _)⟩
  have hd : (fun i => det ((s₁).lowerProj p i)) = t := by
    funext i
    apply Units.ext
    change (_ : Matrix (Fin 1) (Fin 1) K).det = _
    rw [Matrix.det_fin_one, Blocks.lowerProj_apply, Blocks.coord_ones]
    exact elem_diag .lo t u i
  change principalSect χ v (p.val * g) = _ * principalSect χ v g
  rw [principalSect_lower, Blocks.lowerSpec_half,
    ← borelDelta_det, hd, Blocks.leviChar_apply, Units.coe_prod]
  simp_rw [show ∀ i, det ((s₁).lowerProj p i) = t i from congrFun hd]
  rfl

end

variable {π : HilbRep (MGL n K)}

lemma continuous_coeff (L : π.Smooth →L[ℂ] ℂ) (v : π.Smooth) : Continuous (coeff L v) :=
  L.continuous.comp (π.continuous_sρ v)

variable [MeasurableSpace K] [BorelSpace K]

lemma converges_coeff [ModerateGrowth] (L : π.Smooth →L[ℂ] ℂ) (a : LocalChar K) :
    ∀ᶠ s in comap Complex.re atTop, ∀ v : π.Smooth,
      Converges a (coeff L v) s ∧ Converges a (coeff L v ∘ contragredient) s := by
  obtain ⟨d, hd⟩ := ModerateGrowth.coeff π L
  filter_upwards [converges_right n a d] with s hs v
  have hc := continuous_coeff L v
  refine ⟨hs _ ⟨hc, hd v⟩, hs _ ⟨hc.comp continuous_contragredient, ?_⟩⟩
  obtain ⟨C, hC, h⟩ := hd v
  refine ⟨C, hC, fun g => ?_⟩
  rw [← localHeight_contragredient]
  exact h _

/-- Operator-valued continuation in finite scalar form. -/
def Expansion (θ : MGL n K ≃* MGL n K) (P : Test n K) (a : LocalChar K)
    (v : π.Smooth) {ι : Type} [Fintype ι] (w : ι → π.Smooth) (c : ι → Mer) : Prop :=
  ∀ᶠ s in comap Complex.re atTop,
    (∀ i, c i ∈ Mer.Reg s) ∧
    ∀ L : π.Smooth →L[ℂ] ℂ, Converges a (coeff L v ∘ θ) s →
      Z P a (coeff L v ∘ θ) s = ∑ i, c i s * L (w i)

lemma Interp.expansion {θ : MGL n K ≃* MGL n K} {P : Test n K} {a : LocalChar K}
    {L : π.Smooth →L[ℂ] ℂ} {v : π.Smooth} {d} {k : Fin d → maxK n K}
    {w : Fin d → π.Smooth} {c : Fin d → Mer} (h : Interp L θ P a k w)
    (hi : ∀ᶠ s in comap Complex.re atTop, Converges a (coeff L v ∘ θ) s)
    (hc : ∀ i, IsZ P a (fun x => coeff L v ((k i).val * θ x)) (c i)) :
    Expansion θ P a v w c := by
  have hc' (i) : IsZ P a (coeff (shift L (k i).val) v ∘ θ) (c i) := by
    simpa only [Function.comp_def, coeff_shift] using hc i
  unfold IsZ at hc'
  filter_upwards [hi, eventually_all.mpr hc'] with s hs hc
  replace hc := fun i => hc i (hs.shift _)
  refine ⟨fun i => (hc i).1, fun L' hL => ?_⟩
  rw [h hs hL]
  simp_rw [(hc _).2]

/-- The FE assertion for a test pair. -/
def PairFE (π : HilbRep (MGL n K)) (P Q : Test n K) (a : LocalChar K) (γ : Mer) : Prop :=
  ∀ v : π.Smooth, ∃ (d : ℕ) (w : Fin d → π.Smooth) (c : Fin d → Mer),
    (∀ i, π.KFinite (maxK n K) (w i)) ∧
    Expansion (.refl _) P a v w c ∧
    Expansion contragredient Q a⁻¹ v w (fun i => Mer.reflect 1 (γ * c i))

local notation "ψ" => stdCharacter K

theorem principal_pairFE [Iwasawa n K] [TriAux K] [LocalTateAt K] [VecFourier]
    [HasArchInd] [ModerateGrowth] (wc : WeakCompact (principal χ))
    {P : Test n K} (hp : P ∈ matGauss n n K) (hq : matFT ψ P ∈ matGauss n n K)
    (a : LocalChar K) :
    PairFE (principal χ) P (matFT ψ P) a (twistGamma χ a).val := by
  obtain ⟨d, k, w, hw, hi, hj⟩ := exists_interp_pair (separates_ev χ) wc hp hq a
  intro v
  choose c hc hc' using fun i =>
    compact_fe (transforms_ev χ v) (continuous_coeff ..) hp a (k i)
  refine ⟨d, w, c, hw, hi.expansion ?_ hc, hj.expansion ?_ hc'⟩
  · exact (converges_coeff (ev χ) a).mono fun _ h => (h v).1
  · exact (converges_coeff (ev χ) a⁻¹).mono fun _ h => (h v).2

variable [HasArchInd]

omit [MeasurableSpace K] [BorelSpace K] in
lemma principal_scalar (z : Kˣ) (v : (principal χ).Smooth) :
    (principal χ).sρ (scalar (Fin n) z) v = ((∏ i, χ i) z : ℂ) • v := by
  let t := fun _ : Fin n => z
  have he : elem .lo t 1 = scalar (Fin n) z := by
    simp [elem, t, diag_const]
  have hh : half .lo t = 1 := by simp [half, t, borelDelta_apply, (uvol_pos z).ne']
  have hz : (∏ i, χ i) z = ∏ i, χ i z :=
    map_prod (⟨⟨fun a : LocalChar K => a z, rfl⟩, fun _ _ => rfl⟩ : LocalChar K →* ℂˣ) χ _
  apply principalSect_injective χ
  funext g
  change coeff (ev χ) _ g = coeff (ev χ) _ g
  rw [← coeff_mul, ← Matrix.GeneralLinearGroup.scalar_commute,
    ← he, transforms_ev, hh, map_smul, Pi.smul_apply, smul_eq_mul, hz, Units.coe_prod]
  simp [t]

private def sign (a : LocalChar K) : ℂ :=
  ((∏ i, χ i) (-1) : ℂ) * (a (-1) : ℂ)^n

private lemma Z_neg (L : (principal χ).Smooth →L[ℂ] ℂ) (v : (principal χ).Smooth)
    (a : LocalChar K) (s : ℂ) {P Q : Test n K} (h : ∀ x, Q x = P (-x)) :
    Z Q a⁻¹ (coeff L v ∘ contragredient) s =
      sign χ a * Z P a⁻¹ (coeff L v ∘ contragredient) s := by
  let z : MGL n K := scalar (Fin n) (-1)
  have hc : contragredient z = z := by
    rw [contragredient_scalar, ← map_inv]
    simp [z]
  have hv : z.val = -1 := by
    change Matrix.scalar _ (-1) = _
    rw [map_neg, map_one]
  have hw : wt a⁻¹ s z = (a (-1) : ℂ)^n := by
    have hd : det z = (-1)^n := by simp [z, Matrix.GeneralLinearGroup.det_scalar]
    have hm : detNorm z = 1 := by
      change uvol (det z) = 1
      rw [hd, map_pow, uvol_eq_modulus, coe_modulus]
      simp
    rw [wt_apply, hd, map_pow, nu_apply, hm, ContinuousMonoidHom.inv_apply, ← map_inv]
    simp
  rw [Z, Z, ← integral_mul_left_eq_self _ z, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fn, Function.comp_apply, coeff_apply, map_mul, hc, hw, h, Units.val_mul, hv,
    neg_one_mul, neg_neg]
  rw [mul_apply_eq_comp, principal_scalar, map_smul, smul_eq_mul]
  unfold sign
  ring

lemma PairFE.minus [VecFourier] {χ : Fin n → LocalChar K} {P : Test n K} {a : LocalChar K}
    (h : PairFE (principal χ) P (matFT ψ P) a (twistGamma χ a).val)
    (hψ : ψ ≠ 1) :
    PairFE (principal χ) P (matFT ψ⁻¹ P) a (minusGamma χ a) := by
  intro v
  obtain ⟨d, w, c, hw, hi, hj⟩ := h v
  refine ⟨d, w, c, hw, hi, ?_⟩
  have he (i) : Mer.reflect 1 (minusGamma χ a * c i) =
      Mer.const (sign χ a) * Mer.reflect 1 ((twistGamma χ a).val * c i) := by
    rw [minusGamma, mul_assoc, map_mul, Mer.reflect_const]
    rfl
  simp_rw [he]
  filter_upwards [hj] with s hs
  refine ⟨fun i => (Mer.Reg s).mul_mem (Mer.const_mem_Reg ..) (hs.1 i), fun L conv => ?_⟩
  rw [Z_neg χ L v a s (matFT_inv hψ P), hs.2 L conv, Finset.mul_sum]
  simp only [Mer.const_mul_apply, mul_assoc]

end OAI.NumberTheory.Langlands.ArchRS.GJ
