module

public import OAI.NumberTheory.Langlands.Arch.Spherical.Twist
import OAI.NumberTheory.Langlands.Arch.Spherical.Compact
import OAI.NumberTheory.Langlands.Continuity
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Passing the estimate through induction

The estimate on the Levi is used pointwise inside the compact integral
for the induced coefficient. Here the compact integrations on both
sides let us insert two independent compact rotations on the Levi too.
The resulting product of Xi factors, times the half modulus, has
compact integral Xi by the factorization of `P`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Arch.Spherical

open MeasureTheory.Langlands

open MGL Blocks _root_.MeasureTheory
open scoped InnerProductSpace

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {n : ℕ}
variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)

private def emb (q : ∀ i, maxK (s.size i) K) : maxK n K :=
  ⟨_, (s.block_mem_maxK (inc q)).mpr fun i => (q i).property⟩

variable [MeasurableSpace K] [BorelSpace K]

private def profile (x : MGL n K) :=
  ∫ q, P ((emb s q).val * x) ∂dk s.size

private lemma profile_par (p : s.lower K) (l : maxK n K) :
    profile s (p.val * l.val) =
      (s.lowerSpec K).half p * ∏ i, Xi (s.lowerProj p i) := by
  have e q : P ((emb s q).val * (p.val * l.val)) =
      (s.lowerSpec K).half p * ∏ i, P ((q i).val * s.lowerProj p i) := by
    rw [← mul_assoc,P_right]
    change P (s.lowerBlock (inc q) * p).val = _
    rw [P_parts s, map_mul, half_k s (s.lowerBlock (inc q)) (emb s q).property, one_mul, map_mul, lowerProj_lowerBlock]
    rfl
  unfold profile dk
  simp only [e,integral_const_mul]
  rw [integral_fintype_prod_eq_prod
    (fun i (k : maxK (s.size i) K) => P (k.val * s.lowerProj p i))]
  rfl

set_option synthInstance.maxSize 256 in
private lemma profile_mass (g : MGL n K) :
    Integrable (fun k : maxK n K => profile s (k.val * g)) (haarProb _) ∧
      (∫ k : maxK n K, profile s (k.val * g) ∂haarProb _) = Xi g := by
  have c : Continuous (fun z : maxK n K × (∀ i, maxK (s.size i) K) =>
      P ((emb s z.2).val * (z.1.val * g))) :=
    continuous_P.comp (((s.continuous_block.comp (inc.continuous.comp continuous_snd))).mul
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  have h := ci (μ:=(haarProb _).prod (dk s.size)) c
  refine ⟨h.integral_prod_left,?_⟩
  have e (q) : (∫ k : maxK n K, P ((emb s q).val * (k.val * g)) ∂haarProb _) = Xi g := by
    conv_rhs => rw [Xi, ← integral_mul_left_eq_self _ (emb s q)]
    simp [mul_assoc]
  unfold profile
  rw [integral_integral_swap h]
  simp [e]

variable [IsArch K] [HasArchCell]
variable {τ : HilbRep (∀ i, MGL (s.size i) K)} {b : ℝ}
variable (w v : (s.lowerSpec K).sections τ)

omit [MeasurableSpace K] [BorelSpace K] [IsArch K] [HasArchCell] in
private lemma transform (p : s.lower K) (g : MGL n K) :
    w.val (p.val * g) = ((s.lowerSpec K).half p : ℂ) • τ.ρ (s.lowerProj p) (w.val g) :=
  w.property.2 p g

omit [MeasurableSpace K] [BorelSpace K] [IsArch K] [HasArchCell] in
private lemma emb_mul (q) (g : MGL n K) :
    w.val ((emb s q).val * g) = τ.ρ (inc q) (w.val g) := by
  change w.val ((s.lowerBlock (inc q)).val * g) = _
  rw [transform, half_k s _ (show (s.lowerBlock (inc q)).val ∈ maxK n K from
    (emb s q).property), Complex.ofReal_one, one_smul, lowerProj_lowerBlock]

private def pair (g : MGL n K) (k : maxK n K × maxK n K) :=
  ‖⟪w.val k.1.val, v.val (g * k.2.val)⟫_ℂ‖

private lemma move (H : Controlled s b τ) (p : s.lower K) (l : maxK n K)
    (k : maxK n K × maxK n K) (r t) :
    pair s w v (p.val * l.val) ((emb s r⁻¹, l⁻¹ * emb s t⁻¹) * k) =
      (s.lowerSpec K).half p *
      ‖⟪w.val k.1.val, τ.ρ (inc r * s.lowerProj p * (inc t)⁻¹) (v.val k.2.val)⟫_ℂ‖ := by
  have iso (x y : τ) : ⟪τ.ρ (inc r) x, τ.ρ (inc r) y⟫_ℂ = ⟪x,y⟫_ℂ :=
    LinearIsometry.inner_map_map
      (⟨(τ.ρ (inc r)).toLinearMap, H.norm r⟩ : τ →ₗᵢ[ℂ] τ) _ _
  simp only [pair, Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_inv,
    mul_assoc, mul_inv_cancel_left]
  rw [transform,emb_mul,emb_mul,map_inv inc,map_inv inc, inner_smul_right, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ((s.lowerSpec K).half_pos p).le]
  rw [← iso, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel,map_one,one_apply_eq_self,map_mul,map_mul]
  rfl

local notation "S" => s.lowerSpec K

private lemma sec_inner :
    ⟪(S).encode τ w,(S).encode τ v⟫_ℂ =
      ∫ k : maxK n K, ⟪w.val k.val,v.val k.val⟫_ℂ ∂haarProb _ := by
  have : CompactSpace (S).K := (S).compact
  rw [((S).compactModel τ).inner_eq, (S).kMean_eq]
  rfl

private lemma sec_energy :
    (∫ k : maxK n K, ‖w.val k.val‖^2 ∂haarProb _) = ‖(S).encode τ w‖^2 := by
  have i := (w.property.1.comp
    (show Continuous (fun k : maxK n K => k.val) from continuous_subtype_val))
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ) ((S).encode τ w), sec_inner,
    ← integral_re ((i.inner i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [inner_self_eq_norm_sq]

set_option synthInstance.maxSize 256 in
private lemma pointwise (H : Controlled s b τ) (a : Fin n → Kˣ) (u : maxK n K) :
    (∫ k, pair s w v (u.val * diag a) k ∂haarProb _) ≤
      profile s (u.val * diag a) * diagWeight a ^ b *
        (‖(S).encode τ w‖^2 + ‖(S).encode τ v‖^2) := by
  obtain ⟨p,l,e⟩ := s.iwasawa_lower (u.val * diag a)
  have cw : Continuous (fun k : maxK n K => w.val k.val) :=
    w.property.1.comp continuous_subtype_val
  have cv : Continuous (fun k : maxK n K => v.val k.val) :=
    v.property.1.comp continuous_subtype_val
  rw [e,profile_par, ← sec_energy, ← sec_energy,
    ← pair_energy (f:=fun k : maxK n K => ‖w.val k.val‖ ^ 2)
      (g:=fun k => ‖v.val k.val‖ ^ 2) (cw.norm.pow 2) (cv.norm.pow 2), ← integral_const_mul]
  refine via_shift (μ:=two s.size) _ _ ?_
    (fun z => (emb s z.1⁻¹, l⁻¹ * emb s z.2⁻¹))
    (fun k z => (S).half p * ‖⟪w.val k.1.val,
      τ.ρ (inc z.1 * s.lowerProj p * (inc z.2)⁻¹) (v.val k.2.val)⟫_ℂ‖)
    ?_ (fun k z => move s w v H p l k z.1 z.2) ?_
  · exact continuous_const.mul (((cw.comp continuous_fst).norm.pow 2).add
      ((cv.comp continuous_snd).norm.pow 2))
  · exact continuous_const.mul
      (((cw.comp (continuous_fst.comp continuous_fst)).inner
        (τ.continuous_ρ_apply (by fun_prop)
          (cv.comp (continuous_snd.comp continuous_fst)))).norm)
  · intro k
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (H.bound u l a p e ..) ((S).half_pos p).le).trans ?_
    exact le_of_eq (by ring)

set_option synthInstance.maxSize 256 in
private lemma sections_est (H : Controlled s b τ) (a : Fin n → Kˣ) :
    (∫ k : maxK n K × maxK n K, ‖⟪(S).encode τ w,
      ((S).ind τ).ρ (k.1.val * diag a * k.2.val) ((S).encode τ v)⟫_ℂ‖ ∂haarProb _) ≤
      Xi (diag a) * diagWeight a ^ b *
        (‖(S).encode τ w‖^2 + ‖(S).encode τ v‖^2) := by
  let F := fun u : maxK n K => pair s w v (u.val * diag a)
  have c : Continuous (Function.uncurry F) := by
    unfold F pair Function.uncurry
    have cw := w.property.1
    have cv := v.property.1
    fun_prop
  refine le_trans ?_ (le_trans (shuffle F c).le ?_)
  · have t : Continuous (fun z : (maxK n K × maxK n K) × maxK n K =>
        ((z.2*z.1.1),(z.2,z.1.2))) := by fun_prop
    have c' : Continuous (Function.uncurry fun (k : maxK n K × maxK n K) z => F (z*k.1) (z,k.2)) := c.comp t
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      (ci (ca c')) (.of_forall fun k => ?_)
    dsimp only
    rw [← (S).encode_shift,sec_inner]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    simp only [IndSpec.shift_apply, F, pair, Subgroup.coe_mul,mul_assoc]
  · obtain ⟨i,m⟩ := profile_mass s (diag a)
    rw [← m, ← integral_mul_const, ← integral_mul_const]
    exact integral_mono (ci (ca c)) ((i.mul_const _).mul_const _) (pointwise s w v H a)

set_option synthInstance.maxSize 256 in
public theorem induced (H : Controlled s b τ) (a : Fin n → Kˣ)
    (L : s.lowerInd τ →L[ℂ] ℂ) (x : s.lowerInd τ) :
    (∫ k : maxK n K × maxK n K, ‖L ((s.lowerInd τ).ρ (k.1.val * diag a * k.2.val) x)‖ ∂haarProb _) ≤
      2 * (Xi (diag a) * diagWeight a ^ b) * ‖L‖ * ‖x‖ := by
  refine bilinear _ _ ?_ L x
  refine extend_avg (s.lowerInd τ) ((S).compactModel τ).dense (by fun_prop) _ ?_
  rintro _ ⟨w,rfl⟩ _ ⟨v,rfl⟩
  exact sections_est s w v H a

end OAI.NumberTheory.Langlands.Arch.Spherical
