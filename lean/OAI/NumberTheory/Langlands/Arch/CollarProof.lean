module

public import OAI.NumberTheory.Langlands.Arch.Detection
public import OAI.NumberTheory.Langlands.ArchIndCell
import OAI.NumberTheory.Langlands.Arch.Collar.CollarGeometry
import OAI.NumberTheory.Langlands.SmoothIntegral
import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete
import OAI.NumberTheory.Langlands.ModularCharacter
import OAI.Analysis.Langlands.ClosedGraph
import OAI.NumberTheory.Langlands.UnipMeasure
import OAI.LieTheory.Langlands.Bump
import OAI.LieTheory.Langlands.Ops

/-!
# Restricting Whittaker functionals to the open cell
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open _root_.MeasureTheory MGL
open scoped Pointwise

namespace Collar

open Analysis.Langlands LieTheory.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {n : ℕ}
  {ι : Type} [Fintype ι] [LinearOrder ι]
  (s : Blocks n ι) (ψ : AddCharacter K) {τ : HilbRep (∀ i, MGL (s.size i) K)}

local notation "U" => s.unipotent K
local notation "S" => s.lowerSpec K
local notation "π" => s.lowerInd τ
local notation "ω" => phase s ψ

def valAt (y : U) : (π).Smooth →L[ℂ] τ := (S).sectAt τ y.val

lemma valAt_sρ (y t : U) (f : (π).Smooth) :
    valAt s y ((π).sρ t.val f) = valAt s (y * t) f := (S).sect_sρ τ ..

variable [HasArchCell]

lemma ext {f g : (π).Smooth} (h : ∀ y, valAt s y f = valAt s y g) : f = g :=
  (s.cellProps K).ext_smooth h

lemma factor {E : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℂ E] [ContinuousSMul ℂ E] [BaireSpace E]
    (V : U → E →L[ℂ] τ) (h : ∀ v, ∃ f, ∀ y, valAt s y f = V y v) :
    ∃ P : E →L[ℂ] (π).Smooth, ∀ v y, valAt s y (P v) = V y v := by
  let j := ContinuousLinearMap.pi (valAt (τ := τ) s)
  have hi : Function.Injective j := fun _ _ e => ext s (congrFun e)
  obtain ⟨P, hP⟩ := closedGraph_factor j hi (ContinuousLinearMap.pi V)
    (fun v => (h v).imp (fun _ => funext))
  exact ⟨P, fun v => congrFun (hP v)⟩

lemma mkP {β : U → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β) :
    ∃ P : τ.Smooth →L[ℂ] (π).Smooth, ∀ v y, valAt s y (P v) = β y • v.val :=
  factor s (fun y => β y • τ.sVal) (mk_lift s hβ sβ)

lemma mkM {β : U → ℂ} (hβ : Smooth β) (sβ : HasCompactSupport β) :
    ∃ M : (π).Smooth →L[ℂ] (π).Smooth, ∀ f y, valAt s y (M f) = β y • valAt s y f :=
  factor s (fun y => β y • valAt (τ := τ) s y) (mk_mult s hβ sβ)

lemma compact_mult {b : U → ℂ} (sb : HasCompactSupport b)
    {M : (π).Smooth →L[ℂ] (π).Smooth}
    (hM : ∀ f y, valAt s y (M f) = b y • valAt s y f)
    {f : (π).Smooth} (sf : HasCompactSupport (fun y => valAt s y f)) :
    HasCompactSupport fun t : U => M ((π).sρ (t⁻¹).val f) := by
  apply HasCompactSupport.of_support_subset_isCompact (sf.inv.mul sb)
  intro t ht
  by_contra h
  refine ht (ext s fun y => ?_)
  rw [map_zero, hM, valAt_sρ]
  by_cases hy : b y = 0
  · rw [hy, zero_smul]
  suffices valAt s (y * t⁻¹) f = 0 by rw [this, smul_zero]
  by_contra hz
  exact h ⟨_,Set.inv_mem_inv.mpr (subset_tsupport _ hz),y,subset_tsupport _ hy,by simp⟩

variable [MeasurableSpace (s.unipotent K)] [BorelSpace (s.unipotent K)]
  (μ : Measure (s.unipotent K)) [μ.IsHaarMeasure]

omit [HasArchCell] in
lemma coeff {f : (π).Smooth} (sf : HasCompactSupport (fun y => valAt s y f)) :
    ∃ w : τ.Smooth, w.val = ∫ z : U, ω z⁻¹ • valAt s z f ∂μ := by
  let u (z : U) := ω z⁻¹ • (S).eval τ ((π).sρ z.val f)
  have hu : τ.SIntegrable μ u := by
    apply τ.sIntegrable_of_hasCompactSupport
    · exact ((ω).continuous.comp continuous_inv).smul
        (((S).eval τ).continuous.comp (((π).continuous_sρ f).comp continuous_subtype_val))
    · refine HasCompactSupport.of_support_subset_isCompact sf fun z hz =>
        subset_tsupport _ (fun h => hz (HilbRep.Smooth.ext ?_))
      change ω z⁻¹ • valAt s z f = 0
      rw [h,smul_zero]
  exact ⟨τ.sIntegral μ u, τ.val_sIntegral hu⟩

/-- Insert a partition of unity localized at `t` in the cell. Integrate in `t` to
recover the section; after applying Whittaker, integrate instead the recentered
section times phase. The latter integral is the wave packet lifted from a single
vector (`w`, the cell integral), giving the desired value. -/
lemma formula
    {b : U → ℂ} (hb : Smooth b) (sb : HasCompactSupport b) (eb : (∫ y, b y ∂μ) = 1)
    {P : τ.Smooth →L[ℂ] (π).Smooth}
    (hP : ∀ v y, valAt s y (P v) = (b y * ω y) • v.val)
    {T : (π).Smooth →L[ℂ] ℂ} (hT : T ∈ wh ψ _)
    {f : (π).Smooth} (sf : HasCompactSupport (fun y => valAt s y f))
    {w : τ.Smooth} (hw : w.val = ∫ z : U, ω z⁻¹ • valAt s z f ∂μ) :
    T f = T (P w) := by
  obtain ⟨M,hM⟩ := mkM (τ := τ) s hb sb
  let F (t : U) := M ((π).sρ (t⁻¹).val f)
  have hF : Continuous F :=
    M.continuous.comp (((π).continuous_sρ f).comp (continuous_subtype_val.comp continuous_inv))
  have sF : HasCompactSupport F := compact_mult s sb hM sf
  have eF (y t : U) : valAt s y (F t) = b y • valAt s (y * t⁻¹) f := by
    unfold F
    rw [hM, valAt_sρ]
  have h1 : (π).SIntegrable μ (fun t => (π).sρ t.val (F t)) := by
    refine (π).sIntegrable_of_hasCompactSupport
      ((π).continuous_sρ_apply continuous_subtype_val hF) ?_
    refine HasCompactSupport.of_support_subset_isCompact sF fun t ht =>
      subset_tsupport _ (fun h => ht ?_)
    dsimp only
    rw [h, map_zero]
  have h2 : (π).SIntegrable μ (fun t => ω t • F t) :=
    (π).sIntegrable_of_hasCompactSupport ((ω).continuous.smul hF) (sF.smul_left (f := fun t => ω t))
  have e1 : (π).sIntegral μ (fun t => (π).sρ t.val (F t)) = f := by
    refine ext s fun y => ?_
    rw [(π).map_sIntegral h1]
    simp only [valAt_sρ, eF, mul_inv_cancel_right]
    rw [integral_smul_const, integral_mul_left_eq_self, eb, one_smul]
  have e2 : (π).sIntegral μ (fun t => ω t • F t) = P w := by
    have := Unimodular.inv μ
    refine ext s fun y => ?_
    rw [(π).map_sIntegral h2, hP]
    conv_rhs => rw [hw, ← integral_mul_left_eq_self _ y, ← integral_inv_eq_self, ← integral_smul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [map_smul, eF, smul_smul, smul_smul, mul_assoc, mul_comm (ω y),
      ← map_mul, mul_inv_rev, inv_inv, inv_mul_cancel_right, mul_comm (ω t)]
  rw [← e1, ← e2, (π).map_sIntegral h1, (π).map_sIntegral h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_smul, phase_apply]
  exact hT ⟨_,s.unipotent_le_unip t.prop⟩ _

lemma conclusion (hd : (S).IsCellMeasure U μ) :
    ∃ β, HasCompactSupport β ∧
      ∀ (τ : HilbRep (∀ i, MGL (s.size i) K)), ∃ P, IsCollar s ψ β (τ := τ) P := by
  obtain ⟨u,hu,su,-,hu₀,eu⟩ := exists_smooth_nonneg_integral_one μ (x := 1) Filter.univ_mem
  let b (y : U) : ℂ := u y
  have hb : Smooth b := hu.clm Complex.ofRealCLM
  have sb : HasCompactSupport b := su.comp_left Complex.ofReal_zero
  have eb : (∫ y, b y ∂μ) = 1 := by simp [b, integral_complex_ofReal, eu]
  let β : U → ℂ := b * ω
  have hβ : Smooth β := hb.mul (smooth_phase s ψ)
  have sβ : HasCompactSupport β := sb.mul_right
  refine ⟨β,sβ,fun τ => ?_⟩
  obtain ⟨P,hP⟩ := mkP (τ := τ) s hβ sβ
  refine ⟨P,hP,fun T hT => ⟨?_,?_⟩⟩
  · apply equivariance s ψ hd hu.continuous hu₀ su eb (fun v => ⟨_,hP v⟩) hT (T ∘ P)
    intro c _ sc ec v f ef
    change ∀ y, valAt s y f = (c y * ω y) • v.val at ef
    apply formula s ψ μ hb sb eb hP hT
    · simp only [ef]
      exact sc.mul_right.smul_right
    · simp only [ef, smul_smul, mul_comm (c _), ← mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        one_mul, integral_smul_const, ec, one_smul]
  · rintro ⟨f,sf,hf⟩ h
    obtain ⟨w,hw⟩ := coeff s ψ μ sf
    exact hf ((formula s ψ μ hb sb eb hP hT sf hw).trans (DFunLike.congr_fun h w))

end Collar

public theorem collar_proof [HasArchCell] : Collar where
  exists_collar {K} _ _ _ {_ _} _ _ s ψ := by
    borelize K
    obtain ⟨μ,hμ,hd⟩ := (s.cellProps K).measure
    exact Collar.conclusion s ψ μ hd

end OAI.NumberTheory.Langlands.Arch
