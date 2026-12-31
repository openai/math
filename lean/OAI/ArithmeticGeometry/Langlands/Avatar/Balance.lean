module

public import OAI.ArithmeticGeometry.Langlands.Avatar.Realization
public import OAI.ArithmeticGeometry.Langlands.AlgHeckeChar.ArchPower
public import OAI.NumberTheory.Langlands.HeckeChar.GlobalExponent
public import OAI.NumberTheory.Langlands.LocalChar.Exponent

public import OAI.ArithmeticGeometry.Langlands.AvatarAPI.GlobalAPI

import OAI.ArithmeticGeometry.Langlands.Avatar.Existence
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.LocalWeil.Degree
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.ArithmeticGeometry.Langlands.PClosure

/-! # Purity from balance of character labels -/

@[expose] public section
noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Avatar

open Analysis.Langlands NumberTheory.Langlands

open _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

open LocalWeil
open scoped ComplexConjugate

class ExponentLaw : Prop where
  localExponent {F : Type} [Field F] [NumberField F] (χ : HeckeChar F) (v : Place F) :
    (χ.localComponent v).exponent = χ.exponent

section Balance
variable [LocalReciprocity] [ExponentLaw]

lemma norm_local (χ : HeckeChar F) (v : Place F) (g : LocalWeil v.Comp) :
    ‖(χ.localComponent v (classGeom _ g) : ℂ)‖ =
      Real.exp ((ntime _ g).toAdd * χ.exponent) := by
  rw [LocalChar.norm_apply,ExponentLaw.localExponent,LocalReciprocity.modulus_classGeom,
    Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

lemma labels_complex (χ : AlgHeckeChar F ℂ) (τ : F →+* ℂ) :
    (χ.label τ : ℝ) + χ.label (ComplexEmbedding.conjugate τ) = 2 * χ.hecke.exponent := by
  have step (v : InfinitePlace F) :
      (χ.label v.oriented : ℝ) + χ.label (ComplexEmbedding.conjugate v.oriented) =
        2 * χ.hecke.exponent := by
    let z : ℂˣ := Units.mk0 ((Real.exp 1 : ℝ) : ℂ) (by simp)
    have h := norm_local χ.hecke v.toPlace (ofComplex _ z)
    rw [χ.hecke_axis,ntime_ofComplex,norm_mul,norm_zpow,norm_zpow,Complex.norm_conj] at h
    have he : ‖(z : ℂ)‖ = Real.exp 1 := by simp [z,Complex.norm_exp]
    rw [he,Real.log_exp, mul_one] at h
    have e := congrArg Real.log h
    rwa [Real.log_exp,Real.log_mul (by positivity) (by positivity),
      Real.log_zpow,Real.log_zpow,Real.log_exp,mul_one,mul_one] at e
  generalize hv : InfinitePlace.mk τ = v
  rcases (v.oriented_pair τ).mp hv with rfl|rfl
  · exact step v
  · simpa using (add_comm _ _).trans (step v)

variable {X : FRep (QpBar p) (AbsGal F)} {χ : AlgHeckeChar F (QpBar p)}

lemma label_pair (χ : AlgHeckeChar F (QpBar p)) (ι : QpBar p →+* ℂ) (τ) :
    (χ.label τ : ℝ) + χ.label (embConj F ι τ) = 2 * (χ.map ι).hecke.exponent := by
  have e : ComplexEmbedding.conjugate (ι.comp τ) = ι.comp (embConj F ι τ) := by ext; simp
  simpa [e] using labels_complex (χ.map ι) (ι.comp τ)

variable [PeriodRings] [LocalWDData] [LocalAvatar]

namespace Realizes

lemma arithWeight_real (h : Realizes χ X) (ι : QpBar p →+* ℂ) :
    (X.arithWeight : ℝ) = 2 * (χ.map ι).hecke.exponent := by
  have e := congrArg (fun f : (F →+* QpBar p) → ℝ => ∑ i, f i) (funext (label_pair χ ι))
  rw [Finset.sum_add_distrib, Equiv.sum_comp _ (fun i => (χ.label i : ℝ)),
    Finset.sum_const,Finset.card_univ,Embeddings.card,nsmul_eq_mul] at e
  simp only [FRep.arithWeight,h.ht,Multiset.sum_singleton,h.dim,Nat.cast_one,mul_one]
  push_cast
  have hf : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [div_eq_iff (by positivity),two_mul,e,mul_comm]

lemma arithWeight (h : Realizes χ X) (ι : QpBar p →+* ℂ) (τ) :
    X.arithWeight = χ.label τ + χ.label (embConj F ι τ) := by
  exact_mod_cast (h.arithWeight_real ι).trans (label_pair χ ι τ).symm

lemma pure (h : Realizes χ X) (ι : QpBar p →+* ℂ) (v : FinPlace F) (g : LocalWeil v.Comp) :
    ‖ι ((X.wd v).r.char g)‖ = (v.q : ℝ) ^ (WeilDegree.deg g * (X.arithWeight : ℝ) / 2) := by
  rw [h.wd, ← AlgHeckeChar.val_map_φ, ← AlgHeckeChar.hecke_fin,norm_local,
    ntime_apply_na,show resCard v.toPlace.Comp = _ from v.resCard_comp,h.arithWeight_real ι,deg_eq]
  rw [Real.rpow_def_of_pos (by exact_mod_cast v.q_pos)]
  change Real.exp ((WeilDegree.deg g : ℝ) * _ * _) = Real.exp (_ * ((WeilDegree.deg g : ℝ) * _ / 2))
  congr 1; ring

end Realizes
end Balance

/-! ## Slopes -/

lemma norm_char {X : FRep (QpBar p) (AbsGal F)} (hc : X.IsContinuous)
    (hd : X.dim = 1) (g) : ‖X.char g‖ = 1 := by
  rw [(FRep.iso_line hd).char,FRep.char_line]
  obtain ⟨a,-,ha⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    hc.continuous_det.norm.continuousOn
  have hle (σ) : ‖X.det σ‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (Units.ne_zero (X.det.toHomUnits a)))
    simpa [norm_mul] using ha (Set.mem_univ (σ*a))
  refine le_antisymm (hle _) ?_
  calc
    _ = ‖X.det g‖ * ‖X.det g⁻¹‖ := by rw [← norm_mul,← map_mul]; simp
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hle _)

lemma card_embed {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (h : (resChar K).val = p) :
    Nat.card (PEmbedding p K) = absDegree K := by
  let := normedAlgebraOfIsometry _ (isometry_pClosure K p h)
  have := LocalFld.finiteDimensional ℚ_[p] K
  rw [Nat.card_congr PEmbedding.algHomEquiv,absDegree_eq_padic_finrank p,
    Nat.card_eq_fintype_card]
  simp

open scoped BigOperators

lemma slope [LocalReciprocity] [GlobalReciprocity]
    {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (χ : AlgHeckeChar F A) (ι : A →+* QpBar p) (v : FinPlace F) (hp : v.p.val = p)
    (g : LocalWeil v.Comp) :
    padSlope v.q ι (χ.φ (Idele.single v.toPlace (classGeom _ g))) =
      WeilDegree.deg g * 𝔼 τ ∈ v.labelFiber ι, (χ.label τ : ℝ) := by
  obtain ⟨X,hX⟩ := realize (χ.map ι)
  have hc := card_embed (K := v.Comp) (p := p) (by rwa [v.resChar_comp])
  rw [padSlope, ← AlgHeckeChar.val_map_φ, ← hX.formula,corrected,norm_mul,
    norm_char hX.continuous hX.dim,one_mul,
    show (χ.map ι).label = fun τ => χ.label ((embComp F ι).symm τ) from rfl,
    log_norm_pCorr_single ι v pEmbeddingRes_surjective hc,
    LocalReciprocity.localTime_classArith,ntime_apply_na,
    show resCard v.toPlace.Comp = _ from v.resCard_comp]
  rw [div_eq_iff (Real.log_pos (by exact_mod_cast v.one_lt_q)).ne']
  change -(-((WeilDegree.deg g : ℝ) * _) * _) = _
  ring

/-! ## The API -/

variable [LocalReciprocity] [GlobalReciprocity]
  [PeriodRings] [LocalWDData] [LocalAvatar]

lemma line {k : (F →+* QpBar p) → ℤ} {w : ℤ} (h : LabelBalanced k w) :
    ∃ X : FRep (QpBar p) (AbsGal F), X.Geometric ∧ X.dim = 1 ∧ ∀ τ, X.ht τ = {k τ} := by
  obtain ⟨χ,rfl⟩ := exists_char h
  obtain ⟨X,hX⟩ := realize χ
  exact ⟨_,hX.geometric,hX.dim,hX.ht⟩

theorem api [GeoAPI] [ExponentLaw] : AvatarAPI where
  exists_line := line
  balanced := by
    intro F _ _ p _ X h hd
    obtain ⟨χ,hχ⟩ := classify h hd
    obtain ⟨i⟩ := exists_padic_complex_equiv p
    obtain ⟨t⟩ := (inferInstance : Nonempty (F →+* QpBar p))
    let w := χ.label t + χ.label (embConj F i.toRingHom t)
    have hw : X.arithWeight = w := by simpa [w] using hχ.arithWeight i.toRingHom t
    refine ⟨w, fun ι τ υ e => ?_,hw⟩
    have : υ = embConj F ι τ := by ext x; apply ι.injective; simp [e]
    simp only [this,hχ.ht,Multiset.sum_singleton]
    exact_mod_cast (hχ.arithWeight ι τ).symm.trans hw

  algebraic h hd v g := by
    obtain ⟨χ,hχ⟩ := classify h hd
    rw [hχ.wd]
    exact algebraic ..
  pure h hd := by
    obtain ⟨χ,hχ⟩ := classify h hd
    exact hχ.pure
  slope := by
    intro F _ _ p _ X h hd ℓ _ ι v hv g
    obtain ⟨χ,hχ⟩ := classify h hd
    rw [hχ.wd,slope χ ι v hv]
    simp only [hχ.ht,Multiset.sum_singleton]

end OAI.ArithmeticGeometry.Langlands.Avatar
