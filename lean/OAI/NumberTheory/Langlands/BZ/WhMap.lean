module

public import OAI.NumberTheory.Langlands.ProductMap
public import OAI.NumberTheory.Langlands.BZ.WhInduction
public import OAI.NumberTheory.Langlands.BZ.WhittakerBasic

/-!
# Naturality of induced Whittaker forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open _root_.MeasureTheory
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b n : ℕ}
variable {π π' : SmRep (MGL a K)} {τ τ' : SmRep (MGL b K)}
variable {ψ : AddCharacter K}

lemma OnOpen.lowerProdMap {h : a + b = n} {v : lowerProdAt h π τ}
    (hv : OnOpen h v) (f : π.Hom π') (k : τ.Hom τ') :
    OnOpen h (lowerProdMap h f k v) := by
  intro g hg
  rw [lowerEval_lowerProdMap] at hg
  exact hv g (fun he => hg (by rw [he, map_zero]))

section Scaled

variable (f : π.Hom π') (k : τ.Hom τ')
variable {L : wh ψ π} {M : wh ψ τ} {L' : wh ψ π'} {M' : wh ψ τ'}
variable {c d : ℂ}
variable (hf : ∀ x, L'.val (f x) = c * L.val x) (hk : ∀ y, M'.val (k y) = d * M.val y)
include hf hk

lemma inducedWhIntegrand_lowerProdMap_scaled (h : a + b = n) (v : lowerProdAt h π τ) (X) :
    inducedWhIntegrand h L' M' (lowerProdMap h f k v) X =
      c * d * inducedWhIntegrand h L M v X := by
  have e (w : π.V ⊗[ℂ] τ.V) :
      tensorEval L'.val M'.val (TensorProduct.map f.toLinearMap k.toLinearMap w) =
        c * d * tensorEval L.val M.val w := by
    induction w using TensorProduct.inductionOn with
    | tmul x y =>
      rw [TensorProduct.map_tmul, tensorEval_tmul, tensorEval_tmul,
        SmRep.Hom.coe_toLinearMap, SmRep.Hom.coe_toLinearMap, hf, hk]
      exact mul_mul_mul_comm ..
    | add _ _ ih ih' => simp [ih, ih', mul_add]
  rw [inducedWhIntegrand, inducedWhIntegrand, lowerEval_lowerProdMap, e]
  exact mul_left_comm ..

end Scaled

variable [WhInduction K] [MeasurableSpace K] [BorelSpace K]

lemma inducedWh_lowerProdMap_scaled (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (f : π.Hom π') (k : τ.Hom τ')
    (L : wh ψ π) (M : wh ψ τ) (L' : wh ψ π') (M' : wh ψ τ') (c d : ℂ)
    (hf : ∀ x, L'.val (f x) = c * L.val x) (hk : ∀ y, M'.val (k y) = d * M.val y)
    (v : lowerProdAt h π τ) :
    (inducedWh μ h L' M').val (lowerProdMap h f k v) =
      c * d * (inducedWh μ h L M).val v := by
  suffices he : whPull ψ (lowerProdMap h f k) (inducedWh μ h L' M') =
      (c * d) • inducedWh μ h L M from
    congrArg (fun W => W.val v) he
  apply wh_ext_onOpen hψ
  intro w hw
  rw [whPull_apply]
  change _ = c * d * (inducedWh μ h L M).val w
  rw [inducedWh_onOpen hψ μ h L' M' (hw.lowerProdMap f k), inducedWh_onOpen hψ μ h L M hw,
    ← integral_const_mul]
  simp only [inducedWhIntegrand_lowerProdMap_scaled f k hf hk]

lemma inducedWh_lowerProdMap (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (f : π.Hom π') (k : τ.Hom τ') (L' : wh ψ π') (M' : wh ψ τ')
    (v : lowerProdAt h π τ) :
    (inducedWh μ h L' M').val (lowerProdMap h f k v) =
      (inducedWh μ h (whPull ψ f L') (whPull ψ k M')).val v := by
  simpa only [one_mul] using inducedWh_lowerProdMap_scaled hψ μ h f k
    (whPull ψ f L') (whPull ψ k M') L' M' 1 1
    (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm) v

lemma whPull_inducedWh (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (f : π.Hom π') (k : τ.Hom τ') (L' : wh ψ π') (M' : wh ψ τ') :
    whPull ψ (lowerProdMap h f k) (inducedWh μ h L' M') =
      inducedWh μ h (whPull ψ f L') (whPull ψ k M') := by
  ext v
  exact inducedWh_lowerProdMap hψ μ h f k L' M' v

lemma inducedWh_smul_smul (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (c d : ℂ) (L : wh ψ π) (M : wh ψ τ) :
    inducedWh μ h (c • L) (d • M) = (c * d) • inducedWh μ h L M := by
  ext v
  have e := inducedWh_lowerProdMap_scaled hψ μ h (.id π) (.id τ)
    L M (c • L) (d • M) c d (fun _ => rfl) (fun _ => rfl) v
  rw [lowerProdMap_id] at e
  exact e

lemma inducedWh_smul_left (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (c : ℂ) (L : wh ψ π) (M : wh ψ τ) :
    inducedWh μ h (c • L) M = c • inducedWh μ h L M := by
  simpa only [one_smul, mul_one] using inducedWh_smul_smul hψ μ h c 1 L M

lemma inducedWh_smul_right (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (d : ℂ) (L : wh ψ π) (M : wh ψ τ) :
    inducedWh μ h L (d • M) = d • inducedWh μ h L M := by
  simpa only [one_smul, one_mul] using inducedWh_smul_smul hψ μ h 1 d L M

end OAI.NumberTheory.Langlands.BZ
