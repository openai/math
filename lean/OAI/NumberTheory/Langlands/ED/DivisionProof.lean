module

public import OAI.NumberTheory.Langlands.ED.Realize
public import OAI.NumberTheory.Langlands.ED.Shift
public import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Coherence and Künneth for division arrows

The torsion-evaluation calculus implies all symbol identities. To prove
the Künneth formula we use this calculus again to reduce to arrows out of
width zero, then apply H⁰ Künneth.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.DivisionProof

open Division _root_.OAI.NumberTheory.Langlands.ED.Torsion
open CategoryTheory AG LineData
open scoped TensorProduct

def homEquiv {X : Space K0} {M N M' N' : QC X}
    (i : M ≅ M') (j : N ≅ N') : (M ⟶ N) ≃ₗ[K0] (M' ⟶ N') where
  __ := i.homCongr j
  map_add' := by simp
  map_smul' := by simp

lemma pull_injective {X Y : Space K0} (f : Y ⟶ X) [IsIso f] (M : QC X) :
    Function.Injective (QC.Sec.pullL f M) := by
  intro s t h
  suffices QC.Sec.pullL (𝟙 X) M s = QC.Sec.pullL (𝟙 X) M t from this
  rw [← IsIso.inv_hom_id f]
  exact congrArg (QC.Sec.pullL (inv f) _) h

lemma pull_bijective {X Y : Space K0} (f : Y ⟶ X) [IsIso f] (M : QC X) :
    Function.Bijective (QC.Sec.pullL f M) := by
  refine ⟨pull_injective f M, ?_⟩
  have h : Function.Surjective (QC.Sec.pullL (inv f ≫ f) M) := by
    rw [IsIso.inv_hom_id]
    exact fun t => ⟨t, rfl⟩
  intro t
  obtain ⟨s, hs⟩ := h (QC.Sec.pullL (inv f) _ t)
  exact ⟨s, pull_injective (inv f) _ hs⟩

open Division (Arrow)
variable [Division] {d e : Type} [Fintype d] [Fintype e]

def Kun (W V : Width d) (U X : Width e) : Prop :=
  ∃ f : (Arrow W V ⊗[K0] Arrow U X) ≃ₗ[K0] Arrow (W.sum U) (V.sum X),
    ∀ g h, f (g ⊗ₜ[K0] h) = box g h

section

variable [Curve] [OriginData] [LineData] [Realize]

def single (W : Width d) : Arrow 0 W ≃ₗ[K0] (L W).sheaf.Sec :=
  realize ≪≫ₗ homEquiv (unitIso d).symm (Iso.refl _) ≪≫ₗ QC.Sec.ofHomEquiv _

def pairUnit (d e : Type) [Fintype d] [Fintype e] :
    QC.unit (TE (d ⊕ e)) ≅ (L ((0 : Width d).sum (0 : Width e))).sheaf :=
  (QC.tensorLid _).symm ≪≫ QC.tensorIso
    ((QC.pull _).mapIso (unitIso d)) ((QC.pull _).mapIso (unitIso e)) ≪≫ boxIso _ _

lemma kun_zero (h : H0Kun (TE d) (TE e)) (V : Width d) (X : Width e) : Kun 0 V 0 X := by
  let F := TensorProduct.congr (single V) (single X) ≪≫ₗ
    LinearEquiv.ofBijective _ (h _ _) ≪≫ₗ
    LinearEquiv.ofBijective _ (pull_bijective (TE.sumIso d e).hom _)
  let G := realize ≪≫ₗ homEquiv (pairUnit d e).symm (boxIso V X).symm ≪≫ₗ QC.Sec.ofHomEquiv _
  refine ⟨F ≪≫ₗ G.symm, fun a b => ?_⟩
  refine G.symm_apply_eq.mpr ?_
  symm
  change QC.Sec.ofHom ((pairUnit d e).hom ≫ realize (box a b) ≫ (boxIso V X).inv) = _
  rw [realize_box, pairUnit]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id, Iso.hom_inv_id_assoc]
  refine QC.Sec.ext fun A x => ?_
  rfl

end

variable [TorsionData] [TorsionLaws]
open TorsionLaws

lemma shift {W V W' V' : Width d} (hw : V - W = V' - W') :
    ∃ e : Arrow W V ≃ₗ[K0] Arrow W' V', ∀ a, arEval (e a) = arEval a := by
  let i (W V : Width d) := LinearEquiv.ofInjective _ (TorsionLaws.injective W V)
  refine ⟨i W V ≪≫ₗ LinearEquiv.ofEq _ _ ?_ ≪≫ₗ (i W' V').symm, ?_⟩
  · rw [← gamma_eq_range, ← gamma_eq_range, hw]
  · intro a
    change (i W' V' _).val = _
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl

lemma kun (W V : Width d) (U X : Width e) (h : Kun 0 (V - W) 0 (X - U)) : Kun W V U X := by
  obtain ⟨i, hi⟩ := shift (sub_zero (V - W)).symm
  obtain ⟨j, hj⟩ := shift (sub_zero (X - U)).symm
  obtain ⟨k, hk⟩ := shift (show V.sum X - W.sum U =
    (V - W).sum (X - U) - (0 : Width d).sum (0 : Width e) by simp [Width.sum_sub])
  obtain ⟨f, hf⟩ := h
  refine ⟨TensorProduct.congr i j ≪≫ₗ f ≪≫ₗ k.symm, fun a b => ?_⟩
  refine k.symm_apply_eq.mpr (TorsionLaws.injective _ _ ?_)
  rw [hk]
  change arEval (f (i a ⊗ₜ j b)) = _
  funext x
  rw [hf, eval_box, eval_box, hi, hj]

lemma scalar [Curve] [OriginData] [LineData] [Realize] (h : Constants (TE d)) (W : Width d) :
    Function.Bijective (fun a : K0 => a • Division.id W) := by
  constructor
  · intro a b he
    simpa [eval_id] using congrFun (congrArg arEval he) 0
  · intro z
    obtain ⟨a, ha⟩ := h.smul_id _ (realize z)
    exact ⟨a, realize.injective (by simp [realize_id, ha])⟩

section
omit [TorsionLaws] [TorsionData]

lemma w_one : (1 : Sec d).width = 0 := rfl

lemma w_mul (x y : Sec d) : (x * y).width = x.width + y.width := rfl

lemma w_symbol {W V : Width d} (a : Arrow W V) :
    (symbol a).width = V - W := by rw [sub_eq_add_neg]; rfl

lemma w_change (x : Sec d) (T : Matrix d e P) :
    (changeVars T x).width = x.width.pull T := by simp [changeVars, w_symbol]

omit [Division] [Fintype d] in
lemma pull_axis [DecidableEq d] (i : d) :
    (axis ()).pull (Matrix.of fun _ => Pi.single i 1) = axis i := by
  unfold axis
  rw [Width.smul_pull, Width.sq_pull]
  congr 2
  funext j
  simp [Matrix.vecMul, dotProduct, Pi.single_apply]

end

attribute [local simp] w_one w_mul w_symbol w_change

public lemma laws [Curve] [OriginData] [LineData] [Realize]
    (hc : ∀ d : Type, [Fintype d] → Constants (TE d))
    (hk : ∀ d e : Type, [Fintype d] → [Fintype e] → H0Kun (TE d) (TE e)) : Laws where
  symbol_injective he := TorsionLaws.injective _ _ (by simpa using congrArg secEval he)
  sec_one_mul x := sec_ext (by simp) (by simp)
  sec_comm x y := sec_ext (by simp [add_comm]) (by simp [mul_comm])
  sec_assoc x y z := sec_ext (by simp [add_assoc]) (by simp [mul_assoc])
  symbol_id W := sec_ext (by simp) (by simp [eval_id])
  symbol_comp a b := sec_ext (by rw [w_mul, w_symbol, w_symbol, w_symbol]; abel)
    (by simp [eval_comp])
  symbol_tensor a b := sec_ext (by rw [w_mul, w_symbol, w_symbol, w_symbol]; abel)
    (by simp [eval_tensor])
  symbol_pull T _ _ a := sec_ext
    (by rw [w_symbol, w_change, w_symbol]; exact (map_sub (Width.pullLinear ℚ T) ..).symm)
    (by funext x; simp [secEval_changeVars, eval_pull])
  symbol_box a b := sec_ext
    (by simp only [w_symbol, w_mul, w_change, Width.pull_fst, Width.pull_snd,
      ← Width.sum_sub]; exact Width.sum_eq_add ..)
    (by funext x; simp [secEval_changeVars, eval_box, Matrix.fromCols_mulVec])
  symbol_s W i := sec_ext (by simp [pull_axis])
    (by funext x; simp [secEval_changeVars, eval_s, Matrix.mulVec])
  symbol_t W i := sec_ext (by simp [pull_axis])
    (by funext x; simp [secEval_changeVars, eval_t, Matrix.mulVec])
  changeVars_one T := sec_ext (by simp) (by funext x; simp [secEval_changeVars])
  changeVars_mul T a b := sec_ext (by simp) (by funext x; simp [secEval_changeVars])
  changeVars_id a := sec_ext (by simp) (by funext x; simp [secEval_changeVars])
  changeVars_changeVars T U a := sec_ext (by simp [Width.pull_mul])
    (by funext x; simp [secEval_changeVars, Matrix.mulVec_mulVec])
  add_comp a b c := TorsionLaws.injective _ _ (by simp [eval_comp, add_mul])
  comp_add a b c := TorsionLaws.injective _ _ (by simp [eval_comp, mul_add])
  smul_comp a b c := TorsionLaws.injective _ _ (by simp [eval_comp])
  comp_smul a b c := TorsionLaws.injective _ _ (by simp [eval_comp])
  pull_add T _ _ a b := TorsionLaws.injective _ _ (by funext x; simp [eval_pull])
  pull_smul T _ _ a b := TorsionLaws.injective _ _ (by funext x; simp [eval_pull])
  scalar_bijective W := scalar (hc _) W
  kunneth W V U X := kun W V U X (kun_zero (hk _ _) ..)

end OAI.NumberTheory.Langlands.ED.DivisionProof
