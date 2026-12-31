module

public import OAI.NumberTheory.Langlands.Arch.Rect.RectFormula
public import OAI.NumberTheory.Langlands.Arch.TestAPI
import OAI.NumberTheory.Langlands.Arch.Rect.Kernel
import OAI.NumberTheory.Langlands.Arch.Rect.RectBasic
import OAI.NumberTheory.Langlands.AddCharacter.MatFTAction
import OAI.NumberTheory.Langlands.TildeMeasure
import OAI.NumberTheory.Langlands.MGL.Swap
import OAI.NumberTheory.Langlands.HaarBasic
import OAI.Topology.Langlands.SubgroupSecondCountable
import OAI.NumberTheory.Langlands.MGL.Frame
import OAI.NumberTheory.Langlands.LocalScale
import OAI.NumberTheory.Langlands.MGL.BinaryLemmas

/-!
# Rectangular kernel formulas
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] {m n : ℕ}

section Tilde

def turn (g : MGL n K) : MGL n K := long n K * contragredient g

lemma detNorm_turn (g : MGL n K) : detNorm (turn g) = (detNorm g)⁻¹ := by
  have : detNorm (long n K) = 1 := by
    have hp := detNorm_pos (long n K)
    have he : detNorm (long n K) * _ = 1 :=
      (map_mul detNorm _ _).symm.trans (by rw [long_mul_long, map_one])
    nlinarith
  rw [turn, map_mul, this, one_mul]
  change uvol (det (contragredient g)) = _
  rw [det_contragredient, map_inv]
  rfl

lemma twist_turn (χ : LocalChar K) (s t : ℂ) (ht : t = s+s) (g : MGL n K) :
    twist χ s (turn g) * nu t g = χ (det (long n K)) * twist χ⁻¹ s g := by
  have he : nu s (turn g) = (nu s g)⁻¹ := by
    rw [← map_inv, nu_apply, nu_apply, detNorm_turn, map_inv]
  rw [twist_apply, twist_apply, he, ht, nu_add, turn, map_mul det, map_mul, det_contragredient,
    map_inv, Units.val_mul, mul_assoc, ← mul_assoc ((nu s g)⁻¹),
    inv_mul_cancel₀ (nu_ne_zero _ _), one_mul, mul_assoc]
  rfl

omit [LocalFld K] in
lemma sign (χ : LocalChar K) :
    (χ (det (long (m+1) K)) : ℂ) * χ⁻¹ (det (long m K)) = (χ (-1) : ℂ)^m := by
  have : (m+1).choose 2 = m + m.choose 2 := by rw [Nat.choose, Nat.choose_one_right]
  change _ * (((χ (det (long m K)))⁻¹ : ℂˣ) : ℂ) = _
  rw [det_long, det_long, this, pow_add, map_mul, ← Units.val_mul,
    mul_inv_cancel_right, map_pow, Units.val_pow_eq_pow_val]

variable [IsArch K] [MeasurableSpace K] [BorelSpace K] [VecFourier]
  {ψ : AddCharacter K}

lemma matFT_turn (hψ : ψ ≠ 1) (Φ : Test m K) (h : MGL m K) (g : MGL (m+1) K) (X) :
    matFT ψ (pull (turn h) (turn g) Φ) X =
      (nu (-((m+1 : ℕ) : ℂ)) h * nu m g) *
        pull h g (matFT ψ Φ) ((long m K).val * X * (long (m+1) K).val) := by
  rw [coe_matFT hψ, pull_apply, coe_matFT hψ]
  rw [show ⇑(pull (turn h) (turn g) Φ) =
        (fun Y => Φ (((turn h)⁻¹).val * Y * (turn g).val)) from rfl]
  rw [ψ.fourierMat_mul_left (fun Y => Φ (Y * (turn g).val)), ψ.fourierMat_mul_right,
    Fintype.card_fin, Fintype.card_fin, map_inv detNorm, detNorm_turn, detNorm_turn, inv_inv,
    Complex.ofReal_inv, inv_inv,
    nu_neg, nu_apply, nu_apply, Complex.cpow_natCast, Complex.cpow_natCast, inv_pow,
    map_inv contragredient, ← mul_assoc]
  simp only [turn, map_mul, contragredient_long, contragredient_contragredient,
    mul_inv_rev, inv_long, Units.val_mul, Matrix.mul_assoc]

lemma A_turn (hψ : ψ ≠ 1) (Φ : Test m K) (h : MGL m K) (g : MGL (m+1) K) :
    A ψ Φ (turn h) (turn g) =
      (nu (-((m+1 : ℕ) : ℂ)) h * nu m g) * A ψ⁻¹ (matFT ψ⁻¹ Φ) h g := by
  have hi := inv_ne_one.mpr hψ
  rw [A_eq hψ, halfFT_dual hi (matFT_turn hi Φ h g), A_eq hi, ratio_inv hψ, mul_left_comm]

lemma dFn_turn (hψ : ψ ≠ 1) (Φ : Test m K) (W χ g h) :
    dFn ψ Φ W χ (turn g) (turn h) =
      (χ (-1) : ℂ)^m * dFn ψ⁻¹ (matFT ψ⁻¹ Φ) (RS.tilde W) χ⁻¹ g h := by
  rw [dFn_eq, dFn_eq, A_turn hψ, ← sign]
  calc
    _ = (zeta m χ (turn g) * nu m g) *
        (W (turn h) * (cost m χ (turn h) * nu (-((m+1 : ℕ) : ℂ)) h) *
         A ψ⁻¹ (matFT ψ⁻¹ Φ) h g) := by ring
    _ = _ := by
      rw [show RS.tilde W h = W (turn h) from rfl]
      unfold zeta cost
      rw [twist_turn χ _ _ _ g, twist_turn χ⁻¹ _ _ _ h]
      · ring
      · push_cast; ring
      · ring

omit [IsArch K] [VecFourier] in
lemma turn_integral {F F' : MGL (m+1) K → MGL m K → ℂ} {c : ℂ}
    (hm : Measurable (Function.uncurry F))
    (he : ∀ g (u : unip m K) h, F g (u.val * h) = F g h)
    (h : ∀ g x, F (turn g) (turn x) = c * F' g x) :
    RS.tilde (fun g => ∫ x, F g x ∂(unipLocalQ m K)) =
      c • (fun g => ∫ x, F' g x ∂(unipLocalQ m K)) := by
  funext g
  have hm : Measurable (F (turn g)) := hm.comp (measurable_const.prodMk measurable_id)
  have he : QEquivariant (unip m K).subtype (F (turn g)) := qEquivariant_iff.mpr (he _)
  rw [RS.tilde, ← turn, Pi.smul_apply, smul_eq_mul,
    ← (unipLocalQ_tilde hm.stronglyMeasurable he).integral_eq, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (h g))

lemma tilde_D (hψ : ψ ≠ 1) {b : ℝ} {W} (hW : Input m ψ b W) (Φ) (χ) :
    RS.tilde (D ψ Φ W χ) =
      (χ (-1) : ℂ) ^ m • D ψ⁻¹ (matFT ψ⁻¹ Φ) (RS.tilde W) χ⁻¹ :=
  turn_integral (measurable_dFn ψ Φ χ hW.continuous.measurable)
    (dFn_unip ψ Φ W χ hW.whit) (dFn_turn hψ Φ W χ)

end Tilde

section Square

lemma integrable_affine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : 𝓢(F, ℂ)) (μ : Measure E)
    [μ.IsAddHaarMeasure] (f : E → F) (hf : Function.Injective f)
    (L : E →ₗ[ℝ] F) (h : ∀ x, L x = f x - f 0) :
    Integrable (fun x => P (f x)) μ := by
  obtain ⟨K,-,hK⟩ := L.injective_iff_antilipschitz.mp (fun x y e => by
    rw [h,h, sub_left_inj] at e
    exact hf e)
  let Q := SchwartzMap.compCLMOfAntilipschitz ℝ
    L.toContinuousLinearMap.hasTemperateGrowth hK (P.compSubConstCLM ℝ (-f 0))
  apply Q.integrable.congr
  exact .of_forall fun x => by
    change P (L x - -f 0) = P (f x)
    rw [h, sub_neg_eq_add, sub_add_cancel]

variable [IsArch K]

abbrev U (m : ℕ) (K : Type) := (Blocks.ones m).Upper → K
abbrev Sq (m : ℕ) (K : Type) := Matrix (Fin m) (Fin m) K

def slot : U m K →ₗ[ℝ] Sq m K where
  toFun x := (Blocks.ones m).unipotentMatrix x - (Blocks.ones m).unipotentMatrix 0
  map_add' x y := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Blocks.unipotentMatrix_apply]
    split <;> simp
  map_smul' c x := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Blocks.unipotentMatrix_apply]
    split <;> simp

def both (h g : MGL m K) : Sq m K →ₗ[ℝ] Sq m K where
  toFun X := (h⁻¹).val * X * g.val
  map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

lemma inj_both (h g : MGL m K) : Function.Injective (both h g) :=
  Function.LeftInverse.injective (g := both h⁻¹ g⁻¹) (fun X => by
    change (h⁻¹⁻¹).val * (_ * X * _) * _ = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inv_inv, Units.mul_inv, Matrix.one_mul,
      Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one])

variable [MeasurableSpace K] [BorelSpace K]

lemma integrable_square (ψ : AddCharacter K) (P : 𝓢(Sq m K, ℂ)) (h g : MGL m K) :
    Integrable (fun u : unip m K => P ((h⁻¹).val * u.1.val * g.val) * ψ⁻¹.whit u) (du _) := by
  let F (u : unip m K) := P ((h⁻¹).val * u.1.val * g.val)
  suffices hi : Integrable F (du _) by
    refine hi.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact .of_forall fun u => by simp [F]
  let μ := (stdCharacter K).haar
  let s := Blocks.ones m
  apply ((s.measurePreserving_unipotentEquiv_symm μ).integrable_comp_emb
    s.unipotentHomeomorph.symm.toMeasurableEquiv.measurableEmbedding).mp
  apply integrable_affine P _
    (fun x : U m K => both h g (s.unipotentMatrix x))
    _ ((both h g).comp slot)
  · exact fun _ => map_sub (both h g) _ _
  · exact fun _ _ e => s.unipotentEquiv.symm.injective (Subtype.ext
      (Units.ext (inj_both h g e)))

end Square

section Column

open scoped Matrix

section

omit [LocalFld K]

abbrev emb : MGL m K →* MGL (m+1) K := embedUL (Nat.le_succ m)

lemma frame_uframe (h g : MGL m K) (v : unip m K) (x : Fin m → K) :
    (h⁻¹).val * frame m K * (uframe v x).val.val * (emb g).val =
      frame m K *
        (column ((h⁻¹).val *ᵥ x) * emb (h⁻¹ * v.val * g)).val := by
  rw [← frame_embed, Matrix.mul_assoc (frame m K), ← Units.val_mul,
    Matrix.mul_assoc, ← Units.val_mul]
  simp only [uframe, MGL.frame, emb]
  rw [← mul_assoc (embedUL _ h⁻¹), embedUL_mul_column, map_mul, map_mul]
  simp only [mul_assoc]

lemma simple_uframe (v : unip m K) (x : Fin m → K) :
    simpleSum (uframe v x).val = eLast m K ⬝ᵥ x + simpleSum v.val := by
  simp only [uframe, MGL.frame]
  rw [simpleSum_mul (column_mem_unip x) ((embedUL_mem_unip ..).mpr v.2),
    simpleSum_column, simpleSum_embedUL]

lemma last_dot (h : MGL m K) (x : Fin m → K) :
    ((h⁻¹).val *ᵥ x) ⬝ᵥ lastRow h = eLast m K ⬝ᵥ x := by
  rw [dotProduct_comm, lastRow, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Units.mul_inv, Matrix.one_mulVec]

end

variable [IsArch K]

lemma aFn_split (ψ : AddCharacter K) (Φ : Test m K)
    (P : 𝓢(Sq m K, ℂ)) (f : 𝓢(Fin m → K, ℂ))
    (hΦ : ∀ X, Φ X = P (X.submatrix id Fin.castSucc) * f (X.col (Fin.last m)))
    (h g : MGL m K) (v : unip m K) (x : Fin m → K) :
    aFn ψ Φ h (emb g) (uframe v x) =
      (P ((h⁻¹).val * v.val.val * g.val) * ψ⁻¹.whit v) *
      ((ψ⁻¹ (((h⁻¹).val *ᵥ x) ⬝ᵥ lastRow h) : ℂ) * f ((h⁻¹).val *ᵥ x)) := by
  have ht (t : MGL m K) (z : Fin m → K) :
      Φ (frame m K * (column z * emb t).val) = P t.val * f z := by
    rw [frame_mul, hΦ]
    congr 2
    · exact Matrix.ext fun _ _ => MGL.frame_apply ..
    · change lastCol (column z * emb t) = _
      rw [emb, lastCol_mul_embedUL, lastCol_column]
  rw [aFn, frame_uframe, ht, ψ⁻¹.whit_apply, ψ⁻¹.whit_apply, simple_uframe, last_dot,
    AddCharacter.map_add, Circle.coe_mul, Units.val_mul, Units.val_mul]
  ring

variable [MeasurableSpace K] [BorelSpace K]

abbrev dv (m : ℕ) (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [MeasurableSpace K] [BorelSpace K] : Measure (Fin m → K) :=
  Measure.pi (fun _ => (stdCharacter K).haar)

omit [IsArch K] in
lemma uframe_measure :
    MeasurePreserving (Function.uncurry uframe) ((du m).prod (dv m K)) (du (m+1)) := by
  exact measurePreserving_uframe (stdCharacter K).haar

omit [IsArch K] in
lemma column_scale (h : MGL m K) (F : (Fin m → K) → ℂ) :
    ∫ x, F ((h⁻¹).val *ᵥ x) ∂(dv m K) =
      detNorm h * ∫ x, F x ∂(dv m K) := by
  rw [(jacobian_mulVec (dv m K) h⁻¹).integral, map_inv, inv_inv, Complex.real_smul]

lemma A_embed [VecFourier] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (hstd : ψ = stdCharacter K ∨ ψ = (stdCharacter K)⁻¹)
    (Φ : Test m K) (P : 𝓢(Sq m K, ℂ)) (f : 𝓢(Fin m → K, ℂ))
    (hΦ : ∀ X, Φ X = P (X.submatrix id Fin.castSucc) * f (X.col (Fin.last m)))
    (h g : MGL m K) :
    A ψ Φ h (emb g) =
      detNorm h * vecFT ψ⁻¹ f (lastRow h) *
        ∫ u : unip m K, P ((h⁻¹).val * u.1.val * g.val) * ψ⁻¹.whit u ∂(du _) := by
  let F (x) := (ψ⁻¹ (x ⬝ᵥ lastRow h) : ℂ) * f x
  have he : ψ⁻¹.haar = (stdCharacter K).haar := by
    rcases hstd with rfl|rfl
    · exact VecFourier.haar_inv hψ
    · rw [inv_inv]
  have hf : vecFT ψ⁻¹ f (lastRow h) = ∫ x, F x ∂(dv m K) := by
    rw [coe_vecFT (inv_ne_one.mpr hψ), AddCharacter.fourierVec, he]
    rfl
  have hc : Continuous (aFn ψ Φ h (emb g)) :=
    by unfold aFn; fun_prop
  rw [hf, ← column_scale, mul_comm, ← integral_prod_mul,
    A, ← uframe_measure.map_eq, integral_map
    uframe_measure.measurable.aemeasurable hc.aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun p => aFn_split ψ Φ P f hΦ h g p.1 p.2)

end Column

public theorem formulas_proof [VecFourier] : HasFormulas where
  formulas := by
    intro K _ _ _ _ _ m ψ hψ
    exact {
      tilde_D := tilde_D hψ
      integrable_square := integrable_square _
      A_embed := A_embed hψ }

end OAI.NumberTheory.Langlands.Arch.Rect
