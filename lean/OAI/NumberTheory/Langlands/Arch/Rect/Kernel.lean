module

public import OAI.NumberTheory.Langlands.Arch.Rect.Quant
public import OAI.NumberTheory.Langlands.Arch.Rect.RectCovariant
public import OAI.NumberTheory.Langlands.Arch.TestAPI
import OAI.Analysis.Langlands.SchwartzSliceOp

/-!
# Rectangular kernel and Fourier transform
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch.Rect

open Analysis.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory MGL
open scoped SchwartzMap Matrix.Norms.Elementwise

attribute [local instance low] archAlgebra LocalFld.finiteDimensional

section

/-!
## The two halves of a rectangular matrix

The strictly upper entries are exchanged with the remaining entries by long reversal.
In particular, both halves have dimension m(m+1)/2. Here we set up coordinates for
the rectangular kernel and its Fourier transform.
-/

variable {m : ℕ}

/-- Positions of the upper unipotent group. -/
abbrev Pos (m : ℕ) := (Blocks.ones (m+1)).Upper

namespace Pos

def j (p : Pos m) := p.1.2

def i (p : Pos m) : Fin m :=
  ⟨p.1.1.val, by have := (Blocks.ones (m+1)).upper_lt p; omega⟩

lemma lt (p : Pos m) : p.i.castSucc < p.j :=
  (Blocks.ones (m+1)).upper_lt p

lemma rev_le (p : Pos m) : p.j.rev ≤ p.i.rev.castSucc := by
  simp [Fin.le_def]
  have : p.i.val < p.j.val := p.lt
  omega

lemma ext {p q : Pos m} (hi : p.i = q.i) (hj : p.j = q.j) : p = q :=
  Subtype.ext (Prod.ext (congrArg Fin.castSucc hi) hj)

def mk (a : Fin m) (b : Fin (m+1)) (h : a.castSucc < b) : Pos m :=
  ⟨(a.castSucc,b), by simpa⟩

/-- A simple root. -/
def step (a : Fin m) : Pos m := mk a a.succ (by simp [Fin.lt_def])

lemma step_i (a : Fin m) : (step a).i = a := rfl

lemma step_j (a : Fin m) : (step a).j = a.succ := rfl

def index : Pos m ⊕ Pos m ≃ Fin m × Fin (m+1) :=
  Equiv.ofBijective (Sum.elim (fun p => (p.i.rev, p.j.rev)) (fun p => (p.i,p.j))) <| by
    have h (p q : Pos m) : (p.i.rev,p.j.rev) ≠ (q.i,q.j) := by
      intro e
      have := p.rev_le
      rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2] at this
      exact q.lt.not_ge this
    constructor
    · rintro (p|p) (q|q) e
      · simp at e
        exact congrArg _ (ext e.1 e.2)
      · exact (h p q e).elim
      · exact (h q p e.symm).elim
      · simp at e
        exact congrArg _ (ext e.1 e.2)
    · rintro ⟨a,b⟩
      rcases lt_or_ge a.castSucc b with hl|hl
      · exact ⟨Sum.inr (mk a b hl), rfl⟩
      have : a.rev.castSucc < b.rev := by
        simp [Fin.lt_def]
        have : b.val ≤ a.val := hl
        omega
      exact ⟨Sum.inl (mk a.rev b.rev this), Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)⟩

end Pos

/-- Either half of the rectangular coordinates. -/
abbrev Half (m : ℕ) (K : Type) := Pos m → K

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Lower and upper coordinates. -/
def halves : Mat m K ≃L[ℝ] Half m K × Half m K :=
  LinearEquiv.toContinuousLinearEquiv {
    toEquiv := (Equiv.curry _ _ _).symm.trans
      ((Pos.index.symm.arrowCongr (Equiv.refl K)).trans (Equiv.sumPiEquivProdPi _))
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma halves_fst (X : Mat m K) (p) :
    (halves X).1 p = X p.i.rev p.j.rev := rfl

lemma halves_snd (X : Mat m K) (p) :
    (halves X).2 p = X p.i p.j := rfl

lemma halves_sum (X Y : Mat m K) :
    ∑ i, (X i ⬝ᵥ Y i) =
      (halves X).1 ⬝ᵥ (halves Y).1 + (halves X).2 ⬝ᵥ (halves Y).2 := by
  have h := Pos.index.sum_comp (fun ij => X ij.1 ij.2 * Y ij.1 ij.2)
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
  exact h.symm

lemma halves_rev (X : Mat m K) :
    halves ((long m K).val * X * (long (m+1) K).val) = (halves X).swap := by
  have h (i j) : ((long m K).val * X * (long (m+1) K).val) i j = X i.rev j.rev := by
    have he (k) : i = k.rev ↔ i.rev = k := by rw [← Fin.rev_inj, Fin.rev_rev]
    simp [Matrix.mul_apply, long_apply, he]
  ext <;> simp [halves_fst, halves_snd, h]

lemma measurePreserving_halves [MeasurableSpace K] (μ : Measure K) [SigmaFinite μ] :
    MeasurePreserving (halves (m := m)) (matMeasure _ _ μ)
      ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) :=
  (measurePreserving_sumPiEquivProdPi (fun _ => μ)).comp
    ((measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) Pos.index.symm
      (MeasurableEquiv.refl _) (fun _ => MeasurePreserving.id _)).comp
      (measurePreserving_matUncurry ..))

abbrev coords : (unip (m+1) K) ≃ Half m K :=
  (Blocks.ones (m+1)).unipotentEquiv

/-- The frame's lower coordinates. -/
def tip : Half m K :=
  fun p => if p.i.succ = p.j then 1 else 0

omit [LocalFld K] [IsArch K] in
lemma tip_step (a : Fin m) : tip (K := K) (Pos.step a) = 1 :=
  ite_eq_left rfl

lemma halves_frame (u : unip (m+1) K) :
    halves (frame m K * u.1.val) = (tip, coords u) := by
  rw [frame_mul]
  refine Prod.ext (funext fun p => ?_) rfl
  change u.1.val p.i.rev.castSucc p.j.rev = tip p
  rcases p.rev_le.eq_or_lt with h|h
  · rw [h, diag_of_mem_unip u.2]
    exact (ite_eq_left (by rwa [← Fin.rev_inj, Fin.rev_succ, eq_comm])).symm
  · rw [mem_borel.mp (unip_le_borel u.2) h]
    exact (ite_eq_right (by rw [← Fin.rev_inj, Fin.rev_succ]; exact h.ne')).symm

omit [LocalFld K] [IsArch K] in
lemma simpleSum_tip (u : unip (m+1) K) :
    simpleSum u.1 = coords u ⬝ᵥ tip := by
  rw [simpleSum_succ, dotProduct]
  refine Fintype.sum_of_injective Pos.step (fun _ _ h => congrArg Pos.i h) _ _ ?_ ?_
  · intro p hp
    have ht : tip (K := K) p = 0 :=
      ite_eq_right (fun h => hp ⟨p.i, Pos.ext rfl h⟩)
    rw [ht,mul_zero]
  · intro i
    rw [tip_step,mul_one]
    rfl

end

section

/-!
## Half Fourier transform

Transform in the strictly upper entries only.
-/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}

abbrev HalfProd (m : ℕ) (K : Type) := Half m K × Half m K

/-- Tests in lower and upper coordinates. -/
def halvesTest : 𝓢(Mat m K, ℂ) →L[ℂ] 𝓢(HalfProd m K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ halves.symm

variable [MeasurableSpace K] [BorelSpace K]

/-- Product Haar for half the coordinates. -/
abbrev halfMeasure (m : ℕ) (ψ : AddCharacter K) : Measure (Half m K) :=
  Measure.pi (fun _ => ψ.haar)

/-- Partial Fourier transform. -/
@[no_expose] def halfFT (ψ : AddCharacter K) : 𝓢(Mat m K, ℂ) →L[ℂ] 𝓢(HalfProd m K, ℂ) :=
  (sliceOp (vecFT ψ)).comp halvesTest

variable [VecFourier] {ψ : AddCharacter K} (hψ : ψ ≠ 1)

include hψ

lemma halfMeasure_inv : halfMeasure m ψ⁻¹ = halfMeasure m ψ := by
  unfold halfMeasure
  rw [VecFourier.haar_inv hψ]

lemma halfFT_apply (Φ : 𝓢(Mat m K, ℂ)) (x y) :
    halfFT ψ Φ (x,y) =
      ∫ z, (ψ (z ⬝ᵥ y) : ℂ) * Φ (halves.symm (x,z)) ∂(halfMeasure m ψ) := by
  rw [halfFT, ContinuousLinearMap.comp_apply, sliceOp_apply, coe_vecFT hψ]
  rfl

omit hψ [VecFourier] in
lemma integrable_test {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (f : 𝓢(E, ℂ)) {μ : Measure E} (h : BorelSpace E) (hμ : μ.IsAddHaarMeasure) :
    Integrable f μ :=
  f.integrable

private lemma matFT_halves (Φ : 𝓢(Mat m K, ℂ)) (x y) :
    matFT ψ Φ (halves.symm (x,y)) =
      ∫ z, (ψ (z ⬝ᵥ x) : ℂ) * halfFT ψ Φ (z,y) ∂(halfMeasure m ψ) := by
  let μ := halfMeasure m ψ
  let F (p : HalfProd m K) :=
    (ψ (p.1 ⬝ᵥ x + p.2 ⬝ᵥ y) : ℂ) * Φ (halves.symm p)
  have hc : Continuous F := by unfold F; fun_prop
  let ν := matMeasure (Fin m) (Fin (m+1)) ψ.haar
  have hp : MeasurePreserving halves ν (μ.prod μ) := measurePreserving_halves _
  have he : MeasurableEmbedding (halves (m := m) (K := K)) :=
    halves.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hi : Integrable F (μ.prod μ) := by
    have hΦ : Integrable Φ ν :=
      integrable_test _ (inferInstance : BorelSpace (Mat m K))
        (inferInstance : ν.IsAddHaarMeasure)
    refine (hp.integrable_comp_emb he).mp (hΦ.mono
      (hc.comp halves.continuous).aestronglyMeasurable ?_)
    exact .of_forall fun X => by simp [F]
  trans ∫ p, F p ∂(μ.prod μ)
  · rw [← hp.integral_comp he, coe_matFT hψ]
    unfold AddCharacter.fourierMat
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp [halves_sum,F]
  · rw [integral_prod _ hi]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    rw [halfFT_apply hψ, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun w => by simp [F,mul_assoc])

/-- Reversal after full FT simply swaps the two coordinate sets
after half FT (as well as switching characters). -/
lemma halfFT_dual {Φ Φ' : 𝓢(Mat m K, ℂ)} {c : ℂ}
    (h : ∀ X, matFT ψ Φ X = c * Φ' ((long m K).val * X * (long (m+1) K).val))
    (x y) :
    halfFT ψ Φ (x,y) = c * halfFT ψ⁻¹ Φ' (y,x) := by
  let f := slice (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.prodComm ..) (halfFT ψ Φ)) y
  have he (z) : vecFT ψ f z = c * Φ' (halves.symm (y,z)) := by
    rw [coe_vecFT hψ]
    trans matFT ψ Φ (halves.symm (z,y))
    · rw [matFT_halves hψ]
      rfl
    · rw [h]
      congr 2
      apply halves.injective
      simp [halves_rev]
  trans vecFT ψ⁻¹ (vecFT ψ f) x
  · rw [vecFT_inv_vecFT hψ]
    rfl
  · have hi := inv_ne_one.mpr hψ
    rw [coe_vecFT hi, halfFT_apply hi, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by dsimp only; rw [he, mul_left_comm])

end

section

/-!
## The rectangular kernel via half Fourier transform
-/

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K] {m : ℕ}
variable [MeasurableSpace K] [BorelSpace K]

def ratio (m : ℕ) (ψ : AddCharacter K) : NNReal :=
  Classical.epsilon (fun c => halfMeasure m (stdCharacter K) = c • halfMeasure m ψ)

omit [IsArch K] in
lemma halfMeasure_std (m : ℕ) (ψ : AddCharacter K) :
    halfMeasure m (stdCharacter K) = ratio m ψ • halfMeasure m ψ :=
  Classical.epsilon_spec (show ∃ c : NNReal,
    halfMeasure m (stdCharacter K) = c • halfMeasure m ψ from
      ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩)

lemma ratio_inv [VecFourier] {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    ratio m ψ⁻¹ = ratio m ψ := by
  unfold ratio
  rw [halfMeasure_inv hψ]

omit [IsArch K] in
lemma measurePreserving_coords :
    MeasurePreserving (coords (m := m) (K := K)).symm (halfMeasure m (stdCharacter K))
      (du (m+1)) :=
  (Blocks.ones _).measurePreserving_unipotentEquiv_symm _

omit [IsArch K] in
lemma embedding_coords : MeasurableEmbedding (coords (m := m) (K := K)).symm :=
  (Blocks.ones _).unipotentHomeomorph.symm.toMeasurableEquiv.measurableEmbedding

section

variable (ψ : AddCharacter K) (Φ : Test m K) (h : MGL m K) (g : MGL (m+1) K)

omit [MeasurableSpace K] [BorelSpace K] in
lemma aFn_coords (y) :
    aFn ψ Φ h g (coords.symm y) =
      (ψ⁻¹ (y ⬝ᵥ tip) : ℂ) * pull h g Φ (halves.symm (tip,y)) := by
  rw [aFn, Matrix.mul_assoc (h⁻¹).val, AddCharacter.whit_apply, simpleSum_tip,
    pull_apply, Equiv.apply_symm_apply, mul_comm]
  rw [← halves.symm_apply_apply (frame m K * _), halves_frame, Equiv.apply_symm_apply]

lemma integrable_aFn : Integrable (aFn ψ Φ h g) (du _) := by
  apply (measurePreserving_coords.integrable_comp_emb embedding_coords).mp
  let f := slice (halvesTest (pull h g Φ)) tip
  have hi : Integrable f (halfMeasure m (stdCharacter K)) :=
    integrable_test _ (inferInstance : BorelSpace (Half m K)) (by infer_instance)
  have he (y) : (aFn ψ Φ h g ∘ coords.symm) y = (ψ⁻¹ (y ⬝ᵥ tip) : ℂ) * f y :=
    aFn_coords ψ Φ h g y
  rw [funext he]
  exact hi.mono (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun _ => by simp)

end

variable [VecFourier] {ψ : AddCharacter K}

/-- Formula for the rectangular kernel. -/
lemma A_eq (hψ : ψ ≠ 1) (Φ : Test m K) (h : MGL m K) (g : MGL (m+1) K) :
    A ψ Φ h g = ratio m ψ * halfFT ψ⁻¹ (pull h g Φ) (tip,tip) := by
  rw [A, ← measurePreserving_coords.integral_comp embedding_coords, halfMeasure_std m ψ⁻¹,
    integral_smul_nnreal_measure, ratio_inv hψ]
  simp_rw [aFn_coords]
  rw [← halfFT_apply (inv_ne_one.mpr hψ)]
  simp [NNReal.smul_def]

lemma continuous_A (hψ : ψ ≠ 1) {S : Type*} [TopologicalSpace S]
    {h : S → MGL m K} {g : S → MGL (m+1) K} {Φ : S → Test m K}
    (hc : Continuous Φ) (hh : Continuous h) (hg : Continuous g) :
    Continuous (fun s => A ψ (Φ s) (h s) (g s)) := by
  simp_rw [A_eq hψ]
  fun_prop

end

end OAI.NumberTheory.Langlands.Arch.Rect
