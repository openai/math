module

public import OAI.NumberTheory.Langlands.BZ.WhInduction
public import OAI.NumberTheory.Langlands.FiniteRS.Pair

/-! # Conventions for crossing two generic representations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FiniteRS

open MeasureTheory.Langlands
open _root_.MeasureTheory Filter BZ MGL
open scoped _root_.Topology TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {a b n : ℕ} {ψ : AddCharacter K}
  {π : SmRep (MGL a K)} {σ : SmRep (MGL b K)}

section
variable {V W X Y : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup X] [AddCommGroup Y]
  [Module ℂ V] [Module ℂ W] [Module ℂ X] [Module ℂ Y]
  (L : V →ₗ[ℂ] ℂ) (S : W →ₗ[ℂ] ℂ)

lemma tensorEval_comm (v : W ⊗[ℂ] V) :
    tensorEval L S (TensorProduct.comm ℂ W V v) = tensorEval S L v := by
  induction v with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul => rw [TensorProduct.comm_tmul, tensorEval_tmul, tensorEval_tmul, mul_comm]

lemma tensorEval_map (f : X →ₗ[ℂ] V) (g : Y →ₗ[ℂ] W) (v : X ⊗[ℂ] Y) :
    tensorEval L S (TensorProduct.map f g v) = tensorEval (L.comp f) (S.comp g) v := by
  induction v with
  | add v w hv hw => simp only [map_add, hv, hw]
  | tmul => rw [TensorProduct.map_tmul, tensorEval_tmul, tensorEval_tmul]; rfl

lemma tensorEval_smul (x y : ℂ) (v : V ⊗[ℂ] W) :
    tensorEval (x • L) (y • S) v = x * y * tensorEval L S v := by
  induction v with
  | add v w hv hw => rw [map_add, hv, hw, map_add, mul_add]
  | tmul =>
    simp only [tensorEval_tmul, LinearMap.smul_apply, smul_eq_mul]
    ring
end

lemma rev (h : a+b=n) : b+a=n := by omega

omit [LocalFld K] [IsUltrametricDist K] in
def cross (h : a+b=n) (Y : Matrix (Fin a) (Fin b) K) : MGL n K :=
  rad₂ a b h Y * swap₂ b a (rev h)

abbrev positive (π : SmRep (MGL a K)) (s : ℂ) :=
  π.detTwist (LocalChar.normPow K ((s-1)/2))

abbrev negative (σ : SmRep (MGL b K)) (s : ℂ) :=
  σ.detTwist (LocalChar.normPow K (-((s-1)/2)))

section
variable (h : a+b=n) (π : SmRep (MGL a K)) (σ : SmRep (MGL b K))

/-- Scalar evaluation in lower induction. -/
def ev (L : π →ₗ[ℂ] ℂ) (S : σ →ₗ[ℂ] ℂ) (g : MGL n K) :
    lowerProdAt h π σ →ₗ[ℂ] ℂ :=
  (tensorEval L S).comp (lowerEval h π σ g)
end

variable (h : a+b=n)

lemma ev_eq (L : π →ₗ[ℂ] ℂ) (S : σ →ₗ[ℂ] ℂ) (g : MGL n K) (f : lowerProdAt h π σ) :
    ev h π σ L S g f = tensorEval L S (lowerEval h π σ g f) := rfl

lemma ev_ρ (L : π →ₗ[ℂ] ℂ) (S : σ →ₗ[ℂ] ℂ) (g k : MGL n K) (f : lowerProdAt h π σ) :
    ev h π σ L S g ((lowerProdAt h π σ).ρ k f) = ev h π σ L S (g*k) f := by
  rw [ev_eq, lowerEval_ρ, ev_eq]

lemma lc_lower (f : lowerProdAt h π σ) :
    IsLocallyConstant (fun g => lowerEval h π σ g f) := by
  refine (IsLocallyConstant.iff_eventually_eq ..).mpr fun g => ?_
  have ht : Tendsto (fun k => g⁻¹ * k) (𝓝 g) (𝓝 1) := by
    simpa only [inv_mul_cancel] using (show Continuous (fun k => g⁻¹ * k) from
      continuous_const.mul continuous_id).tendsto g
  filter_upwards [ht.eventually (lowerEval_smooth h π σ f)] with k hk
  simpa using hk g

variable [MeasurableSpace K] [BorelSpace K]

abbrev rect (ψ : AddCharacter K) : Measure (Matrix (Fin a) (Fin b) K) :=
  matMeasure _ _ ψ.haar

def Converges (ψ : AddCharacter K) (π : SmRep (MGL a K)) (σ : SmRep (MGL b K)) : Prop :=
  ∀ (L : wh ψ π) (S : wh ψ σ) (f : lowerProdAt h π σ) (g : MGL n K),
    Integrable (fun Y => ev h π σ L.val S.val (cross h Y * g) f) (rect ψ)
end OAI.NumberTheory.Langlands.FiniteRS
