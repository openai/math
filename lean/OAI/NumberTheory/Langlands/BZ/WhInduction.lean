module

public import OAI.NumberTheory.Langlands.BZ.LowerAssociation
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.MeasureTheory.Langlands.MatMeasure
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Induced Whittaker functional

For lower normalized induction and any additive Haar measure,
`inducedWh` is the Whittaker functional characterized on sections
supported in the open cell by a Jacquet integral. It does not require
irreducibility nor finiteness hypotheses. `WhInduction` is the interface
for the main properties. In addition to the defining integral, we give a
cutoff prescription for all sections, and strict compatibility with
lower-product associativity (same Haar measure at each step).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

open MeasureTheory.Langlands

open _root_.MeasureTheory MGL
open scoped TensorProduct

/-- Tensor product of scalar-valued functionals. -/
def tensorEval {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] ℂ) (g : W →ₗ[ℂ] ℂ) : (V ⊗[ℂ] W) →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map f g)

@[simp] lemma tensorEval_tmul {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] ℂ) (g : W →ₗ[ℂ] ℂ) (v : V) (w : W) :
    tensorEval f g (v ⊗ₜ[ℂ] w) = f v * g w := by
  rw [tensorEval, LinearMap.comp_apply, TensorProduct.map_tmul]
  rfl

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {ψ : AddCharacter K}

local notation "Rect" => Matrix (Fin a) (Fin b) K

/-- Section supported in the open cell. -/
def OnOpen (h : a + b = n) (v : lowerProdAt h π τ) : Prop :=
  ∀ g, lowerEval h π τ g v ≠ 0 →
    ∃ p ∈ (Blocks.bin a b h).lower K, ∃ X : Rect, g = p * rad₂ a b h X

variable (h : a + b = n) (L : wh ψ π) (M : wh ψ τ)

/-- Integrand defining the induced Whittaker functional. -/
def inducedWhIntegrand (v : lowerProdAt h π τ) (X : Rect) : ℂ :=
  (ψ (simpleSum (rad₂ a b h X)) : ℂ)⁻¹ *
    tensorEval L.val M.val (lowerEval h π τ (rad₂ a b h X) v)

/-- Cutoff-integral specification: containing a sufficiently large compact,
and stable by finitely many unipotent affine transformations. -/
def HasCutoffIntegral [MeasurableSpace K] (μ : Measure Rect) (f : Rect → ℂ) (z : ℂ) : Prop :=
  ∃ C : Set Rect, IsCompact C ∧
    ∃ (A : Finset (unip a K)) (B : Finset (unip b K)) (D : Finset Rect),
      ∀ S : Set Rect, IsCompact S → IsOpen S → C ⊆ S →
        (∀ u ∈ A, ∀ X, u.val.val * X ∈ S ↔ X ∈ S) →
        (∀ u ∈ B, ∀ X, X * u.val.val ∈ S ↔ X ∈ S) →
        (∀ Y ∈ D, ∀ X, X + Y ∈ S ↔ X ∈ S) →
        z = ∫ X in S, f X ∂μ

/-- Induced Whittaker functional. -/
def inducedWh [MeasurableSpace K] (μ : Measure K)
    (h : a + b = n) (L : wh ψ π) (M : wh ψ τ) :
    wh ψ (lowerProdAt h π τ) :=
  Classical.epsilon fun W =>
    ∀ v, OnOpen h v →
      W.val v = ∫ X, inducedWhIntegrand h L M v X ∂(matMeasure _ _ μ)

end

class WhInduction (K : Type) [NontriviallyNormedField K] : Prop where
  open_section [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} (h : a + b = n)
      (π : SmRep (MGL a K)) (τ : SmRep (MGL b K))
      (f : Matrix (Fin a) (Fin b) K → π.V ⊗[ℂ] τ.V)
      (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ v : lowerProdAt h π τ, OnOpen h v ∧
      ∀ X, lowerEval h π τ (rad₂ a b h X) v = f X

  compact_onOpen [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} {h : a + b = n}
      {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      {v : lowerProdAt h π τ} (hv : OnOpen h v) :
    HasCompactSupport (fun X => lowerEval h π τ (rad₂ a b h X) v)

  wh_ext_onOpen [LocalFld K] [IsUltrametricDist K] {a b n : ℕ} {h : a + b = n}
      {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {ψ : AddCharacter K} (hψ : ψ ≠ 1)
      {L M : wh ψ (lowerProdAt h π τ)}
      (he : ∀ v, OnOpen h v → L.val v = M.val v) :
    L = M

  inducedWh_integral [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      {ψ : AddCharacter K} (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
      (h : a + b = n) (L : wh ψ π) (M : wh ψ τ)
      (v : lowerProdAt h π τ)
      (hv : HasCompactSupport (inducedWhIntegrand h L M v)) :
    (inducedWh μ h L M).val v = ∫ X, inducedWhIntegrand h L M v X ∂(matMeasure _ _ μ)

  inducedWh_cutoff [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      {ψ : AddCharacter K} (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
      (h : a + b = n) (L : wh ψ π) (M : wh ψ τ)
      (v : lowerProdAt h π τ) :
    HasCutoffIntegral (matMeasure _ _ μ) (inducedWhIntegrand h L M v)
      ((inducedWh μ h L M).val v)

  inducedWh_ne_zero [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      {ψ : AddCharacter K} (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
      (h : a + b = n) {L : wh ψ π} {M : wh ψ τ}
      (hL : L ≠ 0) (hM : M ≠ 0) :
    inducedWh μ h L M ≠ 0

  inducedWh_isLowerAssoc [LocalFld K] [IsUltrametricDist K] [MeasurableSpace K] [BorelSpace K]
      {n a b c d e : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
      {σ : SmRep (MGL c K)}
      {ψ : AddCharacter K} (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
      {hab : a + b = d} {hdc : d + c = n} {hbc : b + c = e} {hae : a + e = n}
      {f} (hf : IsLowerAssoc hab hdc hbc hae π τ σ f)
      (L : wh ψ π) (M : wh ψ τ) (N : wh ψ σ) (v) :
    (inducedWh μ hae L (inducedWh μ hbc M N)).val (f v) =
      (inducedWh μ hdc (inducedWh μ hab L M) N).val v

abbrev AllWhInduction : Prop := ∀ (K : Type) [NontriviallyNormedField K], WhInduction K

export WhInduction (
  open_section
  compact_onOpen
  wh_ext_onOpen
  inducedWh_integral
  inducedWh_cutoff
  inducedWh_ne_zero
  inducedWh_isLowerAssoc)

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [WhInduction K] {a b n : ℕ} {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)}
  {ψ : AddCharacter K}

lemma compact_inducedWhIntegrand {h : a + b = n}
    (L : wh ψ π) (M : wh ψ τ) {v : lowerProdAt h π τ}
    (hv : OnOpen h v) :
    HasCompactSupport (inducedWhIntegrand h L M v) := by
  refine (compact_onOpen hv).mono' ?_
  intro X hX
  apply subset_tsupport
  intro he
  apply hX
  simp [inducedWhIntegrand, he]

variable [MeasurableSpace K] [BorelSpace K]

lemma inducedWh_onOpen (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (h : a + b = n) (L : wh ψ π) (M : wh ψ τ)
    {v : lowerProdAt h π τ} (hv : OnOpen h v) :
    (inducedWh μ h L M).val v = ∫ X, inducedWhIntegrand h L M v X ∂(matMeasure _ _ μ) :=
  inducedWh_integral hψ μ h L M v (compact_inducedWhIntegrand _ _ hv)

lemma inducedWh_assoc [LowerAssociation K] {c d e : ℕ} {σ : SmRep (MGL c K)}
    (hψ : ψ ≠ 1) (μ : Measure K) [μ.IsAddHaarMeasure]
    (hab : a + b = d) (hdc : d + c = n) (hbc : b + c = e) (hae : a + e = n)
    (L : wh ψ π) (M : wh ψ τ) (N : wh ψ σ) (v) :
    (inducedWh μ hae L (inducedWh μ hbc M N)).val (lowerAssoc hab hdc hbc hae π τ σ v) =
      (inducedWh μ hdc (inducedWh μ hab L M) N).val v :=
  inducedWh_isLowerAssoc hψ μ (isLowerAssoc_lowerAssoc hab hdc hbc hae π τ σ) L M N v

end OAI.NumberTheory.Langlands.BZ
