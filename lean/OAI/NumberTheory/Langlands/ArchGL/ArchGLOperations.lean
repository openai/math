module

public import OAI.NumberTheory.Langlands.ArchGL.ModelAPI
public import OAI.NumberTheory.Langlands.ArchGL.Presentation
import OAI.NumberTheory.Langlands.ArchGL.Symmetry
import OAI.NumberTheory.Langlands.IndSpec.Twist
import OAI.NumberTheory.Langlands.LocalChar.ArchClass
import OAI.NumberTheory.Langlands.OpsBasic
import OAI.NumberTheory.Langlands.HilbRep.TensorOps

/-!
# Operations on the models
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArchGL

open Langlands

open Langlands.HilbRep InnerProductSpace

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

omit [LocalFld K] [IsArch K] in
lemma conj_detTwist (π : HilbRep (MGL n K)) (χ : Kˣ →ₜ* ℂˣ) (h : χ.IsUnitary) :
    (π.detTwist χ).conj.IsIso (π.conj.detTwist χ⁻¹) := by
  refine ⟨LinearIsometryEquiv.refl ℂ π.conj, fun g x => ?_⟩
  obtain ⟨x,rfl⟩ := (toDual ℂ π).surjective x
  change (π.detTwist χ).conj.ρ g _ = (π.conj.detTwist χ⁻¹).ρ g (toDual ℂ π x)
  rw [conj_ρ, detTwist_ρ, map_smulₛₗ, detTwist_ρ, h.inv_eq_conj, conj_ρ]

private lemma conj_trivial (G : Type) [Group G] [TopologicalSpace G] :
    (trivial G).conj.IsIso (trivial G) := by
  let e : ℂ ≃ₗᵢ⋆[ℂ] ℂ :=
    { Complex.conjLIE with map_smul' := by intros; exact map_mul (starRingEnd ℂ) _ _ }
  refine ⟨(toDual ℂ ℂ).symm.trans e, fun g x => ?_⟩
  obtain ⟨x,rfl⟩ := (toDual ℂ (trivial G)).surjective x
  rw [conj_ρ]
  rfl

omit [LocalFld K] [IsArch K] in
lemma conj_line (χ : LocalChar K) (h : χ.IsUnitary) :
    (line χ).conj.IsIso (line χ⁻¹) :=
  (conj_detTwist _ χ h).trans ((conj_trivial _).twist _)

section ParInd

variable [HasArchInd] {ι : Type} [Fintype ι] [LinearOrder ι]
  (s : Blocks n ι) (τ : ∀ i, Rep K (s.size i))

lemma conj_parInd :
    (s.parInd τ).conj.IsIso (s.parInd fun i => (τ i).conj) :=
  (IndSpec.ind_conj _ _).trans (IndSpec.ind_isIso (isIso_tensor_conj τ).symm)

lemma parInd_unitary (hu : ∀ i, (τ i).Unitary) : (s.parInd τ).Unitary :=
  IndSpec.ind_unitary (unitary_tensor τ hu)

lemma Presentation.rep_unitary (x : Presentation K n) : x.rep.Unitary :=
  parInd_unitary _ _ fun i => block_unitary _ (x.degree i) (x.unitary i)

end ParInd

variable [HasArchTower]

lemma conj_block (b : ArchBlock) (hd : b.degree = absDegree K) (hu : b.Unitary) :
    Of (b.rep K).conj {b.dual} := by
  have hd' : b.dual.degree = absDegree K := by cases b <;> exact hd
  have hu' : b.dual.Unitary := by
    cases b <;> simpa [ArchBlock.Unitary, ArchBlock.dual, ArchBlock.exponent] using hu
  have h := of_block _ hd' hu'
  cases b with
  | plane k s =>
    suffices hi : ((ArchBlock.plane k s).rep K).conj.IsIso
        ((ArchBlock.plane k (-s)).rep K) from h.congr hi.symm
    rw [rep_plane k s hd.symm, rep_plane k _ hd.symm, LocalChar.normPow_neg]
    refine (conj_detTwist _ _ ?_).trans ((realDiscrete_conj hd.symm _).twist _)
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_normPow]
    exact hu
  | real e s =>
    suffices hi : (line (LocalChar.arch K e.val s)).conj.IsIso
        (line (LocalChar.arch K e.val (-s))) from h.congr hi.symm
    have he : LocalChar.arch K e.val (-s) = (LocalChar.arch K e.val s)⁻¹ := by
      have : absDegree K = 1 := hd.symm
      simp [LocalChar.arch_ext_iff, LocalChar.weight_inv, LocalChar.weight_arch, this]
    rw [he]
    apply conj_line
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_arch]
    exact hu
  | complex m s =>
    suffices hi : (line (LocalChar.arch K m s)).conj.IsIso
        (line (LocalChar.arch K (-m) (-s))) from h.congr hi.symm
    rw [LocalChar.arch_neg]
    apply conj_line
    rw [LocalChar.isUnitary_iff, LocalChar.exponent_arch]
    exact hu

theorem operations_of : Operations where
  block := of_block
  ind := parInd_of
  unitary h := by
    obtain ⟨x, -, hi⟩ := h.presentation
    exact hi.symm.unitary x.rep_unitary
  conj h := by
    obtain ⟨x, rfl, hi⟩ := h.presentation
    have h' := hi.conj.trans (conj_parInd _ _)
    have H : x.labels.map ArchBlock.dual = ∑ i, ({(x.b i).dual} : Multiset ArchBlock) := by
      rw [← Multiset.sum_map_singleton (s := x.labels.map ArchBlock.dual)]
      simp only [Presentation.labels, Multiset.map_map]
      rfl
    rw [H]
    exact (parInd_of x.parts fun i =>
      conj_block _ (x.degree i) (x.unitary i)).congr h'.symm

end OAI.NumberTheory.Langlands.ArchGL
