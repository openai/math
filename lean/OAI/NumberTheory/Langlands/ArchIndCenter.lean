module

public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.HilbRep.SmoothTo
public import OAI.NumberTheory.Langlands.MGL
import OAI.NumberTheory.Langlands.HilbRepCentral
import OAI.NumberTheory.Langlands.HilbRep.Smoothing
import OAI.NumberTheory.Langlands.ParabolicLemmas

/-!
# Action of scalars in lower induction
-/

public section

namespace OAI.NumberTheory.Langlands

theorem IndSpec.ind_central {G P M : Type} [Group G] [Group P] [Group M]
    [TopologicalSpace G] [TopologicalSpace M]
    (s : IndSpec G P M) [s.CompactSound] (τ : HilbRep M)
    (p : P) (hc : ∀ x, Commute (s.emb p) x) (hh : s.half p = 1)
    (c : ℂ) (h : ∀ x, τ.ρ (s.proj p) x = c • x) (y) :
    (s.ind τ).ρ (s.emb p) y = c • y := by
  refine (s.compactModel τ).dense.induction_on y
    (isClosed_eq (s.ind τ |>.ρ _).continuous (by fun_prop)) ?_
  intro f
  rw [← map_smul]
  apply (s.compactModel τ).action
  intro x
  rw [← (hc x).eq, f.property.2, hh, Complex.ofReal_one, one_smul, h]
  rfl

open Matrix.GeneralLinearGroup
variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : Type} [NontriviallyNormedField K] [LocalFld K]

namespace Blocks
variable (s : Blocks n ι)

theorem delta_constant_scalar {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R] (z : Rˣ) :
    s.delta (fun _ => scalar _ z) = 1 := by
  rw [delta_apply]
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  simp only [MGL.detNorm, MonoidHom.comp_apply, det_scalar, Fintype.card_fin, map_pow,
    ← pow_mul]
  rw [mul_comm, div_self (pow_ne_zero _ (uvol_pos z).ne')]

theorem lowerInd_scalar [(s.lowerSpec K).CompactSound]
    (τ : HilbRep (∀ i, MGL (s.size i) K)) (z : Kˣ)
    (c : ℂ) (h : ∀ x, τ.ρ (fun _ => scalar _ z) x = c • x) (y) :
    (s.lowerInd τ).ρ (scalar _ z) y = c • y := by
  let p : s.lower K := ⟨_, s.block_mem_lower (fun _ => scalar _ z)⟩
  have e : scalar _ z = (s.lowerSpec K).emb p := s.scalar_eq_block _
  have e' : s.lowerProj p = _ := s.lowerProj_block _
  rw [e]
  apply IndSpec.ind_central
  · rw [← e]
    exact scalar_commute z
  · rw [lowerSpec_half, e', delta_constant_scalar, Real.sqrt_one, inv_one]
  · rw [lowerSpec_proj, e']
    exact h
end Blocks

lemma HilbRep.SmoothTo.scalar {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
    {π σ : HilbRep G} (h : π.SmoothTo σ)
    {g : G} {c : ℂ} (hπ : ∀ x, π.ρ g x = c • x) (y) :
    σ.ρ g y = c • y := by
  obtain ⟨T, hd, ht⟩ := h
  have hs := σ.denseRange_sVal.comp hd σ.sVal.continuous
  refine hs.induction_on y (isClosed_eq (σ.ρ g).continuous (by fun_prop)) ?_
  intro x
  have hx : π.sρ g x = c • x := by ext; exact hπ _
  change (σ.sρ g (T x)).val = _
  rw [← ht, hx, map_smul]
  rfl

namespace Arch
open Blocks

variable [IsArch K] [HasArchInd]

theorem principal_scalar (χ : Fin n → LocalChar K) (z : Kˣ) (x) :
    (principal χ).ρ (scalar _ z) x = ((∏ i, χ i) z : ℂ) • x := by
  apply lowerInd_scalar
  intro y
  rw [leviLine_ρ, leviChar_apply]
  have e (s : Finset (Fin n)) : (∏ i ∈ s, χ i) z = ∏ i ∈ s, χ i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]; rfl
  rw [e]
  simp [det_scalar]


theorem central_eq_of_principal {π : HilbDual (MGL n K)} {χ : Fin n → LocalChar K}
    (h : (principal χ).SmoothTo π.rep) :
    π.central = ∏ i, χ i := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.rep)
  ext z
  exact π.central_eq hx (h.scalar (principal_scalar χ z) x)

end Arch
end OAI.NumberTheory.Langlands
