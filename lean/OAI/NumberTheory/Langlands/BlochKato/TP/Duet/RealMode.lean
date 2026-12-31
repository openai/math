module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Fanfare.DuetAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Duet.Play.Perform
import OAI.NumberTheory.Langlands.BlochKato.TP.PackedSynthesis

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Instantiation on one complex mode. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Duet

open Matrix Module
open scoped InnerProductSpace

open Fanfare

variable {K D : Type} [Group K] [TopologicalSpace K] [Fintype D] [DecidableEq D]
  {U : K → Matrix D D ℂ}

private def play (h : Lit U) : Play K (EuclideanSpace ℂ D) where
  ρ g := (U g).toEuclideanLin.restrictScalars ℝ
  one := by
    refine LinearMap.ext fun x => ?_
    ext i
    change (U 1 *ᵥ x.ofLp) i = _
    rw [h.one, one_mulVec]
    rfl
  unit g x := by
    change ‖(U g).toEuclideanLin x‖ = _
    have e : (U g)ᴴ.toEuclideanLin ((U g).toEuclideanLin x) = x := by
      ext i
      change ((U g)ᴴ *ᵥ U g *ᵥ x.ofLp) i = _
      rw [mulVec_mulVec, h.unitary, one_mulVec]
    rw [← Real.sqrt_sq (norm_nonneg ((U g).toEuclideanLin x)),
      ← real_inner_self_eq_norm_sq, inner_matrix, e,
      real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  J := Complex.I • LinearMap.id
  comm g x := by simp
  sq x := by simp [smul_smul]
  iso x := by simp [norm_smul]
  full P stable hJ ne := by
    obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
    have hs (M : Matrix D D ℂ) : M.toEuclideanLin x ∈ P := by
      have hM : M ∈ Submodule.span ℂ (Set.range U) := h.span.symm ▸ Submodule.mem_top
      induction hM using Submodule.span_induction with
      | mem M hM =>
        obtain ⟨g,rfl⟩ := hM
        exact stable g _ hx
      | zero => simp
      | add _ _ _ _ h₁ h₂ =>
        rw [map_add, LinearMap.add_apply]
        exact P.add_mem h₁ h₂
      | smul z _ _ ih =>
        rw [map_smul, LinearMap.smul_apply, ← Complex.re_add_im z, add_smul, mul_smul,
          Complex.coe_smul, Complex.coe_smul]
        exact P.add_mem (P.smul_mem _ ih) (P.smul_mem _ (hJ _ ih))
    refine top_unique (fun y _ => ?_)
    obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one ℂ hne
    obtain ⟨M,hM⟩ := toEuclideanLin.surjective (l.smulRight y)
    simpa [hM, hl] using hs M

private def basis (D : Type) [Fintype D] [DecidableEq D] :
    Basis (D × Fin 2) ℝ (EuclideanSpace ℂ D) :=
  Basis.ofEquivFun (WithLp.linearEquiv _ _ _ ≪≫ₗ Fanfare.vec)

private theorem mat_eq (f : EuclideanSpace ℂ D →ₗ[ℝ] EuclideanSpace ℂ D)
    (M : Matrix (D × Fin 2) (D × Fin 2) ℝ)
    (h : ∀ x : EuclideanSpace ℂ D, M *ᵥ vec x.ofLp = vec (f x).ofLp) :
    LinearMap.toMatrix (basis D) (basis D) f = M := by
  apply Matrix.ext_of_mulVec_single
  intro i
  obtain ⟨x,hx⟩ := (basis D).equivFun.surjective (Pi.single i 1)
  rw [← hx]
  refine (LinearMap.toMatrix_mulVec_repr (basis D) (basis D) f x).trans ?_
  change (basis D).equivFun (f x) = _
  rw [basis, Basis.equivFun_ofEquivFun]
  exact (h x).symm

theorem mode (p : ℕ) [Fact p.Prime] {H : HilbRep (TimeGroup K)} {m : ℕ}
    (hu : H.Unitary) (h : Bright H U m) :
    ∃ (d : Type) (_ : Fintype d) (x : d → H),
      (∀ (z : TimeGroup K), (realify p U).U z.2 = (realify p U).U 1 →
        ∀ i, H.ρ z (x i) = x i) ∧
      Duet (modeI D) (Chime.byVectors x) (realify p U).U (2*m) := by
  let A := play h.toLit
  have he g : LinearMap.toMatrix (basis D) (basis D) (A.ρ g) = (realify p U).U g := by
    rw [realify_U]
    exact mat_eq _ _ (fun x => Pack.mulVec reIm (fun _ => U g) (fun _ => x.ofLp))
  have hj : LinearMap.toMatrix (basis D) (basis D) A.J = modeI D :=
    mat_eq _ _ (fun x => modeI_vec x.ofLp)
  rw [← hj, ← funext he]
  obtain ⟨F,inj,hF⟩ := h.multiplicity
  refine A.synthesis (basis D) hu F inj hF ?_
  rw [finrank_prod, finrank_pi_fintype]
  simp
  omega

end Duet

end OAI.NumberTheory.Langlands.BlochKato.TP
