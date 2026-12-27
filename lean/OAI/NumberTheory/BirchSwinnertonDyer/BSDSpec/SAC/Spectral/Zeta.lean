module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Formula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Zeta.Zeta

/-! Zeta recovery. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD

namespace Spectral

open _root_.CategoryTheory CategoryTheory
attribute [local instance 2000] Preorder.smallCategory
variable {C : Type 1} [SmallCategory C] [Abelian C] [Abelian (Ind C)]
  [(Ind.yoneda (C := C)).PreservesZeroMorphisms]
  [MonoidalCategory C] [Length C]
  {W : Pole ⥤ C} {R : Cohomology C}

lemma chi_pair (hr : RiemannRoch weights W R) (s : Seam) (A B : Pole) :
    chi R (pair A B (-s)) =
      (weights.width A - weights.μ s) * (weights.width B - weights.ν s) -
        weights.energy s := by
  rw [hr.star _ 0]
  · have e : (Finset.univ : Finset (Edge 2)) = {⟨(0,1), by decide⟩} := by decide
    simp [Fin.prod_univ_two, width, e, pair, energy_neg, sub_eq_add_neg,
      show ((Finset.univ.erase (0 : Fin 2)).erase 1) = ∅ from by decide]
  · intro a b h
    have := h.ne
    omega

private lemma carry (p : P2.Zeta.Pulse) :
    ∃ s, Carries p.f s ∧ weights.μ s = p0 p.f ∧ weights.ν s = p1 p.f ∧
      HasSum (fun z : zeros => multiplicity z * ‖laplace p.f z‖ ^ 2)
        (2 * weights.energy s) := by
  obtain ⟨s,h⟩ := seams_surjective (P2.Zeta.seam p)
  refine ⟨s, fun t σ => congrArg (fun s : P2.Seam => s ⟨t,σ⟩) h, ?_⟩
  rw [μ_eq,ν_eq,energy_eq,h]
  exact ⟨P2.Zeta.seam_μ p,P2.Zeta.seam_ν p,P2.Zeta.zero_sum p⟩

theorem zeta (hr : RiemannRoch weights W R) : Zeta weights R where
  zeros_spec z :=
    ⟨P1.Riemann.real_part z,P1.Riemann.order_eq_multiplicity z,P1.Riemann.multiplicity_pos z⟩
  intro_formula f hf hc := by
    let p : P2.Zeta.Pulse := ⟨f,hf,hc⟩
    obtain ⟨s,hs,eμ,eν,he⟩ := carry p
    refine ⟨P2.Zeta.integrable_P p,P2.Zeta.P_zero p,P2.Zeta.P_one p,s,hs,_,he,
      fun A B => ?_⟩
    rw [show f = p.f from rfl, ← eμ, ← eν, ← mul_assoc,
      show (1/2:ℝ) * 2 = 1 by norm_num, one_mul]
    exact ⟨chi_pair hr .., fun ha => cancels hr (.inl ha)⟩
  frequencies f hf hc u := by
    let p : P2.Zeta.Pulse := ⟨f,hf,hc⟩
    obtain ⟨s,hs,eμ,-,he⟩ := carry (P2.Zeta.echo p u)
    refine ⟨s,hs, fun A B ha => ?_⟩
    have hi : Cancels weights s A B := .inl (ha.trans eμ.symm)
    have h := he.div_const 2
    rw [L,(cancels hr hi).1]
    rw [mul_div_cancel_left₀ _ (by norm_num)] at h
    refine h.congr_fun fun z => ?_
    have e :
        ‖laplace (P2.Zeta.echo p u).f z‖ ^ 2 =
          (2 * (1 + Real.cos (u * z.val.im))) * ‖laplace f z‖ ^ 2 :=
      P2.Zeta.P_echo_sq p u z
    rw [e]
    ring

end Spectral
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
