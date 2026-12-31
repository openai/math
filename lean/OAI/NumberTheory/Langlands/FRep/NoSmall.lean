module

public import OAI.NumberTheory.Langlands.FRep.Continuous
public import OAI.NumberTheory.Langlands.FRep.OpenKer
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import OAI.Topology.Langlands.CompactOpen

/-!
# Small subgroups and open kernels
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Topology.Langlands

open Filter _root_.Topology

variable {G : Type*} [Group G] [TopologicalSpace G]

private theorem small_subgroups {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (f : G →* R) (hc : Continuous f) :
    ∃ U ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ U → ∀ g ∈ S, f g = 1 := by
  refine ⟨{g | ‖f g - 1‖ < 1/2}, ?_, ?_⟩
  · exact (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds (by simp)
  intro S hS
  let e (g : S) := f g - 1
  have he (g) : ‖e g‖ ≤ 1/2 := le_of_lt (hS g.2)
  let d := ⨆ g, ‖e g‖
  have hd (g) : ‖e g‖ ≤ d := by
    refine le_ciSup (f := fun g => ‖e g‖) ⟨1/2, ?_⟩ g
    rintro _ ⟨x,rfl⟩
    exact he x
  have hd' : d ≤ d * (3/4) := by
    apply ciSup_le
    intro g
    have heq : (2 : ℂ) • e g = e (g * g) - e g * e g := by
      rw [two_smul]
      simp only [e, Subgroup.coe_mul, map_mul, sub_mul, mul_sub, one_mul, mul_one]
      abel
    have hbound : ‖e g * e g‖ ≤ 1/2 * d :=
      (norm_mul_le _ _).trans (mul_le_mul (he g) (hd g) (norm_nonneg _) (by norm_num))
    have hh := (norm_sub_le (e (g*g)) (e g * e g)).trans (add_le_add (hd _) hbound)
    rw [← heq, norm_smul, Complex.norm_ofNat] at hh
    linarith
  intro g hg
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hd ⟨g,hg⟩).trans (by linarith)))

variable {X : FRep ℂ G}

open scoped Matrix.Norms.Operator in
theorem IsContinuous.exists_small (h : X.IsContinuous) :
    ∃ U ∈ 𝓝 (1 : G), ∀ S : Subgroup G, (S : Set G) ⊆ U → S ≤ X.ρ.ker := by
  let b := Module.finBasis ℂ X
  let m := LinearMap.toMatrixAlgEquiv b
  obtain ⟨U, hU, hu⟩ := small_subgroups (m.toAlgHom.toMonoidHom.comp X.ρ) (h.matrix b)
  refine ⟨U, hU, fun S hS g hg => ?_⟩
  change X.ρ g = 1
  apply m.injective
  rw [map_one]
  exact hu S hS g hg

theorem IsContinuous.openKer [IsTopologicalGroup G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (h : X.IsContinuous) :
    X.OpenKer := by
  have : T1Space G := by
    constructor
    intro g
    rw [← connectedComponent_eq_singleton]
    exact isClosed_connectedComponent
  obtain ⟨U, hU, hu⟩ := h.exists_small
  obtain ⟨S, hs, hS⟩ := exists_isCO_le hU
  rw [openKer_iff_eventually]
  filter_upwards [hs.mem_nhds] with g hg
  exact hu S hS hg

end OAI.NumberTheory.Langlands.FRep
