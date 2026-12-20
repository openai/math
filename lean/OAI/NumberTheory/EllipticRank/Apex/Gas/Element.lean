module
public import OAI.NumberTheory.EllipticRank.Apex.Gas.Vapor

@[expose] public section
set_option autoImplicit false
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open MvPolynomial
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor ScoreSector Chip Bose Bose.Device

variable {S σ K I : Type} [Fintype σ] [Field K]
variable {W : Finset S → ℝ} {v : AbsoluteValue K ℝ}

namespace Gas
variable (g : Gas S σ)

/-- One-variable baseline gas. -/
abbrev component (K : Type) [Field K] (s : σ) (c : ℝ) : Device S K :=
  Device.row g.row ((bundle (g.facets s) Polynomial.X).prod
    (tap g.core c Polynomial.X))

variable (P : Price W v)

omit [Fintype σ] in
lemma component_price (s : σ) (c : ℝ) :
    (g.component K s c).price P =
      model P g.row (insert ⟨g.core,c⟩ (g.facets s)) := by
  rw [←Finset.union_singleton]
  symm
  unfold model
  exact Same.price (((bundle_union ..).trans ((Same.refl _).prod (bundle_singleton ..))).row _)

omit [Fintype σ] in
lemma component_val (s : σ) (c : ℝ) (n : g.facets s → ℕ) (a b : ℕ) :
    (g.component K s c).val ((n,a),b) = if (∑ i, n i) + a = b then 1 else 0 := by
  simp [Finset.prod_pow_eq_pow_sum, ←pow_add, Polynomial.coeff_X_pow,eq_comm]

def parts : g.Index (σ →₀ ℕ) ≃ ((s : σ) → ((g.facets s → ℕ) × ℕ) × ℕ) where
  toFun x s := ((x.2.1 s,x.2.2 s),x.1 s)
  invFun y :=
    (Finsupp.equivFunOnFinite.symm (fun s => (y s).2),
      fun s => (y s).1.1, Finsupp.equivFunOnFinite.symm (fun s => (y s).1.2))
  left_inv _ := by ext <;> rfl
  right_inv _ := rfl

/-- Linear-score baseline price as sum of scalar model prices:
tensor factors by variable. -/
theorem clean (c : σ → ℝ) :
    (g.steam K id (linear c)).price P =
      ∑ s, model P g.row (insert ⟨g.core,c s⟩ (g.facets s)) := by
  have pi : (Device.pi fun s => g.component K s (c s)).price P =
      ∑ s, (g.component K s (c s)).price P :=
    P.sector_tpi (fun s => (g.component K s (c s)).isScore) _
  simp_rw [←component_price]
  rw [←pi]
  refine price_eq P g.parts ?_ ?_ ?_
  · exact fun _ _ _ h s => ⟨⟨h.2.1 s,
      fun e => DFunLike.congr_fun (h.2.2 e) s⟩,
      fun e => DFunLike.congr_fun (h.1 e) s⟩
  · intro x
    rw [steam_val,id_eq,pi_val]
    split
    · rename_i h
      symm
      exact Finset.prod_eq_one fun s _ =>
        (component_val ..).trans (ite_eq_left (DFunLike.congr_fun h s))
    · rename_i h
      obtain ⟨s,ne⟩ : ∃ s, (g.flow x.2.1 + x.2.2) s ≠ x.1 s := by
        by_contra! e; exact h (Finsupp.ext e)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) ((component_val ..).trans (ite_eq_right ne))
  · intro x
    simp [steam,scene,out,facet,linear,component,parts,Finset.sum_add_distrib]
    ring

end Gas
end OAI.NumberTheory.EllipticRank.Apex
