module
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {I J : Obj}
  [Testable I] [Testable J] [HFinite I] [ni : Nonempty I] [HFinite J] [nj : Nonempty J]

variable (u : I ⟶ᵢ J) (inj : Function.Injective u)
    (dense : (hcard I : ℝˢ) / (hcard J : ℝˢ) =ₐ[G.v] 1)
    {f : J → G.R}
include inj dense

private theorem sample_le (l : Legal f) : ravg (fun i => f (u i)) ≤ ravg f := by
  obtain ⟨g,r⟩ := l.approxRes
  have a := reval_approx (HDist.measure (HDist.unif I)) (f:=fun i => f (u i))
    (g:=fun i => g (u i)) (by legal) (fun i => r _)
  have b := reval_approx (HDist.measure (HDist.unif J)) (by legal) r
  let ρ := (hcard I : ℝˢ) / (hcard J : ℝˢ)
  obtain ⟨j,e⟩ : ∃ j, ρ * (heval (HDist.measure (HDist.unif I)) (fun i => g (u i)) - g j) ≤
      heval (HDist.measure (HDist.unif J)) g - g j := by
    unfold Function.Injective at inj
    standardize with inj ni nj
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    obtain ⟨j,_,m⟩ := Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    refine ⟨j,?_⟩
    have h : ∑ i, (g (u i) - g j) ≤ ∑ y, (g y - g j) := by
      classical
      have d : ∑ y ∈ Finset.univ.image u, (g y - g j) ≤ ∑ y, (g y - g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun y _ _ => sub_nonneg.mpr (m y (Finset.mem_univ _)))
      rwa [Finset.sum_image (Function.Injective.injOn inj)] at d
    simp [Finset.sum_sub_distrib] at h
    simp [FProb.eval_uniform,Nat.card_eq_fintype_card]
    have i0 : (0 : ℝ) < Fintype.card I := by positivity
    have j0 : (0 : ℝ) < Fintype.card J := by positivity
    field_simp
    linarith
  unfold ravg rexpect
  let A := heval (HDist.measure (HDist.unif I)) (fun i => g (u i))
  have v : ρ * (A - g j) =ₐ[G.v] A - g j := by
    conv_rhs => rw [← one_mul (A - g j)]
    exact dense.mul (.refl _) (by trop only [dense]) (by unfold A; rtrop only [a,r j])
  unfold A at v
  rtrop only [a,b,e,v]

/-- An internal embedding with full share in residue preserves averages. -/
theorem ravg_sample (l : Legal f) : ravg (fun i => f (u i)) = ravg f := by
  apply le_antisymm (sample_le u inj dense l)
  have v := sample_le u inj dense (f:=fun j => 0 - f j) (by legal)
  rwa [ravg_sub (I:=I) (by legal) (by legal),ravg_sub (I:=J) (by legal) l,
    ravg_const,ravg_const,sub_le_sub_iff_left] at v

end OAI.NumberTheory.RankCircuits.NSA
