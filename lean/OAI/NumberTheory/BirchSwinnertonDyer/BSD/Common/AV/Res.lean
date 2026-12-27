module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FPlace.Fiber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.ResPeriodImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.ResTamImpl


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable {K : Type} [Field K] [NumberField K] [Places K] (A : AV K)

theorem period_res : (A.res ℚ).period = A.period := by
  exact Neron.Impl.period_res A

theorem tamagawa_res (v : FPlace ℚ) :
    (A.res ℚ).tamagawa v =
    ∏ w : {w : FPlace K // w.below ℚ = v}, A.tamagawa w := by
  exact Neron.Impl.tamagawa_res A v

open Function

private lemma finprod_fiber {α β M : Type} [CommMonoid M] (f : α → β)
    [∀ b, Fintype {a // f a = b}] (g : α → M) (h : (mulSupport g).Finite) :
    ∏ᶠ a, g a = ∏ᶠ b, ∏ a : {a // f a = b}, g a := by
  let s := (h.image f).toFinset
  have hs (a) (ha : g a ≠ 1) : f a ∈ s := Set.Finite.mem_toFinset _ |>.mpr ⟨a,ha,rfl⟩
  rw [←finprod_comp_equiv (Equiv.sigmaFiberEquiv f),
    finprod_eq_prod_of_mulSupport_subset _ (s := s.sigma (fun _ => Finset.univ)) ?_,
    Finset.prod_sigma, finprod_eq_prod_of_mulSupport_subset _ (s := s) ?_]
  · rfl
  · intro b hb
    by_contra hnb
    apply hb
    refine Finset.prod_eq_one (fun a _ => ?_)
    by_contra ha
    exact hnb (a.prop ▸ hs a ha)
  · rintro ⟨_,a,rfl⟩ ha
    exact Finset.mem_sigma.mpr ⟨hs _ ha, Finset.mem_univ _⟩

theorem finprod_tamagawa_res :
    ∏ᶠ v, (A.res ℚ).tamagawa v = ∏ᶠ w, A.tamagawa w := by
  simp_rw [A.tamagawa_res]
  exact (finprod_fiber (FPlace.below ℚ) _ A.finite_mulSupport_tamagawa).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV
