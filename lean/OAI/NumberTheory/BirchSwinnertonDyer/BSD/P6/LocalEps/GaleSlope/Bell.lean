module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Ripple
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.PG
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Gauge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope.Leaves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Signs

/-!
# Slope theorem for elliptic local systems
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope

open Common Common.Hodge
open Module Filter Topology
variable {p : Nat.Primes}


open _root_.CategoryTheory CategoryTheory
open scoped BSD.ModuleTop

section sign
variable (S : Slope p) (χ : Gp p →ₜ* ℤ) (ℓ : Nat.Primes)

private theorem sign_trace (g : Gp p) : (signLine p χ ℓ).ρ.character g = χ g := by
  change LinearMap.trace _ _ ((χ g : ℚ_[ℓ]) • (1 : End ℚ_[ℓ] ℚ_[ℓ])) = _
  rw [map_smul]
  simp

private theorem reed_tax (n : ℤ) (hn : 0 < n) :
    Positive (reed χ n) ∧ S.s (reed χ n) = tax (signLine p χ ℓ).ρ ∧
      MeasureTheory.IntegrableOn (notch (signLine p χ ℓ).ρ) (Set.Ioi (-1)) := by
  have h := signLine_finite p χ p
  have hp := (artin_twist h n hn).1
  refine ⟨hp, slope_tax S hp ((Eligible.artin h).twist n) _ ?_ ?_⟩
  · exact (continuous_subtype_val.tendsto (1 : localInertia ℚ_[p])).eventually
      (signLine_finite p χ ℓ)
  · intro g
    refine ⟨χ g, ?_⟩
    rw [smoke_twist, smoke_artin h, ← Representation.character,
      sign_trace, sign_trace, map_intCast, Rat.cast_intCast, Rat.cast_intCast]
    exact ⟨rfl,rfl⟩

end sign


theorem slope_ellKit (S : Slope p)
    (A : ∀ ℓ : Nat.Primes, CRep ℚ_[ℓ] (Gp p))
    [∀ ℓ : Nat.Primes, Module.Finite ℚ_[ℓ] (A ℓ)]
    [∀ ℓ : Nat.Primes, IsModuleTopology ℚ_[ℓ] (A ℓ)]
    (hk : EllKit p A)
    (n : ℤ) (hn : 0 < n)
    (hp : Positive ((A p).tateTwist p n))
    (du : ((A p).tateTwist p n).tateDual p ≅ (A p).tateTwist p (-n))
    (ℓ : Nat.Primes) (hne : ℓ ≠ p) :
    S.s ((A p).tateTwist p n) = tax (A ℓ).ρ := by
  rcases hk.cases with hg | ⟨χ, ht⟩
  · refine (slope_tax S hp ((Eligible.pg (hk.dim p) hg).twist n)
      (A ℓ).ρ (hg.smooth ℓ hne) ?_).1
    intro g
    rw [smoke_twist]
    obtain ⟨a,h₁,h₂,-⟩ := hg.trace (WeilP.inertia p g)
    exact ⟨a,h₁,h₂ ℓ hne⟩
  · obtain ⟨i,f,hi,he,hf,-⟩ := ht.seq p
    obtain ⟨hl,l,t⟩ := reed_tax S χ ℓ (1+n) (by omega)
    obtain ⟨hr,r,-⟩ := reed_tax S χ ℓ n hn
    have h := toric_slope χ n _ i f ht.dim hi he hf du S hp hl hr
    rw [l, r] at h
    rw [toric_tax χ ℓ A hne (hk.dim ℓ) ht t]
    linear_combination h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.GaleSlope
