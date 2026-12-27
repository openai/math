module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LieBaseImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.PadicLogImpl

/-!
# Limit interpretation of p-adic logarithm along multiplication by p
See also `Jet`, `PadicLog`.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open scoped Analytic
open Filter Topology

namespace Neron.Limit

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] [CharZero F]

public lemma of_formal {G : GS F} (M : GroupModel (LocalInt F) G)
    (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1)
    (z : M.scheme.Lie) (y : M.scheme.pts (LocalInt F)) (h : M.scheme.IsFormalLog p 2 y z) :
    Tendsto (fun n : ℕ => p.val^n • M.points y) atTop (𝓝 0) ∧
      ∀ (c : G.space.AffChart) (hc : c.contains (0 : G.pt (.id F))) (s : c.S),
        Tendsto (fun n : ℕ => ((p.val:F)^ (2+n))⁻¹ *
          (c.coord s (p.val^n • M.points y) - c.coord s (0 : G.pt (.id F))))
          atTop (𝓝 (c.dlie hc s (M.lie z))) := by
  have hw := GS.hasJet_formal M p hp le_rfl z y h
  refine ⟨hw.tendsto,fun c hc s => ?_⟩
  have hp0 : (p.val:F) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have ha := (hw.coord c hc s).const_mul (((p.val:F)^2)⁻¹)
  rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow, inv_mul_cancel_left₀ (pow_ne_zero _ hp0)] at ha
  exact ha.congr fun n => by rw [pow_add, mul_inv, mul_assoc]

end Neron.Limit

public lemma GS.isJetLog_padicLog {F : Type} [NontriviallyNormedField F] [LocalFld F]
    (G : GS F) [G.IsSemiAV] : G.IsJetLog G.padicLog := by
  exact Neron.Impl.isJetLog G

/-- After a uniform integer multiple, the logarithm gives first-order asymptotics
of the sequence of iterated multiplications by p, in any coordinate about zero.
The integer multiple in general handles an open subgroup. -/
public theorem GS.exists_tendsto_padicLog {F : Type}
    [NontriviallyNormedField F] [LocalFld F] (G : GS F) [G.IsSemiAV]
    (p : Nat.Primes) (hp : ‖(p.val:F)‖ < 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : G.bounded,
      Tendsto (fun n : ℕ => p.val^n • m • x.val) atTop (𝓝 0) ∧
      ∀ (c : G.space.AffChart) (h : c.contains (0 : G.pt (.id F))) (s : c.S),
        Tendsto (fun n : ℕ => ((p.val:F)^n)⁻¹ *
          (c.coord s (p.val^n • m • x.val) - c.coord s (0 : G.pt (.id F))))
          atTop (𝓝 (m • c.dlie h s (G.padicLog x))) := by
  obtain ⟨m,hm,h⟩ := G.isJetLog_padicLog p hp
  refine ⟨m,hm,fun x => ⟨(h x).tendsto, fun c hc s => ?_⟩⟩
  rw [← map_nsmul]
  exact (h x).coord c hc s

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
