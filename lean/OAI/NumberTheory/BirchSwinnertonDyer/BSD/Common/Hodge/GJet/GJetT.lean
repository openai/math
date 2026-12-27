module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet

def t (p : Nat.Primes) (τ : ℕ) : GJet p τ :=
  ContinuousMap.const _ (algebraMap _ _ (BDRPlus.t p))

variable (p : Nat.Primes) (τ : ℕ)

lemma t_apply (g) : t p τ g = algebraMap _ _ (BDRPlus.t p) := rfl

lemma res_t [NeZero τ] : res p τ (t p τ) = 0 := by
  ext
  rw [res_apply, t_apply, Jet.θ_algebraMap, ContinuousMap.zero_apply, ← Jet.t_dvd_iff]

lemma trunc_t {m} (h : m ≤ τ) :
    trunc h (t p τ) = t p m := by
  ext
  rw [trunc_apply, t_apply, t_apply, AlgHom.commutes]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.GJet
