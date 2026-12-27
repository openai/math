module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.Inertia
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ClosureNorm

/-!
# Normalized valuation bridge for conjugate twisted values
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
open Common Polynomial

theorem nonempty_padicAlgCl (p : Nat.Primes) : Nonempty (ℂ →+* PadicAlgCl p) :=
  ⟨(exists_equivComplex ℚ_[p]).some.symm.toRingHom⟩

private theorem conjugate (p : Nat.Primes) {n : ℕ} (hn : ∃ a, n = p.val ^ a)
    {z w : PadicAlgCl p} (hz : IsPrimitiveRoot z n) (hw : IsPrimitiveRoot w n) :
    ∃ σ : GalAbs ℚ_[p], σ z = w := by
  rcases hn with ⟨_ | k, rfl⟩
  · rw [pow_zero, IsPrimitiveRoot.one_right_iff] at hz hw
    exact ⟨1, hz.trans hw.symm⟩
  obtain ⟨i, hi, hi', rfl⟩ := hz.isPrimitiveRoot_iff.mp hw
  have h := index_localInertia_cycMod ℚ_[p] p.val k
  rw [Module.finrank_self, Nat.dvd_one, Subgroup.index_eq_one] at h
  obtain ⟨σ, -, hσ⟩ := h.ge (Subgroup.mem_top (x := ZMod.unitOfCoprime i hi'))
  exact ⟨σ, by rw [cycMod_spec _ hz.pow_eq_one, hσ, ZMod.coe_unitOfCoprime,
    ZMod.val_natCast_of_lt hi]⟩

theorem norm_pow_totient (p : Nat.Primes) {n : ℕ} (hn : ∃ a, n = p.val ^ a)
    {V : ℚ} {θ : ℂ → ℂ} (h : ∃ f : Polynomial ℚ, ∀ z : ℂ, IsPrimitiveRoot z n → aeval z f = θ z)
    (hv : ∏ z ∈ primitiveRoots n ℂ, θ z = V)
    (ι : ℂ →+* PadicAlgCl p) {z : ℂ} (hz : IsPrimitiveRoot z n) :
    ‖ι (θ z)‖ ^ n.totient = ‖(V : ℚ_[p])‖ := by
  have : NeZero n := by rcases hn with ⟨a, rfl⟩; infer_instance
  rw [← norm_algebraMap' (PadicAlgCl p) (V : ℚ_[p]), map_ratCast, ← map_ratCast ι, ← hv, map_prod,
    norm_prod, ← hz.card_primitiveRoots, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun w hw => ?_
  replace hw := isPrimitiveRoot_of_mem_primitiveRoots hw
  obtain ⟨σ, hσ⟩ := conjugate p hn (hz.map_of_injective ι.injective) (hw.map_of_injective ι.injective)
  obtain ⟨f, hf⟩ := h
  have e (i) : aeval (ι i) f = ι (aeval i f) := aeval_algHom_apply ι.toRatAlgHom _ _
  have e' : aeval (σ (ι z)) f = σ (aeval (ι z) f) :=
    aeval_algHom_apply σ.toAlgHom.toRingHom.toRatAlgHom _ _
  rw [← hf z hz, ← hf w hw, ← e z, ← e w, ← hσ, e']
  exact (norm_algHom σ.toAlgHom _).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8
