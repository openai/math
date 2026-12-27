module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Bounded
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Neron.Impl.PadicLogImpl

/-!
# Properties of the p-adic logarithm
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open scoped Analytic
open CategoryTheory Filter Function Topology

variable {F : Type} [NontriviallyNormedField F] [LocalFld F]

namespace GS

variable (G : GS F) [G.IsSemiAV]

theorem isPadicLog : G.IsPadicLog G.padicLog := by
  exact Neron.Impl.isPadicLog G

theorem continuous_padicLog : Continuous G.padicLog := by
  exact Neron.Impl.continuous_padicLog G

theorem isOpenMap_padicLog : IsOpenMap G.padicLog := by
  exact Neron.Impl.isOpenMap_padicLog G

theorem finite_ker_padicLog : Finite G.padicLog.ker := by
  exact Neron.Impl.finite_ker_padicLog G

attribute [instance] finite_ker_padicLog

theorem padicLog_boundedBaseChange {L : Type} [NontriviallyNormedField L] [LocalFld L]
    (f : F →+* L) (hf : Continuous f) (x : G.bounded) :
    (G.bc f).padicLog (G.boundedBaseChange f hf x) = G.lieBaseChange f (G.padicLog x) := by
  exact Neron.Impl.padicLog_boundedBaseChange G f hf x

variable {G}

theorem NatHom.padicLog_bounded {H : GS F} [H.IsSemiAV] (u : G ⟶ H) (x : G.bounded) :
    H.padicLog (u.bounded x) = u.lie (G.padicLog x) := by
  exact Neron.Impl.padicLog_bounded u x

variable (G)

theorem eventually_exists_padicLog (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1) (z : G.Lie) :
    ∀ᶠ n : ℕ in atTop, ∃ x : G.bounded, G.padicLog x = p.val ^ n • z := by
  have h : Tendsto (fun n : ℕ => p.val ^ n • z) atTop (𝓝 0) := by
    simpa only [zero_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).smul_const z
  have hm : 0 ∈ Set.range G.padicLog := ⟨0,map_zero _⟩
  exact h (G.isOpenMap_padicLog.isOpen_range.mem_nhds hm)

theorem padicLog_eq_zero (x : G.bounded) :
    G.padicLog x = 0 ↔ IsOfFinAddOrder x := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  constructor
  · intro hx
    let k : G.padicLog.ker := ⟨x,hx⟩
    obtain ⟨n,hn,hk⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite k)
    exact ⟨n,hn,congrArg Subtype.val hk⟩
  · rintro ⟨n,hn,hx⟩
    have : (n : F) • G.padicLog x = 0 := by
      rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, hx, map_zero]
    exact (smul_eq_zero.mp this).resolve_left (by exact_mod_cast hn.ne')

theorem torsion_le_bounded : AddCommGroup.torsion (G.pts F) ≤ G.bounded := by
  intro x hx
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
  obtain ⟨n,hn,hx⟩ := hx
  exact G.mem_bounded_of_nsmul_mem n hn.ne' x (by rw [hx]; exact zero_mem _)

theorem finite_local_torsion : Finite (AddCommGroup.torsion (G.pts F)) := by
  refine Finite.of_injective
    (fun x => (⟨⟨x.val,G.torsion_le_bounded x.2⟩,?_⟩ : G.padicLog.ker))
    (fun _ _ h => Subtype.ext (congrArg (fun k => k.val.val) h))
  rw [AddMonoidHom.mem_ker, padicLog_eq_zero, isOfFinAddOrder_iff_nsmul_eq_zero]
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp ((AddCommGroup.mem_torsion _).mp x.2)
  exact ⟨n,hn,Subtype.ext h⟩

instance : Finite (AddCommGroup.torsion G.bounded) := by
  have : AddCommGroup.torsion G.bounded = G.padicLog.ker := by
    ext x
    rw [AddCommGroup.mem_torsion, AddMonoidHom.mem_ker, padicLog_eq_zero]
  rw [this]; infer_instance

end GS

namespace GroupModel

variable {G : GS F} [G.IsSemiAV] (M : GroupModel (LocalInt F) G)
  [M.scheme.IsSmooth] [M.scheme.Separated] [IsIso M.generic]

/-- In a smooth model every bounded point has some nonzero multiple from the
formal subgroup at level n. -/
theorem exists_nsmul_in_formal (p : Nat.Primes) (hp : ‖(p.val : F)‖ < 1)
    (n : ℕ) (x : G.bounded) :
    ∃ (k : ℕ) (_ : k ≠ 0) (y : M.scheme.pts (LocalInt F)),
      M.scheme.reducePow p n y = 0 ∧ M.points y = k • x.val := by
  exact Neron.Impl.exists_nsmul_in_formal M p hp n x

end GroupModel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
