module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split.Bend.Bend
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Census
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Swivel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Mag

/-!
# Split determinant test

Apply the census and weight specialization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split

open Nat (Primes)
open Common Brand Patch Length Function
open scoped PowerSeries.WithPiTopology

namespace Bend

variable {p : Primes}
local notation "R" => ℤ_[p]

/-! ## One-dimensional deposit to shortfall -/

variable {U : Finset Primes} {ρ : RepMat Γ Unit ℤ_[p]} {y : Γ → ℤ_[p]} {h : ℤ_[p]}

open Filter
open Fintype (linearCombination)

theorem scalar (hp : p ∈ U)
    (dep : Deposited U ρ (strip p y) h) (unit : IsUnit h)
    (M : CRep R (GalS ℚ U)) [IsModuleTopology R M] [Module.Finite R M] (e : M ≃ₗ[R] R)
    (actM : ∀ g x, e (M.ρ (GalS.proj ℚ U g) x) = ρ g () () * e x) :
    ∃ y' : M.Pr, (∀ g, e (y'.val (GalS.proj ℚ U g)) = y g) ∧
      (y' ≠ 0 → M.PrOK ∧ alog p (M.Pr ⧸ Submodule.span R {y'}) = M.shortfall) := by
  obtain ⟨D,m,c⟩ := dep.backed
  let model (_ : Unit) := m
  let u := (e.trans (LinearEquiv.funUnique Unit R R).symm).trans
    (LinearEquiv.funUnique Unit R _).symm
  have hu (g x j) : u (M.ρ (GalS.proj ℚ U g) x) j = act (ρ g) (u x j) := by
    ext
    simp [u, actM, act_eq, Matrix.mulVec, dotProduct]
  obtain ⟨F,hF⟩ := swivel M u model hu
  let G := F.trans (LinearEquiv.funUnique _ _ _)
  let v : D.space R := ⟨uncurry (strip p y 0),(m.rel _).mpr (dep.rel _)⟩
  let vs : Fin 1 → D.space R := fun _ => v
  let y' := G.symm v
  refine ⟨y',fun g => ?_,fun hy => ?_⟩
  · change u _ () () = v.val (g,())
    rw [← hF]
    change (G (G.symm v)).val _ = _
    rw [G.apply_symm_apply]
  have inj : Injective (linearCombination R vs) :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp
      (linearIndependent_unique_iff.mpr ((map_ne_zero_iff _ G.symm.injective).mp hy))
  change D.Credit (fun j => (vs j).val) h at c
  have size : D.Size (Fintype.card (Fin 1)) := by simpa using m.size
  have ok := (ok_swivel M model u hu).mpr (fun _ => by
    simpa using ((Screen.credit_li c size).mp inj).1)
  have deficit : M.shortfall = alog p (D.Defect R) := by
    simpa only [Fintype.sum_unique] using shortfall M model u hu hp ok
  refine ⟨ok,?_⟩
  have cost := credit_alog p D size c inj
  change idx (linearCombination R vs) = _ at cost
  rw [← idx_lc_post vs G.symm, idx_lc,
    show Set.range (⇑G.symm ∘ vs) = {y'} from
      (show Set.range (fun _ : Fin 1 => y') = {y'} from Set.range_const),
    valuation_unit _ _ (unit.map _)] at cost
  have hn : Module.length R (M.Pr ⧸ Submodule.span R {y'}) ≠ ⊤ :=
    cost.symm ▸ _root_.ENat.natCast_ne_top _
  have := (finite_length_z ..).mpr hn
  rw [deficit, ← _root_.ENat.natCast_inj, ← length_alog, cost, zero_add]

/-! ## Weight specialization -/

theorem weight_unit
    (hp : p.val ≠ 2)
    (X : Branch p → Γ → Unit → Λ p)
    (eu : ∀ i, Euler (S p (tint i)) (rep p (tint i)) i (X i))
    (count : Primed (fun i g => PowerSeries.constantCoeff (X i g ())))
    (i : Branch p) (k : ℤ) :
    ∃ h, Deposited (S p (tint i)) (dressed p i (weight p k))
      (strip p (fun g => weight p k (X i g ()))) h ∧ IsUnit h := by
  choose u hu using fun i => specializes hp i (eu i)
  have aug := (census count).prime (by simp)
    (h := fun j => PowerSeries.constantCoeff (u j))
    (fun j => hu j _ (PowerSeries.WithPiTopology.continuous_constantCoeff _)) i
  have h := PowerSeries.isUnit_iff_constantCoeff.mpr aug.1
  exact ⟨_,hu i _ (continuous_weight p k),h.map _⟩

theorem at_weight
    (hp : p.val ≠ 2)
    (X : Branch p → Γ → Unit → Λ p)
    (eu : ∀ i, Euler (S p (tint i)) (rep p (tint i)) i (X i))
    (count : Primed (fun i g => PowerSeries.constantCoeff (X i g ())))
    (d : Bool) (t : ℕ) (ht : tint (-(t : Branch p)) = d)
    (hy : y = fun g => weight p (-t) (X (-t) g ()))
    (M : CRep R (GalS ℚ (S p d))) [IsModuleTopology R M] [Module.Finite R M] (e : M ≃ₗ[R] R)
    (actM : ∀ g x, e (M.ρ (GalS.proj ℚ (S p d) g) x) =
      (cyc ℚ p g ^ (1 - (t : ℤ))).val * (χ d g : R) * e x) :
    ∃ w' : M.Pr, (∀ g, e (w'.val (GalS.proj ℚ (S p d) g)) = y g) ∧
      (w' ≠ 0 → M.PrOK ∧ alog p (M.Pr ⧸ Submodule.span R {w'}) = M.shortfall) := by
  subst d y
  obtain ⟨_,dep,unit⟩ := weight_unit hp X eu count (-t) (-t)
  exact scalar (mem_S ..) dep unit M e (fun g x => by rw [actM, weight_entry p t _ rfl])

end Bend

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Split
