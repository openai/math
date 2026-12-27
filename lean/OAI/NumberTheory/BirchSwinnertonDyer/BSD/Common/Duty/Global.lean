module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.Parameters
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.CFT.Character
public import OAI.NumberTheory.BirchSwinnertonDyer.ArtinCoind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Absolute
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ArtinRep.API

/-!
# Finite-place exponents and absolute conductors
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty

open LocalFld MeasureTheory WithZero CFT

variable {K : Type} [Field K] [NumberField K] [Places K]
  (A : ArtinRep K) (v : FPlace K)

private theorem pull :
    A.conductorExp v = ∫ r in Set.Ioi (-1 : ℝ),
      fee (A.pull v.loc.toMonoidHom) (localUpper v.Completion r) := by
  simp_rw [fee_map]
  rfl

public theorem natural : ∃ m : ℕ, A.conductorExp v = m := by
  simp_rw [pull]
  refine (absolute _ ?_).nat (fun _ ↦ fee_nonneg ..)
  exact A.openKer.preimage v.loc.continuous

public theorem exponent (d : A.dim = 1) (m : GChar K) (e : m.χ.ker = A.ρ.ker)
    (r : Ray K) (h : ∀ x, r.atV (.finite v) x = 1 ↔ x ∈ m.N (.finite v)) :
    A.conductorExp v = r.exponent v := by
  let t := m.atV (.finite v)
  let c : Br.Char v.Completion := ⟨t.χ, t.small⟩
  have hs (x : v.Completionˣ) : r.atV (.finite v) x = 1 ↔ c.symbol x = 0 :=
    (h x).trans (c.symbol_zero x).symm
  obtain ⟨n,hn⟩ := cut c
  have hk : (A.pull v.loc.toMonoidHom).ρ.ker = c.hom.ker :=
    congrArg (Subgroup.comap v.loc.toMonoidHom) e.symm
  rw [pull, hn.integral _ d hk, Nat.cast_inj]
  have cmp k : r.exponent v ≤ k ↔ n ≤ k := by
    rw [← r.kills_iff, Ray.Kills, hn.ray]
    refine forall_congr' fun x ↦ imp_congr (U_finite _ _) (imp_congr ?_ (hs x))
    rw [← norm_pow, ← val_le_val, ← Units.val_pow_eq_pow_val, val_eq_exp_neg_ord]
    rw [← DVR.ord, DVR.ord_pow, DVR.ord_pi, mul_one]
  exact le_antisymm ((cmp _).mp le_rfl) ((cmp _).mpr le_rfl)

public theorem line_logConductor (d : A.dim = 1) (m : GChar K) (e : m.χ.ker = A.ρ.ker)
    (r : Ray K) (h : ∀ v x, r.atV (.finite v) x = 1 ↔ x ∈ m.N (.finite v)) :
    r.logConductor = (A.coind ℚ).logConductor := by
  rw [A.logConductor_coind, d, Nat.cast_one, one_mul, Ray.logConductor, ArtinRep.logConductor]
  simp_rw [fun v ↦ exponent A v d m e r (h v), mul_comm (Real.log _)]
  rw [tsum_eq_finsum]
  exact r.unr_tail.mono fun v hv ↦ show _ * _ = 0 by rw [(r.exp_zero v).mpr hv, Nat.cast_zero, zero_mul]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Duty
