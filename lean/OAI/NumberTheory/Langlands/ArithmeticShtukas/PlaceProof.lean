module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.BranchData
public import OAI.NumberTheory.Langlands.Absorption
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.PlacementAPI.Placement
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Stabilizer
import OAI.NumberTheory.Langlands.Displacement
import OAI.NumberTheory.Langlands.PointRestrict
import OAI.NumberTheory.Langlands.PrimeLie

/-! Every good placement can use a donor. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open Algebra.Langlands

open FundamentalCurve Tower

variable [HaveStabCompat] {B : Base} [B.Valid]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
  [HasContact T.K] [ArtinContact T.K]
variable {F : Type} [Field F] [NumberField F]
  [B.R.Grouping] [B.R.GroupingEval]

open Multiplicative SatakeEq _root_.Filter

variable {T} in
private lemma adjusted (g : Config F) (v : FinPlace F) (d : Donor T.K)
    (he : v.p = d.p) (h : d.p ∉ g.S₀) (hv : d.ω.anchor.place g.ι = v)
    (z : ZF T.K g.ι) (hz : ZF.subtype T.K g.ι z ∈ d.ω.stab)
    (ht : z.1.toAdd = Real.log v.q) :
    ∃ y : ZF T.K g.ι, ZF.subtype T.K g.ι y = d.F ^ (g.cyclesAt d g.σ₀) ∧ y.1 = z.1 := by
  have tf (k : ℕ) : (d.F ^ k).1.toAdd = k * d.P := by simp [d.time,Donor.P]
  obtain ⟨y,hy⟩ : ∃ y, ZF.subtype T.K g.ι y = d.F ^ (g.cyclesAt d g.σ₀) := by
    rw [← g.perm_σ₀_iff, ← zpow_natCast, g.perm_zpow_iff]
  refine ⟨_,hy,toAdd.injective (le_antisymm ?_ ?_)⟩
  · have tt : (d.F ^ v.resDeg).1.toAdd = z.1.toAdd := by
      rw [tf,ht,v.q_eq,he,Nat.cast_pow,Real.log_pow]
      rfl
    have inv := d.ω.stab.mul_mem (d.ω.stab.pow_mem d.mem v.resDeg) (d.ω.stab.inv_mem hz)
    obtain ⟨k,hk⟩ : ∃ k, d.F ^ v.resDeg * (ZF.subtype T.K g.ι z)⁻¹ = (1,k) :=
      ⟨_,Prod.ext (mul_inv_eq_one.mpr (toAdd.injective tt)) rfl⟩
    have hp := inertia_fixed T g h d.ω k (hk ▸ inv)
    rw [← hk,map_mul,map_inv,mul_inv_eq_one] at hp
    have perm : g.perm (d.F ^ v.resDeg) g.σ₀ = g.σ₀ :=
      (show g.perm (d.F ^ v.resDeg) = g.perm (ZF.subtype T.K g.ι z) from congrArg (algPerm F) hp) ▸
        ((g.perm_σ₀_iff _).mpr ⟨z,rfl⟩)
    rw [← zpow_natCast,g.perm_zpow_iff,Int.natCast_dvd_natCast] at perm
    change (ZF.subtype T.K g.ι y).1.toAdd ≤ _
    rw [hy, ← tt,tf,tf]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_dvd v.resDeg_pos perm) d.P_pos.le
  · rw [ht]
    apply ((Place.finite v).isGLB_period).1
    rw [← hv]
    refine ⟨(d.ω.anchor.place_times ..).mpr ⟨y, ?_,rfl⟩, ?_⟩
    · change ZF.subtype T.K g.ι y ∈ d.ω.anchor.D.toSubgroup
      rw [hy, ← d.ω.stab_anchor]
      exact d.ω.stab.pow_mem d.mem _
    · change 0 < (ZF.subtype T.K g.ι y).1.toAdd
      rw [hy,tf]
      exact mul_pos (by exact_mod_cast g.cyclesAt_pos _ _) d.P_pos

theorem placementAPI [Absorption T.K] [PrimeDistribution T.K] : PlacementAPI T where
  lifts {F} _ _ g P S := by
    rw [hasLifts_motion]
    refine .of_forall fun q => ?_
    have r : Tendsto (fun v : FinPlace F => v.p) cofinite cofinite :=
      .cofinite_of_finite_preimage_singleton (FinPlace.finite_over _)
    have ns (A : Finset Nat.Primes) : ∀ᶠ v : FinPlace F in cofinite, v.p ∉ A :=
      r.eventually (eventually_cofinite.mpr (A.finite_toSet.subset fun _ h => not_not.mp h))
    filter_upwards [ns S, ns g.S₀, (FinPlace.ratEquiv.symm.injective.tendsto_cofinite.comp
      r).eventually (eventually_goodPrime_ker q.proj)] with v hs h good z frob
    obtain ⟨time,x,hx,hz⟩ := frob
    have rat : x.rational = FinPlace.ratEquiv.symm v.p := by
      rw [← x.restrict_rational g.ι,hx,Place.restrict_finite,v.restrict_rat]
    obtain ⟨ω,rfl⟩ := MotionEval.anchored rat
    let d := ω.donor
    obtain ⟨y,hy,ty⟩ := adjusted g v d rfl h hx z (by
      rw [d.ω.stab_anchor]
      exact hz) time
    refine ⟨y,Prod.ext ty ?_,d,hs,h,hy,?_⟩
    · change q.proj y.2.val = q.proj z.2.val
      refine good.eq rat (t := z.1) ?_ hz
      rw [← ty]
      change ZF.subtype T.K g.ι y ∈ d.ω.anchor.D.toSubgroup
      rw [hy,← d.ω.stab_anchor]
      exact d.ω.stab.pow_mem d.mem _
    · have e := (ω.anchor.place_restrict g.incl g.square).trans hx
      change (ω.anchor.place g.split.base).restrict _ = _ at e
      rw [ω.anchor_sector,Place.restrict_finite] at e
      exact Place.finite.inj e.symm

end OAI.NumberTheory.Langlands.ArithmeticShtukas
