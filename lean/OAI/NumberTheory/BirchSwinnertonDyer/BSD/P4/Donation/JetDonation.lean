module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Spec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.KummerCoeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GeoHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Primary.Stored
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Jet.Integral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.Periods.PeriodsBasis

/-!
# From the crystalline basis to the geometric Lie algebra

For a split semi-abelian and a Lie functional where division of
Tate vectors is known to be integral, the crystalline lattice
donates integral Lie vectors (at p > 2).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
open Common Hodge

open scoped TensorProduct

variable {p : Nat.Primes}

private lemma full_norm (hp : 2 < p.val) :
    ‖algebraMap _ (Jet p 2) (AInf.d p 1)‖ = 1 := by
  let x := algebraMap _ (Jet p 2) (AInf.d p 1)
  refine (Jet.norm_ainf_le ..).eq_or_lt.resolve_right fun h => ?_
  have h0 : (p : ℚ_[p]) ≠ 0 := NeZero.ne _
  have le : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
    obtain ⟨c,e⟩ := Jet.norm_mem x
    rw [e, Padic.norm_p]
    simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one c 0).mp
      (by rw [← e, zpow_zero]; exact h)
  obtain ⟨a,ha⟩ := (Jet.unitBall ((p : ℚ_[p])⁻¹ • x)).mp
    (by rwa [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr h0),mul_one])
  have t : AInf.xi p 0 ^ 2 ∣ AInf.d p 1 - p * a := by
    rw [← Jet.ainf_eq_zero,map_sub,map_mul,ha,map_natCast,sub_eq_zero]
    simpa [Algebra.smul_def] using (smul_inv_smul₀ h0 x).symm
  have b := map_dvd AInf.red t
  rw [map_sub,map_mul,map_natCast,CharP.cast_eq_zero,zero_mul,sub_zero,map_pow,
    ← valp_le_iff_dvd p] at b
  change Tilt.v ((AInf.red (AInf.xi p 0)).val ^ 2) ≤ Tilt.v _ at b
  rw [AddValuation.map_pow,AInf.valp_red_xi,AInf.valp_red_d,← WithTop.coe_nsmul,
    WithTop.coe_le_coe,zpow_one,zpow_zero] at b
  have : (2 : ℝ) < p := by exact_mod_cast hp
  norm_num at b
  rw [le_div_iff₀ (by linarith : 0 < (p : ℝ)-1)] at b
  linarith

private lemma integral_mul {x y : Jet p 2}
    (h : ‖Jet.θ x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hz : Jet.θ y = 0) : ‖x*y‖ ≤ 1 := by
  obtain ⟨z,hz',e⟩ := Jet.lift_small _ h
  have : (x-z)*y = 0 := by
    rw [← Ideal.mem_bot, ← Jet.tangentIdeal_sq, sq]
    exact Ideal.mul_mem_mul (show Jet.θ (x-z) = 0 by rw [map_sub,e,sub_self]) hz
  rw [sub_mul,sub_eq_zero] at this
  exact this.symm ▸ (norm_mul_le ..).trans
    (by simpa using mul_le_mul hz' hy (norm_nonneg _) zero_le_one)

private lemma match_sum {ι : Type} (x : ι → BDR p) (y : ι → Jet p 2)
    (h : ∀ i, MatchesJet (x i) (y i)) (s : Finset ι) :
    MatchesJet (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  choose z hx hy using h
  exact ⟨∑ i ∈ s, z i, by simp only [map_sum, hx], by simp only [map_sum, hy]⟩

private lemma read_integral (hp : 2 < p.val)
    (V : Primary) (hv : V.height = 1) (x : V.dR p) (s : V.Stored x)
    (q : Periods p (V.obj.localRep p).V →ₗ[BDR p] BDR p)
    (h : ∀ v : V.obj.ι → ℤ_[p], ∃ y, MatchesJet (q (Periods.pure p _ (fun i => v i)))
      (y : Jet p 2) ∧ ‖y‖ ≤ 1 ∧ Jet.θ y = 0)
    (r : ℚ_[p]) (hr : q x.val = algebraMap _ _ r) : ‖r‖ ≤ 1 := by
  let e (i : V.obj.ι) : V.obj.ι → ℤ_[p] := Pi.single i (1 : ℤ_[p])
  let b := Pi.basisFun ℚ_[p] V.obj.ι
  choose y hmatch hy hz using fun i => h (e i)
  unfold Primary.Stored at s
  rw [hv,pow_one] at s
  choose z eq le using s
  let t i := algebraMap _ (Jet p 2) (z i) * y i
  have ma : MatchesJet
      (algebraMap _ _ (AInf.d p 1) * algebraMap _ _ r) (∑ i, t i) := by
    rw [← hr]
    rw [← Periods.sum_coord b x.val]
    rw [map_sum,Finset.mul_sum]
    refine match_sum _ _ (fun i => ?_) _
    have cb : b.coord i = LinearMap.proj i := by ext; simp [b]
    have ce : b i = fun j => (e i j : ℚ_[p]) := by
      ext
      simp [b,e,Pi.single_apply,apply_ite]
    rw [map_smul,smul_eq_mul,← mul_assoc,cb,ce,← eq]
    exact (MatchesJet.algebraMap _).mul (hmatch i)
  have read : ∑ i, t i = r • algebraMap _ _ (AInf.d p 1) := by
    apply ma.unique
    rw [Algebra.smul_def,mul_comm]
    exact ⟨algebraMap _ _ r * algebraMap _ _ (AInf.d p 1), by
      rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply], by
      rw [map_mul,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]⟩
  have bound : ‖∑ i, t i‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
      (fun i _ => integral_mul ?_ (hy i) (hz i))
    rw [Jet.θ_algebraMap]
    exact le i
  rwa [read,norm_smul,full_norm hp,mul_one] at bound

def Small (Y : GS ℚ_[p]) [Y.IsSplitSemiAV] (l : Module.Dual ℚ_[p] Y.Lie) : Prop :=
  ∀ v : Y.Tp p,
    ‖Y.qTate (base p) l ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] v)‖ ≤ 1

theorem donate (hp : 2 < p.val) (Y : GS ℚ) [Y.IsSplitSemiAV]
    (l : Module.Dual ℚ_[p] (Y.LieOver ℚ_[p]))
    (hl : Small (Y.bc (algebraMap ℚ ℚ_[p])) l)
    (x : Y.primary.dR p) (s : Y.primary.Stored x) :
    ‖l (Y.cofLieChart p (Y.primary.tan p x))‖ ≤ 1 := by
  let Z := Y.bc (algebraMap ℚ ℚ_[p])
  let f := (Y.vpCofIsoAt p p).hom
  obtain ⟨q,hq,hjet⟩ := Z.hasDivision (base p) l
  refine read_integral hp Y.primary Y.height_primary x s
    (q.comp (Periods.map p f.hom)) ?_ _ ?_
  · intro v
    rw [LinearMap.comp_apply,Periods.map_pure]
    have e : f.hom (fun i => v i) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] (Y.tpCofIsoAt p p).hom v :=
      Y.vpCofIsoOver_coe p (L := ℚ_[p]) (ratPlace p).prolong v
    let w := f.hom (fun i => v i)
    refine ⟨_,hjet w,?_,Z.theta_qTate (base p) l w⟩
    change ‖Z.qTate (base p) l (f.hom (fun i => v i))‖ ≤ 1
    rw [e]
    exact hl ((Y.tpCofIsoAt p p).hom v)
  · refine (hq (DR.map (base p) f x)).trans ?_
    rw [← Tangent.map_mk]
    rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Donation
