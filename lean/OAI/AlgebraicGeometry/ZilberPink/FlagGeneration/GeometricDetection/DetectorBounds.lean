module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DetectorData
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.UniformCost
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Estimates

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection

/-!
# Uniform bounds for detector data
-/

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.NumberTheory.Transcendence.Groups (FI)
open Transport HodgeMetric Availability Period Nonstandard

variable [Tangent.Current]

open GrowthBounds

omit [Tangent.Current] in
private lemma rat_abs {d : ℕ} {q : ℚ} (h : HeightBound.withinBound .two d q) : |q| ≤ d := by
  calc
    _ = |(q.num:ℚ)| / q.den := by rw [← abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℚ) ≤ _),← abs_div,Rat.num_div_den]
    _ ≤ |(q.num:ℚ)| := div_le_self (abs_nonneg _) (by exact_mod_cast q.den_pos)
    _ ≤ _ := by
      have e : |q.num| ≤ (d : ℤ) := by simpa using Int.ofNat_le.mpr (show q.num.natAbs ≤ d from h.1)
      exact_mod_cast e

theorem bounded_detectors [HodgeMetric.Rules] (X : SystemData) (hx : X.X.Good) [Nonempty X.X.n]
    (gw : DetectorFamily X.X.V) :
    ∃ (t : GrowthTerm) (k : ℕ), ∀ m, BoundedFamily X m (t.eval m) k := by
  obtain ⟨E,fd,ι,dec,fin,B,G,b,j,u,t,n,W,c,p,cp,one,hf,econ,pb,hp⟩ := gw
  obtain ⟨bill,boundedDetector⟩ := archive X.X hx j G u t p cp one hf econ hp
  let pins := ({0} ∪ (B.poly.support : Set _).image B.poly.coeff) ∪ Set.range G.center
  have : Finite pins := Set.finite_coe_iff.mpr
    (((Set.finite_singleton _).union (B.poly.support.finite_toSet.image _)).union
      (Set.finite_range _))
  let i := IntermediateField.inclusion (show E ≤ _ from j.le)
  obtain ⟨l,hl⟩ := finite_program_depth X.X hx
    (fun z : pins => algebraMap X.X.H.E X.X.H.A (i z.val))
  let k := max l (max (Fintype.card ι) G.cost)
  refine ⟨bill,k,?_⟩
  intro m s
  let d := bill.eval m
  let f := boundedDetector m
  obtain ⟨K,kd,q,_,ex,lam⟩ := f.cuspEstimate
  obtain ⟨g,e,h⟩ := lam (j.lift s)
  let Y : HodgeEstimate (n m).α := ⟨E,ι,B,G,b,W m,c m,g,e,K,q,region X.X j⟩
  let w : DetectorData X Y := ⟨j,p m,u,t⟩
  refine ⟨n m,Y,w,f,h,⟨f.finds.good,ex,h.adapts,h.allowance,kd,f.weight,f.ell⟩,rfl,
    (le_max_left ..).trans (le_max_right ..),
    ⟨f.finds.good.vine f.finds.gen, cp,
      ((le_max_right ..).trans (le_max_right ..)).trans (le_max_right ..),
      f.rank.trans (le_max_left ..), f.ell.trans (le_max_left ..),?_⟩,?_⟩
  · intro loop hl i j
    exact (rat_abs ((f.loops loop hl).1 i j)).trans
      (by exact_mod_cast le_max_left d k)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ : ∃ x ∈ pins, (x:ℂ) = z := by
      rcases hz with ⟨a,rfl⟩ | ⟨a,rfl⟩
      · refine ⟨B.poly.coeff a, Or.inl ?_,rfl⟩
        by_cases ha : B.poly.coeff a = 0
        · left; exact ha
        · right; exact ⟨a,MvPolynomial.mem_support_iff.mpr ha,rfl⟩
      · exact ⟨_,Or.inr ⟨a,rfl⟩,rfl⟩
    exact ⟨_,mono_stage (le_max_left ..) (hl ⟨x,hx⟩),
      (X.X.H.loc s).commutes _⟩
