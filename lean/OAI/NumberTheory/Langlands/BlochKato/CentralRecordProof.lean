module

import OAI.NumberTheory.Langlands.RootsBase
public import OAI.NumberTheory.Langlands.BlochKato.CentralRecord
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.ParamGood
import OAI.NumberTheory.Langlands.FRep.UnitaryCriterion

/-! # Recognizing the central row -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open GlobalLanglandsGroup GaloisReciprocity _root_.Filter

variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [PrimeDistribution K] [HasLoc K] [LocPlaced K] [Weak K] [LiftAPI K] [SatakeAPI K]

theorem centralRecord : CentralRecord K := by
  intro F _ _ e p _ ι X h w
  let P := centralParam K e ι X
  refine ⟨(P.dim_rep.trans (centralParam.dim K e ι h)), fun t => ?_, ?_⟩
  · apply (P.mem_ker_iff (t,1)).mpr
    rintro ⟨r,k⟩
    have t0 := centralParam.time K e h w
    simpa using (t0 (t*r) k).trans (t0 r k).symm
  have s := satake K e ι h
  have roots : ∀ᶠ v : FinPlace F in cofinite, ∀ z ∈ frobs K e v,
      P.roots z = (X.roots v.gFrob).map fun a => Real.sqrt v.q * ι a := by
    filter_upwards [s,P.eventually_goodAt] with v r g z hz
    have m := LocPlaced.aFrob_mem (K:=K) e v
    rw [g.roots_eq_of_slice hz m]
    change (aut K e ι X).roots (aFrob K e v)⁻¹ = (X.roots v.gFrob).map ι at r

    have t : HasTime.time (aFrob K e v)⁻¹ = -Real.log v.q := congrArg Neg.neg m.1
    unfold P centralParam
    rw [Param.roots_dual_eq,Param.roots_twist,r,t,Multiset.map_map,
      show Real.sqrt v.q = Real.exp (Real.log v.q / 2) by
        rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by exact_mod_cast v.q_pos)]; ring_nf]
    push_cast
    simp only [Function.comp_apply]
    ring_nf
  intro R
  constructor
  · intro i
    rw [i.roots]
    exact ⟨i.unitary.mpr (centralParam.unitary K e h w),roots⟩
  rintro ⟨u,rr⟩
  let Q := R.toParam u.isContinuous
  have b : P.dual.twist (1/2) = aut K e ι X := by simp [P,centralParam,neg_div]
  have c : Q.dual.twist (1/2) = aut K e ι X := by
    refine Satake.right_unique ?_ s
    filter_upwards [roots,rr,s] with v r r' t
    have m := LocPlaced.aFrob_mem (K:=K) e v
    have q : Q.roots (aFrob K e v) = P.roots (aFrob K e v) := by
      rw [r _ m,← r' _ m]
      unfold Q; rw [R.roots_toParam]
    rw [← t,← b]
    change Param.roots _ (aFrob K e v)⁻¹ = Param.roots _ (aFrob K e v)⁻¹
    rw [Param.roots_twist,Param.roots_twist,Param.roots_dual_eq,Param.roots_dual_eq,
      inv_inv,q]
  have eq : Q = P := by
    have := congrArg (fun A => (A.twist (-(1/2))).dual) (c.trans b.symm)
    simpa using this
  exact (P.rep_iso u.semisimple (by rw [← eq]; exact R.char_toParam _)).symm

end OAI.NumberTheory.Langlands.BlochKato
