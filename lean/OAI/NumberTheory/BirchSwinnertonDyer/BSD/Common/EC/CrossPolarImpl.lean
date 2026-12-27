module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LinearPair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Polarization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.BiPrimitive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EllDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CurveDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PuncturedImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Genus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DualViaQuotient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PolarizationIsogeny
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FinOrder
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.ElementaryTorsion

/-!
# Polarization by a degree-one bundle

The degree-one argument was originally part of the proof of `EC.polar_impl`,
which now uses this result. The polarization step also adapts the proof of
`AV.exists_phi_polarization_impl`.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open CategoryTheory BSD.Common LineBundle

variable {K : Type} [Field K]

public theorem exists_cross_pairing_impl [CharZero K] (E : EC K)
    (L : LineBundle E.space) (d : L.degree = 1) :
    ∃ P : Biext E.toGS E.toGS, P.line.cl = E.crossCls L.cl ∧
      IsIso P.linear ∧ AV.IsPolarization P.linear ∧
      Nonempty ((E.poincare.diagonal P.linear).Iso (L * L.pull (-𝟙 E.toGS).space)) := by
  obtain ⟨P,q⟩ := AV.exists_cross L
  have t := P.linear_isAdjoint
  have e := t.diagonal.trans q.diagonal
  have ample := AV.ample_symmetrization (ample_of_degree_pos (L := L) (by omega))
  have pol : AV.IsPolarization P.linear :=
    ⟨t.trans (q.symmetric.trans t.flip), ample.of_cl_eq e.symm⟩
  refine ⟨P,q,?_,pol,LineBundle.cl_eq.mp e⟩
  have := pol.isIsogeny.etale
  have h := pol.isIsogeny.finiteIsogeny .charZero .charZero
  have hh := E.dual.toGS.integral_of_smooth_conn
  have hE := E.toGS.integral_of_smooth_conn
  let i := algebraMap K (AlgebraicClosure K)
  rw [h.isIso_iff, ← h.card_ker_eq i]
  let A := E.toAV.bc i
  have : A.space.IsCurve := inferInstanceAs (E.space.bc i).IsCurve
  have d' : (L.bc i).degree = 1 := (degree_bc _ _).trans d
  have z (y : (GS.ker P.linear).pt i) : y.val = 0 := by
    have k := t.clPt_id y.val
    rw [y.property, map_zero] at k
    have stab := sub_eq_zero.mp (((q.bc i).pointClass y.val).symm.trans k.symm)
    exact A.stabilizer_degree_one d' y.val (LineBundle.cl_eq.mp stab.symm).some
  have : Subsingleton ((GS.ker P.linear).pt i) :=
    ⟨fun y y' => Subtype.ext ((z y).trans (z y').symm)⟩
  exact Nat.card_unique

public theorem origin_class_impl (E : EC K) :
    ∃ (L : LineBundle E.space) (s : L.Section), s ≠ 0 ∧ s.app (0 : E.pts K) = 0 ∧
      L.degree = 1 ∧
      ∀ (M : LineBundle E.space) (t : M.Section), t ≠ 0 → t.app (0 : E.pts K) = 0 →
        M.degree = 1 → M.cl = L.cl := by
  let x : E.space.pts K := (0 : E.pts K)
  exact ⟨pointLine x, pointSection x, pointSection_ne_zero x,
    Section.one_le_order_iff.mp (pointSection_order x).ge, pointLine_degree x,
    fun _ _ hs h d => cl_eq.mpr (iso_pointLine hs h d)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
