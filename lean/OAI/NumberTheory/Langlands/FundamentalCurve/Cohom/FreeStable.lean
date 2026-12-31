module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.RR.RRTail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Radix
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.CategoryTheory.Langlands.Arrow.Snake

/-!
# Monomial free description at a semistable input; short Koszul on torsion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation
open ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {c : Cohom i t}
  {p q : Nat.Primes}

/-- In particular applies to torsion (`zero1_torsion`). -/
theorem Koszul.short (h : c.Koszul p q)
    {u v w z} (hv : u ≤ v) (hw : u ≤ w) (hz : u + z = v + w)
    (X) (hx : IsZeroA (c.H1 u X)) :
    ShortExactA (bip.lift ((c.rad0 p u v).app X) ((c.rad0 q u w).app X))
      (bip.desc ((c.rad0 q v z).app X) (-((c.rad0 p w z).app X))) := by
  obtain ⟨e,m⟩ := h.rad0 hv hw hz X
  refine ⟨m,e,?_⟩
  have epi := (ker_map_δ (h hv hw hz X)).epic_iff.mpr (hx.eq_to _)
  simp only [Cohom.rad0,AT.post_app, ← ker.map_neg, ← ker.bipIso_desc]
  exact (IsoA.inv_epic _).seq epi

/-- Assume semistable at slope -u, phrased directly via χ.
Both cohomologies vanish at u. The displayed decomposition
(one harmless sign on one summand) gives the free-module description
by the same recursion as for the unit. -/
theorem RR.free [Coherent R] (hr : c.RR) (h : c.Koszul p q)
    (X) (u) (hx : R.chi u X = 0) (hs : ∀ Y : Sb X, R.chi u Y.obj ≤ 0) :
    (∀ v ≤ u, IsZeroA (c.H0 v X)) ∧ IsZeroA (c.H1 u X) ∧
      (∀ v w z, u ≤ v → u ≤ w → u + z = v + w →
        (bip.desc ((c.rad0 q v z).app X) (-((c.rad0 p w z).app X))).IsIso) := by
  have van (v) (hv : v ≤ u) : IsZeroA (c.H0 v X) := by
    apply (faithful H).eq_zero.mp
    rw [hr.length0, ENNReal.ofReal_eq_zero]
    exact (R.capacity_monotone X hv).trans (R.capacity_le hs)
  have z : IsZeroA (c.H1 u X) := by
    apply (faithful H).eq_zero.mp
    rw [hr.length1, hx, sub_zero, ENNReal.ofReal_eq_zero]
    exact R.capacity_le hs
  refine ⟨van,z,fun v w Z hv hw hz => ?_⟩
  have e := h.short hv hw hz X z
  exact (e.exact.monic_iff.mpr ((van u le_rfl).eq_from _)).isIso e.epic

end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
