module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Loom.Estimate
import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Shot.ShotGap

/-!
# Pass to limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

namespace Loom

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} {k : Film i t}
    {d : Anchor}

omit [Serre.Available.{0}] in
private theorem present (k : Film i t) (Y : R.C) :
    ∃ (X : H) (S T : Sb (i X)) (g : Mor S.obj Y), T ≤ S ∧ g.Epic ∧ S.incl.push g.ker = T := by
  obtain ⟨X,Z,m,p,hm,hp⟩ := k.dense Y
  let e := hm.iso m.range.incl_monic m.range.range_incl.symm
  let g := e.inv ≫ₐ p
  exact ⟨X,m.range,_,g,(Mor.push_le_range _ _).trans m.range.range_incl.le,
    e.inv_epic.seq hp,rfl⟩

variable [R.Coherent] [k.Ready] (L : k.Loom d)
    (Y : R.C) {r : ℝ}

theorem kernel_bound
    (h : Tendsto (fun n => R.capacity (L.start n) Y) atTop (𝓝 r)) :
    (length H).sb (L.diff.app Y).ker ≤ ENNReal.ofReal r := by
  obtain ⟨X,S,T,g,le,ep,e⟩ := present k Y
  rw [kernel_length _ L.exact L.C.c.exact _ ep e]
  have h₁ := h.add (L.spill_zero T)
  rw [add_zero] at h₁
  refine (L.latch_veil S T).gap (L.veil T) h₁ ?_
  filter_upwards [L.kernel_estimate e] with n hn
  erw [inf_eq_right.mpr (L.latch_leading le n)]
  exact hn


theorem cokernel_bound
    (h : Tendsto (fun n => R.capacity (L.start n) Y - R.chi (L.start n) Y)
      atTop (𝓝 r)) :
    length H (L.diff.app Y).range.quot ≤ ENNReal.ofReal r := by
  obtain ⟨X,S,T,g,le,ep,e⟩ := present k Y
  rw [cokernel_length _ L.exact L.C.c.exact _ ep e]
  have h₁ := ((h.add (L.spill_zero T)).add (L.bias_zero T)).sub (L.bias_zero S)
  rw [add_zero,add_zero,sub_zero] at h₁
  refine (L.C.c.veil S).gap (L.plug_veil S T) h₁ ?_
  filter_upwards [L.cokernel_estimate e ep] with n hn
  change _ - (len H).sb (L.C.val S n ⊓ _) ≤ _
  rw [inf_eq_right.mpr (L.fill_le le n)]
  exact hn
end Loom
end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
