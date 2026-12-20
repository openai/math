module
public import OAI.NumberTheory.EllipticRank.FQ.Mill
public import OAI.NumberTheory.EllipticRank.FQ.Good
public import OAI.NumberTheory.EllipticRank.FQ.Bounded

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ.Mill
open OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable {z : Input} (m : Mill z)
variable {a b : z.Reg} {x : z.Ore a} {f : z.Map a b}

/-- Fee upper bounds on all good worlds (through negligible error)
give an exact rank upper bound, by Oracle evaluation.
See also `le_dim_image` (lower). -/
theorem dim_image_le (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → z.feeMap x f w ≤ₐ[z.G.v] c.val) :
    ((m.ingot x).image f).dim ≤ c := by
  have hh := z.eval_le Oracle.master (z.feeMap_bounded x f) h
  rtrop only [hh,m.fee_ingot hx f]

theorem le_dim_image (hx : z.Fine x) {c : z.G.R}
    (h : ∀ w, z.Good w → c.val ≤ₐ[z.G.v] z.feeMap x f w) :
    c ≤ ((m.ingot x).image f).dim := by
  have hh := z.le_eval Oracle.master (z.feeMap_bounded x f) h
  rtrop only [hh,m.fee_ingot hx f]

end OAI.NumberTheory.EllipticRank.FQ.Mill
