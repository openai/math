module

public import OAI.NumberTheory.Langlands.BlochKato.Section.RRAPI
public import OAI.NumberTheory.Langlands.GridAPI

/-!
# Reserve surplus on section lattices

The strengthening from the scalar RR inequality on intervals to the
full proximal surplus inequality, used for Paper 9 X7 and SR19.
We allow any allocation of interval reserves satisfying the two scalar
laws (basic example: interval χ).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

namespace Fam

open scoped NNReal

variable {D : DivSys} {F : Fam D}

namespace Model

variable (M : F.Model)

/-- Degree pair at a model. -/
def pair := (M.axis false).pairWith (M.axis true)

/-- Degree pair on an interval. -/
def cellPair {x y : F.Generic} (h : x ≤ y) :=
  ((M.axis false).slice' h).pairWith ((M.axis true).slice' h)

/-- Input reserve meeting scalar RR on every regular interval. -/
structure Reserve (c : F.Generic → F.Generic → ℝ) : Prop where
  split {x y z} (h : F.Cell x y) (k : F.Cell y z) :
    c x z ≤ c x y + c y z
  center {x y} (h : F.Cell x y)
      {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) (s : ℝ) :
    4 * (a : ℝ) * (b : ℝ) * c x y +
      2 * s * ((a : ℝ) * M.chargesOn x y false - (b : ℝ) * M.chargesOn x y true) -
      s ^ 2 * (rk y - rk x) ≤ ((M.mix a b).sliceEnergy h.le).toReal

end Model

class ReserveAPI : Prop where
  whole {D : DivSys} {F : Fam D} [F.Sound] {M : F.Model}
    {c} (hc : M.Reserve c) :
    M.pair.HasReserve (c ⊥ ⊤)
  cell {D : DivSys} {F : Fam D} [F.Sound] {M : F.Model}
    {c} (hc : M.Reserve c) {x y} (h : F.Cell x y) :
    (M.cellPair h.le).HasReserve (c x y)

variable [F.Sound] [RRAPI]

theorem Model.reserve_chi {M : F.Model} (hm : M.FiniteChi) :
    M.Reserve (fun x y => (M.chiOn x y).toReal) where
  split {x y z} h k := by
    have e {x y} (h : F.Cell x y) : ((M.chiOn x y).toReal : EReal) = M.chiOn x y :=
      EReal.coe_toReal (F.rr.chiOn_ne_top _ h) (F.rr.chiOn_finite hm h)
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, e h, e k, e (h.trans k)]
    exact F.rr.chiOn_subadd _ h k
  center h _ _ ha hb s := F.rr.center hm h ha hb s

theorem Model.hasReserve_chi [ReserveAPI] {M : F.Model} (hm : M.FiniteChi) :
    M.pair.HasReserve M.chi.toReal :=
  ReserveAPI.whole (Model.reserve_chi hm)

variable [Degree.EnergyAPI.{0}]

theorem Model.axis_l2 (M : F.Model) (i) : (M.axis i).hn.L2 :=
  (F.rr.axis_regular M i F.rr.regular_top).hn_l2

theorem Model.mix_l2 (M : F.Model) {a b} (ha : 0 < a) (hb : 0 < b) :
    (M.mix a b).hn.L2 :=
  ((F.rr.mix_regular M ha hb _).mpr F.rr.regular_top).hn_l2

theorem Cell.axis_l2 {x y} (h : F.Cell x y) (M : F.Model) (i) :
    ((M.axis i).slice' h.le).hn.L2 :=
  (F.rr.axis_regular M i h.left).hn_slice (F.rr.axis_regular M i h.right) _

theorem Cell.mix_l2 {x y} (h : F.Cell x y) (M : F.Model) {a b} (ha : 0 < a) (hb : 0 < b) :
    ((M.mix a b).slice' h.le).hn.L2 :=
  ((F.rr.mix_regular M ha hb _).mpr h.left).hn_slice ((F.rr.mix_regular M ha hb _).mpr h.right) _

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
