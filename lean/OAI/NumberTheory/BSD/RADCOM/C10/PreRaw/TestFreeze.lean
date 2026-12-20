module
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.WholeFreeze
public import OAI.NumberTheory.BSD.RADCOM.C10.PreRaw.Cell
import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor
import OAI.NumberTheory.BSD.RADCOM.Pressure.Sliced

/-!
# Cylindrical pressure for vertical tests

Apply the interval transfer theorem to the slot whole, and use mix
of presentations to identify the relative pressures.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Engine
open Sheet Diag OAI.NumberTheory.HeckeWeil.AR C11 Word Cfg
open scoped Quaternion

set_option linter.unusedSectionVars false

variable [UPTheory] [Pack.Theory.{1}] [Coh.ChartTheory]
namespace Letter
variable {E : Engine} (L : Letter E)
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable [Nonempty I] [Nonempty J] [Nonempty K]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
open Transfer

variable [IntervalTheorems]
variable (e : J ⊕ K ≃ I)

/-- Joint column. -/
abbrev joint (A : (L.W J).Col) (B : (L.W K).Col) :=
  (L.X.wordBox e).box A B

variable {n : Type} [Fintype n]

namespace Frame
variable {L}

theorem test_P {p : L.P I} {A} (h : L.Frame p A)
    {Y} (hY : 0 ≤ Y) (q : Pens n E.D.G.Cut) (t) :
    (L.testD A Y).P q t =
      (L.wt p.y Y).PBetween p.s.lo p.s.hi (q.map p.s.pull) t := by
  have s : (L.wt p.y Y).Sliced _ _ := h.test_slice Y
  have z := h.on.slice.loss_map_pull bot_le q
  rw [Slice.pull_bot,Pens.loss_bot] at z
  rw [s.P_pull (L.wt_weak _ hY).feasible,Deg.PBetween,Deg.score,Deg.pObj,z,sub_zero,
    neg_mul,sub_neg_eq_add]

variable {p : L.P J} {q : L.P K} {A B}
variable (h : L.Frame p A) (k : L.Frame q B)

include h k

private theorem pull {u} (hu : (L.vd A).Reg u) :
    (p.mix q (L.split e)).s.pull (u * B.total.full) =
      strip (L.peel e p.y q.y) p.s.hi q.s.lo q.s.hi (p.s.pull u) := by
  have iso := (L.wholeFreeze e p.y q.y (le_refl 0)).iso
  rw [← k.on.obj]
  change (((p.s*q.s).postHost (L.peel e p.y q.y).inv).pull _) = _
  rw [Slice.pull_postHost,iso.map_inv,
    h.on.slice.pull_mul k.on.slice (h.reg.mp hu).1 le_rfl, k.on.slice.pull_full,
    h.on.slice.lo_mul k.on.slice, ← sup_assoc,
    sup_eq_left.mpr (mul_le_mul_left (p.s.lo_le_pull _) _)]
  rfl

private theorem freeze {Y : HMat (J × L.σ)} (hY : 0 ≤ Y) {v : Pens n E.D.G.Cut}
    (nn : v.Nonneg) (hv : ∀ i, (L.vd A).Reg (v.tgt i)) (t) :
    (L.testD (L.joint e A B) (Y.pull (L.left e))).P (v.map (· * B.total.full)) t =
      (L.testD A Y).P v t * B.total.rk := by
  let f := L.peel e p.y q.y
  let s := strip f p.s.hi q.s.lo q.s.hi
  let r := p.mix q (L.split e)
  have ends := h.on.toGood.ends_mix k.on.toGood (L.split e)
  have lo : r.s.lo = s p.s.lo := congrArg Ends.lo ends
  have hi : r.s.hi = f.comap (p.s.hi * q.s.hi) := congrArg Ends.hi ends
  have pens : (v.map (· * B.total.full)).map r.s.pull = (v.map p.s.pull).map s :=
    Pens.ext rfl (funext fun i => h.pull e k (hv i))
  have mix : L.Frame r (L.joint e A B) := h.mix k e
  rw [mix.test_P (HMat.pull_nonneg hY _), h.test_P hY, pens, lo, hi,
    ← k.on.obj, k.on.slice.rk_obj]
  exact IntervalTheorems.freezesInside (L.wholeFreeze e p.y q.y hY)
    p.s.lo_le_hi q.s.lo_le_hi h.live.lo h.live.hi k.live.lo k.live.hi
    (nn.map p.s.pull) (fun i => (h.reg.mp (hv i)).2)
    (fun _ => ⟨p.s.lo_le_pull _,p.s.pull_le_hi _⟩) t

end Frame

theorem test_freeze (A : (L.W J).Col) (B : (L.W K).Col) {Y : HMat (J × L.σ)}
    (hY : 0 ≤ Y) {v : Pens n E.D.G.Cut}
    (nn : v.Nonneg) (hv : ∀ i, (L.vd A).Reg (v.tgt i)) (t) :
    (L.testD (L.joint e A B) (Y.pull (L.left e))).P (v.map (· * B.total.full)) t =
      (L.testD A Y).P v t * B.total.rk :=
  (L.frame A).freeze e (L.frame B) hY nn hv t

end Letter
end OAI.NumberTheory.BSD.RADCOM.C10.Engine
