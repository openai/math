module

public import OAI.NumberTheory.Langlands.BlochKato.Rect
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Arrival
import OAI.NumberTheory.Langlands.Port.PortMap

/-!
# Joint rectangle identity for the margin

For the active FF-wire slots and landed register cuts. Complements
`World.gauge_rect`.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open ArithmeticIntersections Packet Mark

namespace Stock

variable {R : Arith} (s : Stock R) (hs : s.spindle.toShaft.Valid 1) (P : Pack)

include hs in
theorem rank_pack : (s.spindle.X P.size).rank = P.size :=
  (hs.node P.size_pos.le).rank.trans (one_mul _)

/-- Spindle bundle of a pack, presented as a row. -/
@[instance_reducible, expose] noncomputable def packRow
    (hs : s.spindle.toShaft.Valid 1) (P : Pack) : Row R.B :=
  (s.spindle.X P.size).row (by rw [s.rank_pack hs P]; exact P.size_pos)

end Stock

namespace World

open Arith

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)
  [HaveMarker]
  (ha : W.Aligned) (hs : s.spindle.toShaft.Valid 1)
  (P : Pack) {A : Lab finiteKit} (p : Mark.Place A)
  [E.R.Ambient] [Port.Observe] [E.R.IsDense]
  [LMS.CompletionTheory.{0}] [LMS.JTheory.{0}]
  {v : E.R.Place} {w : W.mega.S.Place} (src : Specialization v) (tgt : Specialization w)
  [src.Good] [tgt.Good] (h : W.mega.m.place v = w)

include ha

theorem margin_rect (key : Key) (z : v.system (s.regs.row A)) {ι : Sort*}
    (a : ι → Profile (C.A k)) (y : ι → (s.regs.bundle A).Cut) :
    let D := s.packRow hs P
    let U := s.regs.row A
    let z' : v.system (D * U) := (Port.inr D.obj U.obj).sys v z
    let X : (D * U).bdl.Cut := ⨆ i, (s.spindle.slot P.size (C.F k) (a i)).tensor (y i)
    P.size * W.mega.margin tgt
      ((W.marker.land p).sys w (A := W.mega.m.bundleR.row U)
        (B := W.mega.hub.row W.mega.quality.pos) (W.mega.m.loc h z))
      (Cut.place (.single key)
        (⨆ i, W.stage.slot P (.single 0 ((a i).pull (C.label k))) ⊓ W.marker.putCut p (y i))) =
      src.returnJ (D * U) z' X - Ranked.rk z * Ranked.rk X := by
  intro D U z' X
  let j : Port U.obj (D * U).obj := .inr D.obj U.obj
  let t := W.plate hs P p
  have hl : (j.map W.mega.m.bundleT).trans t.land = W.marker.land p := t.right
  have hdim : (D * U).dim = P.size := by
    rw [Row.dim_mul, show U.dim = 1 from s.regs.rank_bundle A, mul_one]
    exact s.rank_pack hs P
  have hz : Ranked.rk z' = Ranked.rk z := j.rk_sys v z
  erw [← t.slot_iSup ha a y, ← hl,
    Port.sys_trans (B := W.mega.m.bundleR.row (D * U)), j.sys_map W.mega.m h z,
    W.mega.margin_arrival src tgt h (A := D * U) (X := X) t.land (t.rep_put X) key z',
    hz, hdim, mul_div_cancel₀ _ P.size_pos.ne']

end World

end OAI.NumberTheory.Langlands.BlochKato
