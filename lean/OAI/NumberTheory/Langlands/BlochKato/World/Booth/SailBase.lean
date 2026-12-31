module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailManifest
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailWide
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.SailTrim
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.CupSalt

/-!
# First voucher: no vertical cups
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "A" => W.stage.slots
local notation "J" => Chart G Early

namespace Sail

variable {b : W.Booth T} {i : Bool} {S : b.Sail i}
  {P Q : Chart (C.G k) Early}

open PairProbe _root_.Filter _root_.Topology

variable {ι : Type} [Fintype ι]

variable [W.slots.DetectionLaws] [W.stage.slots.DetectionLaws]
  [W.stage.slots.ArrowLaws]

theorem measured [b.F.Sound] [AxisAPI] (law : Motif.Law W.stage 0) (p : S.Ok P) :
    Measures (see i S.model) S.drift S.aim (S.fee P - P.width * S.drift) := by
  apply Measures.of_inner
  filter_upwards [S.outward_ok] with Q q
  rw [run_fee law p q, Chart.width_chart, sub_add_cancel]
  refine ((expand law q).mono_left (Motif.outward_wide _ S.near)).congr' ?_
  filter_upwards [outward_above q] with R r
  have e := r.bill.cost
  rw [Chart.width_chart, Chart.width_chart, Chart.dawn, Chart.reindex_chart] at e
  exact congrArg (· - R.size * S.aim) e.symm

namespace Manifest

variable [b.F.Sound] [BasicAPI] [AxisAPI] [RRAPI] [OrdinaryAPI] [Scope.RoomAPI]
  [Fintype T.Bad] (h : Heat W.Ext) (mtr : (b.cart h).Meter)
variable {x : Cloth (C.G k) W.Ext ι} {Y : Trayful b.F (!i)}
  (sM : S.Manifest x Y)

include sM mtr

theorem base (law : Motif.Law W.stage 0) (p : S.Ok P) :
    Y.weight = S.H.weight ∧
    x.bill (b.cart h) (post 0 Y.notes) = T.score.Q S.l.mean +
      (P.width - S.aim) * S.drift - S.fee P := by
  have u := sM.course h mtr (b.emptyTray i)
    (L := S.model) (fun M => (and_iff_left_of_imp fun g p => by
      rw [emptyTray_model]; exact g.trans (inf_le_left.trans (S.l.le_free ..))).symm)
  simp only [emptyTray_notes, emptyTray_weight, add_zero] at u
  obtain ⟨e,g⟩ := u.unique (measured law p)
  rw [e] at g
  exact ⟨add_left_cancel e,by linarith only [g]⟩

theorem sail_course (law : Motif.Law W.stage 0) (Z : Trayful b.F i) {L}
    (glb : ∀ M, M ≤ L ↔ M ≤ S.model ∧ ∀ p, M ≤ (Z p).model) :
    Measures (see i L) (S.drift + Z.weight) S.aim
      (T.score.Q S.l.mean - x.bill (b.cart h) (post Z.notes Y.notes) -
        (S.drift + Z.weight) * S.aim) := by
  obtain ⟨_,p⟩ := S.outward_ok.exists
  simpa only [(sM.base h mtr law p).1] using sM.course h mtr Z glb

end Manifest
end Sail
end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
