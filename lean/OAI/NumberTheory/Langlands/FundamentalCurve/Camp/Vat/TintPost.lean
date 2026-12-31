module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Blot
public import OAI.NumberTheory.Langlands.Answers
import OAI.NumberTheory.Langlands.FundamentalCurve.Point.TintGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.Gauge
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber
import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.LiftArrows
import OAI.NumberTheory.Langlands.FundamentalCurve.SlotsTheory

/-!
# Reading sent page arrows via kernels

Estimate for a full vat sent source. Width measured by arrow ranks of
the through probe.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat

open ArithmeticIntersections Arith WireClass
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G]
    {W : WireClass R} {U : R.wires.Sub} {l : t.Label G} {s : Sample P G}
    {w : ℝ} {b : Profile G} (v : Vat W U l s w b)
    {a c : W.book U}

local notation "Q" => W.quill U
local notation "S" => W.deck U

private theorem postage_epic : v.postage.Epic :=
  (v.camp.lamp.slots.eval_epic v.camp.lamp.est.ambient v.ok.right v.broad _).seq
    (v.camp.lamp.valid.inc_zero_isIso w b).iso.inv_epic

private theorem postage_image :
    W.showCut U ((W.board U v.slab).map v.cell v.postage).ker = l.kernel w b := by
  rw [← Bundle.fiber_ker, postage, (IsoA.inv_monic _).ker_seq]
  have : BasedFibers := ⟨fun m => m.fiber_sub, fun m => m.sub_sat⟩
  exact v.camp.lamp.slots.realize_evalFiber v.camp.lamp.est.ambient
    v.camp.lamp.est.packet v.ok.right v.nn _

local notation "F" => Quill.U (Q)
local notation "A" a:arg => W.board U (Quill.P (Q) a)

local notation "Y" x:arg => HStage.through (S) (S) l s x 0 b

private noncomputable def thread (f : Mor a c) :
    Mor (W.board U (v.ink.L a)).obj ((A c).obj ⊗ₒ (W.board U v.slab).obj) :=
  v.label a ≫ₐ (Q).F.map ((Q).P.map f) ▷ₐ _

variable [IntervalAPI] [TotalKit R]

private theorem read_thread (f : Mor a c) (ep : (v.send a).Epic) (x : W.space U) :
    t.mult * rkArrow (Y x) ((F).map f) = x.arrow (v.thread f ≫ₐ _ ◁ₐ v.postage) := by
  have sew : v.thread f ≫ₐ _ ◁ₐ v.postage =
      v.send a ≫ₐ v.jet.c.map ((F).map f) ≫ₐ v.dip c := by
    erw [dip_nat, ← Mor.seq_assoc,send_dip]
    unfold thread submit
    erw [Mor.seq_assoc (v.label a), Mor.seq_assoc (v.label a), wr_seq_wl,wl_seq_wr]
  have mono := x.rep.monic_of_sat (v.dip_sat c)
  have full : rkArrow x (v.dip c) = x (v.jet.c ((F) c)) := by
    rw [← x.arrow_eq, ← x.rk_map_rep, (len _).rk_monic mono, x.len_rep]
  rw [sew, x.arrow_eq, x.read.rk_epic_seq ep, x.read.rk_seq_full _ full,
    ← x.read.rk_precomp v.jet.exactC.rightExact]
  rw [rkArrow,rkArrow,mul_sub,v.camp.lamp.width v.ok,v.camp.lamp.width v.ok]

theorem tint_le (f : Mor a c) (ep : (v.send a).Epic)
    {x y : W.space U} {u r : (t.T w).Cut}
    (ax : W.Answer U x (X := v.slab) u r) (ay : W.Answer U y (X := v.slab) u r) :
    t.mult * rkArrow (Y x) ((F).map f) ≤ t.mult * rkArrow (Y y) ((F).map f) +
      dist u (l.kernel w b) * (A c).rank := by
  have h := v.camp.toBody
  rw [v.read_thread f ep,v.read_thread f ep]
  have dd : dist (W.own U (X := v.slab) u) ((W.board U v.slab).map v.cell v.postage).ker =
      dist u (l.kernel w b) := by
    rw [← W.display U |>.dist_eq, h.show_own ax.has, v.postage_image]
  rw [← dd]
  exact x.arrow_le_of_echo y (A c) (h.neutral _)
    ((h.neutral _).of_iso (W.mergeBoard U _ _)) (h.neutral _)
    (v.thread f) _ v.postage_epic (ax.echo h) (ay.echo h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Camp.Vat
