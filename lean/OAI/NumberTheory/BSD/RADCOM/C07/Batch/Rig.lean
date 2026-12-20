module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Movement
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Frame
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Spec
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Mul

/-!
# Mechanics of the trial pencils

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI]

theorem field_bun (L : Arena T W P) (D : Finset Draw) : (L.fieldPen D).Bun :=
  fun U _ => (W.isRF ((L.fieldRF D).obj U)).bundle_S _ _

theorem bench_bun (k : Kit T W P) (L : Arena T W P) (D : Finset Draw) : (k.bench L D).Bun :=
  fun U _ => (W.isRF ((k.benchRF L D).obj U)).bundle_S _ _

theorem ex_red {F : Pen T W.C} (hf : F.Ex) (hb : F.Bun) (v : W.Place) (d : ℝ) :
    (F.red v d).Ex :=
  tens_ex.mpr (hf.tensR_of_flat_tgt (fun _ hu => (hb hu).flat) _)

namespace Active
variable (h : k.Active L D)
include h

theorem frame : k.Frame L D := FrameLaw.get h

theorem room : VMark.Room .E L.v.y (legs D) := ⟨h.plays.apart, color_leg⟩

theorem vertical_mem : L.A ∈ (L.v.vertical L.B L.w).dom :=
  h.frame.vertical.mem h.dp.toPD

theorem scan_mem : scan D ∈ (W.marker T (legs D)).dom :=
  (W.marker_pd T _).mem (scan_dp D).toPD

theorem field_mem : L.fieldPt D ∈ (L.fieldPen D).dom :=
  tail_self h.plays.field_dp

theorem vertical_obj {A : HMat ℕ} (ha : A.DP L.v.y) :
    (L.v.vertical L.B L.w).obj A = L.v.q.S A L.B L.w :=
  congrArg (W.vertex P (.slot L.B L.w)).ob (h.ready.obj ha)

theorem field_obj : (L.fieldPen D).obj (L.fieldPt D) = L.slot * litSeat T W D :=
  (h.frame.joint.obj h.vertical_mem h.scan_mem).trans (by rw [h.vertical_obj h.dp]; rfl)

theorem pin_mem : pinBase D ∈ (k.testPen D).dom := k.pinBase_mem h.compat

theorem bench_mem : L.anchor D ∈ (k.bench L D).dom :=
  h.frame.product.mem h.field_mem h.pin_mem

theorem spin_bundle : W.Bundle (spin W D) := (h.compat.spin_neutral W).bundle

theorem rig_bun : (k.rig L D).Bun :=
  fun _ hu => (bench_bun k L D hu).mul h.spin_bundle

theorem rig_mem : L.anchor D ∈ (k.rig L D).dom := h.bench_mem

theorem rig_obj : (k.rig L D).obj (L.anchor D) = k.host L D := by
  change (k.bench L D).obj (_ + _) * _ = _
  rw [h.frame.product.obj h.field_mem h.pin_mem, h.field_obj, mul_assoc, mul_assoc]
  rfl

theorem rig_supp : (k.rig L D).supp = allAxes L.v.y D := by
  change (k.bench L D).supp = _
  rw [h.frame.product.supp, k.test_supp h.compat]
  rfl

theorem rig_fine : (k.rig L D).Fine :=
  ⟨h.frame.bench.toEx.tensR h.spin_bundle.flat, h.frame.bench.toLinear.tensR _, ⟨_,h.rig_mem⟩⟩

theorem rig_ex : (k.rig L D).Ex := h.rig_fine.toEx

theorem gen_ex : (k.rig L D).gen.Ex := h.rig_ex.pushT _

theorem red_ex (v : W.Place) (d : ℝ) : ((k.rig L D).red v d).Ex :=
  ex_red h.rig_ex h.rig_bun _ _

variable {p : Probe}

theorem spinGear_on (hp : p ∈ probes D) : (spinGear W D p).On (spin W D) :=
  h.compat.spinGear_on W ((Probe.mem _).mp hp)

theorem turn_valid (hp : p ∈ probes D) : (k.turn L D p).Valid (k.rig L D) where
  step := p.step
  on := by rw [h.rig_supp]; exact h.plays.probe_on hp
  pencil := p.pencil
  gear _ := (h.spinGear_on hp).before _
  square _ _ _ := (h.spinGear_on hp).square_before ((k.bench L D).map_on ..)

theorem turns : Turns (k.rig L D) (probes D) (k.turn L D) where
  valid _ := h.turn_valid
  comm hp hq ne _ _ := (h.compat.spinGear_pair W ((Probe.mem _).mp hp) ((Probe.mem _).mp hq) ne).before
    _ (h.spinGear_on hp) (h.spinGear_on hq)

theorem reserve_mem : (3/4 : ℚ) • L.anchor D ∈ (k.rig L D).dom := by
  rw [Arena.anchor, batchBase, smul_add]
  exact h.frame.product.mem (tail_reserve h.plays.field_dp) (k.test_diag h.compat (by norm_num))

theorem paid_mem {J} (s : J ⊆ probes D) :
    L.anchor D ∈ paid (k.rig L D) J (k.turn L D) := by
  apply h.rig_ex.upper h.reserve_mem (HMat.Width.sub _ (h.turns.sub s).fee_width)
  · exact h.plays.reserve.trans (sub_le_sub_left
      (Finset.sum_le_sum_of_subset_of_nonneg s (fun q _ _ => q.step.nonneg)) _)
  · rw [h.rig_supp]; exact h.plays.base_dp.width

theorem sub_mem (hp : p ∈ probes D) :
    L.anchor D - p.d ∈ (k.rig L D).dom := by
  have := h.paid_mem (Finset.singleton_subset_iff.mpr hp)
  change L.anchor D - fee {p} (k.turn L D) ∈ (k.rig L D).dom at this
  rw [fee, Finset.sum_singleton] at this
  exact this

theorem plus_le (hp : p ∈ probes D) :
    k.plus L D p ≤ (k.ghost L D).full := by
  change _ ≤ (W.η.ob (k.host L D)).full
  rw [← h.rig_obj]
  change _ ≤ ((k.rig L D).gen.obj (L.anchor D)).full
  rw [← ((h.turn_valid hp).gen.row_on h.rig_mem).src]
  exact Arr.ker_le_full _

end Active

theorem cone_le (k : Kit T W P) (L : Arena T W P) (D : Finset Draw) (a : Ask) :
    k.cone L D a ≤ (k.ghost L D).full := by
  have h : (L.net D).event L.B (batchPair D) a.cone ≤ (L.net D).hi :=
    csInf_le (OrderBot.bddBelow _) (Set.mem_insert _ _)
  rw [cone, k.ghost_full, ← sup_eq_right, ← Cut.sup_mul_cut, sup_eq_right.mpr h]

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Trials.Draw.yProbe_mem {t : Draw} (ht : t ∈ D) (i s) :
    t.yProbe i s ∈ probes D :=
  (Probe.mem _).mpr ht

lemma _root_.OAI.NumberTheory.BSD.RADCOM.Trials.Draw.zProbe_mem {t : Draw} (ht : t ∈ D) (i) :
    t.zProbe i ∈ probes D :=
  (Probe.mem _).mpr ht

theorem Active.fire_le (h : k.Active L D) (a : Ask) (i s) :
    k.fire L D a i s ≤ (k.ghost L D).full := by
  by_cases ha : a.Live L.B D
  · rw [k.fire_live L D ha]
    exact sup_le (sup_le (k.cone_le ..) (h.plus_le (Draw.yProbe_mem ha.mem i s)))
      (h.plus_le (Draw.zProbe_mem ha.mem i))
  · exact (k.fire_dead L D ha i s).le

end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
