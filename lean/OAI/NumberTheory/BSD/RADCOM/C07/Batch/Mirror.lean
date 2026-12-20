module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Rig
import OAI.NumberTheory.BSD.RADCOM.Pencil.MapAdd

/-!
# Reflection of mixed arrows

The row kernel testing a mixed step is a meet of two kernels whose
arrows come from pure steps. `Kit.Active.mirror_relation`:
reduce any equality (additive relation) between reflected arrows on
two different batches to the corresponding pure maps.

Used for fusion (batch vs singleton) and vertical naturality.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Arr

namespace Probe
variable (p : Probe)

/-- Leg-width increment incurred in a reflected step. -/
def dl := if p.vert then 0 else p.fd

/-- Leg section. -/
def leg (T : Tower) (s : T.A) : T.A := if p.vert then 1 else s

end Probe

variable {T : Tower} {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P]

namespace Arena
variable (L : Arena T W P) (p : Probe)

def lift := if p.vert then L.raised p.t else L.slot

def liftArr (s : T.A) := if p.vert then L.marker p.t s else L.slot.id

end Arena

set_option linter.unusedSectionVars false

namespace Kit

/-- Literal endpoint. -/
abbrev legOut (T : Tower) (W : Coh) [W.Coords] (D : Finset Draw) (p : Probe) :=
  W.horiz T.E (scan D + p.dl)

variable (k : Kit T W P)

/-- Test endpoint. -/
abbrev pinOut (D : Finset Draw) (p : Probe) :=
  (k.testPen D).obj (pinBase D + p.gd)

/-- External endpoint. -/
def out (D : Finset Draw) (p : Probe) :=
  legOut T W D p * (k.pinOut D p * spin W D)

abbrev lifted (L : Arena T W P) (D : Finset Draw) (p : Probe) :=
  L.lift p * k.out D p

section
variable [T.CoreBridge]

def legArr (T : Tower) [T.CoreBridge] (W : Coh) [W.Coords]
    (D : Finset Draw) (p : Probe) (s : T.A) :=
  (W.marker T (legs D)).map (scan D) (scan D + p.dl) (p.leg T s)

abbrev pinArr (D : Finset Draw) (p : Probe) :=
  (k.testPen D).map (pinBase D) (pinBase D + p.gd)

def outArr (D : Finset Draw) (p : Probe) (s t : T.A) (j : Bool) :=
  legArr T W D p s * (k.pinArr D p t * (spinGear W D p).e false j)

variable (L : Arena T W P) (D : Finset Draw) (p : Probe)

def beam (r : T.A) (j : Bool) :=
  (k.rig L D).map (L.anchor D) (L.anchor D + p.both) r ⊚
    ((k.turn L D p).g (L.anchor D)).e false j

/-- Second step, section x, after a row. -/
def mirror (x : T.A) :=
  k.beam L D p (-(x * (p.sections T).2)) false +
    k.beam L D p (x * (p.sections T).1) true

end

variable {k} [T.Laws] [T.Levels] [T.Bridge] [W.Scaled] [W.TorComplete]
  [FrameLaw] [Coh.MarkerAPI] {L : Arena T W P} {D : Finset Draw} {p : Probe}

namespace Active
variable (h : k.Active L D)
include h

theorem leg_dp (hp : p ∈ probes D) : (scan D + p.dl).DP (legs D) := by
  by_cases hv : p.vert
  · simpa [Probe.dl, hv] using scan_dp D
  rw [Probe.dl, ite_eq_right hv]
  have hf : {p.f} ⊆ legs D := by simpa [Probe.f, hv] using in_legs (p.mem.mp hp)
  simpa only [Finset.union_eq_left.mpr hf] using (scan_dp D).add_union p.fd_dp

theorem leg_mem (hp : p ∈ probes D) : scan D + p.dl ∈ (W.marker T (legs D)).dom :=
  (W.marker_pd T _).mem (h.leg_dp hp).toPD

theorem raised_dp {t : Draw} (ht : t ∈ D) : (L.A + t.rise).DP L.v.y := by
  have ha : t.rise.DP {t.y} := (HMat.DP.diagId _).rat_smul t.dy_pos
  have hf : {t.y} ⊆ L.v.y := Finset.singleton_subset_iff.mpr (h.plays.each ht).y
  simpa only [Finset.union_eq_left.mpr hf] using h.dp.add_union ha

theorem field_end_mem (hp : p ∈ probes D) :
    L.fieldPt D + p.fd ∈ (L.fieldPen D).dom :=
  h.frame.field.add h.field_mem (p.fd_dp.width.mono
    (Finset.singleton_subset_iff.mpr (h.plays.field hp))) p.fd_dp.nonneg

theorem pin_end_mem (hp : p ∈ probes D) :
    pinBase D + p.gd ∈ (k.testPen D).dom := by
  apply (k.test_fine h.compat).add h.pin_mem _ p.gd_dp.nonneg
  rw [k.test_supp h.compat]
  exact p.gd_dp.width.mono (Finset.singleton_subset_iff.mpr (Plays.pin hp))

theorem leg_tint (hp : p ∈ probes D) : Tint (legOut T W D p) (legs D) :=
  W.colors_horiz _ (h.leg_dp hp).toPD

theorem pin_tint (hp : p ∈ probes D) : Tint (k.pinOut D p) (pins D) :=
  k.test_tint h.compat (h.pin_end_mem hp)

theorem out_tint (hp : p ∈ probes D) : Tint (k.out D p) (region D) :=
  .mul ((h.leg_tint hp).mono legs_region) (.mul ((h.pin_tint hp).mono pins_region)
    ((h.compat.spin_tint W).mono eyes_region))

theorem leg_on (p s) : legArr T W D p s :ₒ litSeat T W D ⟶ legOut T W D p :=
  (W.marker T (legs D)).map_on ..

theorem pin_on (p s) : k.pinArr D p s :ₒ k.testSeat D ⟶ k.pinOut D p :=
  (k.testPen D).map_on ..

theorem out_on (hp : p ∈ probes D) (s t j) :
    k.outArr D p s t j :ₒ k.ext D ⟶ k.out D p :=
  (h.leg_on p s).mul ((h.pin_on p t).mul ((h.spinGear_on hp).atObj ..))

theorem lift_on (hp : p ∈ probes D) (s) : L.liftArr p s :ₒ L.slot ⟶ L.lift p := by
  unfold Arena.liftArr Arena.lift
  split
  · simpa only [h.vertical_obj h.dp, h.vertical_obj (h.raised_dp (p.mem.mp hp))]
      using (L.v.vertical L.B L.w).map_on L.A (L.A + p.t.rise) s
  · exact ⟨rfl,rfl⟩

omit h in
theorem fd_vert (hv : p.vert) : p.fd = p.t.rise := by
  simp only [Probe.fd, Probe.r, Probe.f, ite_eq_left hv]
  rfl

theorem field_step (hp : p ∈ probes D) {s} (hs : s ∈ T.H p.fd) :
    (L.fieldPen D).map (L.fieldPt D) (L.fieldPt D + p.fd) s =
      L.liftArr p s * legArr T W D p s := by
  change (L.v.slot _ _ _).map (L.A + scan D) (L.A + scan D + p.fd) s = _
  unfold Arena.liftArr legArr Probe.dl Probe.leg
  by_cases hv : p.vert
  · rw [add_right_comm, fd_vert hv, ite_eq_left hv, ite_eq_left hv, ite_eq_left hv, add_zero]
    have ha : s ∈ T.H ((L.A + p.t.rise) - L.A) := by
      rwa [add_sub_cancel_left, ← fd_vert hv]
    simpa only [mul_one] using h.frame.joint.map h.vertical_mem
      (h.frame.vertical.mem (h.raised_dp (p.mem.mp hp)).toPD)
      h.scan_mem h.scan_mem ha (T.one_at _)
  · rw [add_assoc, ite_eq_right hv, ite_eq_right hv, ite_eq_right hv]
    have hb := h.leg_mem hp
    rw [Probe.dl, ite_eq_right hv] at hb
    have ha : s ∈ T.H ((scan D + p.fd) - scan D) := by rwa [add_sub_cancel_left]
    simpa only [one_mul, h.frame.vertical.map_one h.vertical_mem,
      h.vertical_obj h.dp] using h.frame.joint.map h.vertical_mem h.vertical_mem
        h.scan_mem hb (T.one_at _) ha

omit h in
theorem anchor_step : L.anchor D + p.both = (L.fieldPt D + p.fd) + (pinBase D + p.gd) :=
  add_add_add_comm _ _ _ _

theorem end_mem (hp : p ∈ probes D) : L.anchor D + p.both ∈ (k.rig L D).dom := by
  rw [anchor_step]
  exact h.frame.product.mem (h.field_end_mem hp) (h.pin_end_mem hp)

theorem beam_step (hp : p ∈ probes D) {s t} (hs : s ∈ T.H p.fd)
    (ht : t ∈ T.H p.gd) (j) :
    k.beam L D p (s*t) j = L.liftArr p s * k.outArr D p s t j := by
  change (k.bench L D).map (L.fieldPt D + pinBase D) (L.anchor D + p.both) (s*t)
      * (spin W D).id ⊚ ((k.bench L D).obj (L.fieldPt D + pinBase D)).id *
      (spinGear W D p).e false j = _
  have e := ((h.spinGear_on hp).atObj false j).tgt
  rw [← comp_mul_comp (by simp) e, comp_id (by simp), id_comp e, anchor_step,
    h.frame.product.map h.field_mem (h.field_end_mem hp) h.pin_mem (h.pin_end_mem hp)
      (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left]),
    h.field_step hp hs, mul_assoc, mul_assoc]
  rfl

theorem beam_on (hp : p ∈ probes D) (x j) :
    k.beam L D p x j :ₒ k.host L D ⟶ k.lifted L D p := by
  have he := h.beam_step hp (T.H p.fd).zero_mem (T.H p.gd).zero_mem j
  have ho := (h.lift_on hp 0).mul (h.out_on hp 0 0 j)
  rw [← he] at ho
  exact ⟨ho.src, by simpa only [beam, tgt_comp, tgt_map] using ho.tgt⟩

theorem mirror_on (hp : p ∈ probes D) (x) :
    k.mirror L D p x :ₒ k.host L D ⟶ k.lifted L D p := by
  simp [mirror, (h.beam_on hp _ _).src, (h.beam_on hp _ _).tgt]

theorem beam_add (hp : p ∈ probes D) {x y} (hx : x ∈ T.H p.both)
    (hy : y ∈ T.H p.both) (j) :
    k.beam L D p (x+y) j = k.beam L D p x j + k.beam L D p y j := by
  rw [beam, h.rig_ex.map_add h.rig_mem (h.end_mem hp)
    (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left])]
  exact add_comp (((k.rig L D).map_on ..).par ((k.rig L D).map_on ..)) _

omit h in
theorem mirror_mul {x y} (hx : x ∈ T.H p.flip.d) (hy : y ∈ T.H p.d) :
    x * y ∈ T.H p.both := by
  rw [Probe.both, ← p.reflect, add_comm]
  exact Tower.mul_mem hx hy

/-- Compare reflected arrows of two batches, via any additive relation. -/
theorem mirror_relation {L' D'} (h' : k.Active L' D')
    (hp : p ∈ probes D) (hp' : p ∈ probes D')
    (R : W.C.Arr → W.C.Arr → Prop)
    (add : ∀ {f g f' g' : W.C.Arr}, f.Par g → f'.Par g' → R f f' → R g g' → R (f+g) (f'+g'))
    (pure : ∀ s ∈ T.H p.fd, ∀ t ∈ T.H p.gd, ∀ j,
      R (L.liftArr p s * k.outArr D p s t j)
        (L'.liftArr p s * k.outArr D' p s t j))
    {x} (hx : x ∈ T.H p.flip.d) :
    R (k.mirror L D p x) (k.mirror L' D' p x) := by
  have sep : Disjoint ({p.f} : Finset ℕ) {p.g} :=
    h.plays.fresh.disjoint.mono
      (Finset.singleton_subset_iff.mpr (h.plays.field hp))
      (Finset.singleton_subset_iff.mpr (Plays.pin hp))
  have ray {r} (hr : r ∈ T.H p.both) (j) :
      R (k.beam L D p r j) (k.beam L' D' p r j) := by
    refine Tower.kunneth_induction p.fd_dp.width p.gd_dp.width sep
      (motive := fun r _ => R (k.beam L D p r j) (k.beam L' D' p r j)) hr ?_ ?_
    · intro s t hs ht
      rw [h.beam_step hp hs ht, h'.beam_step hp' hs ht]
      exact pure s hs t ht j
    · intro s t hs ht
      rw [h.beam_add hp hs ht, h'.beam_add hp' hs ht]
      exact add ((h.beam_on hp ..).par (h.beam_on hp ..))
        ((h'.beam_on hp' ..).par (h'.beam_on hp' ..))
  exact add ((h.beam_on hp ..).par (h.beam_on hp ..))
    ((h'.beam_on hp' ..).par (h'.beam_on hp' ..))
    (ray ((T.H _).neg_mem (mirror_mul hx p.pencil.right)) _)
    (ray (mirror_mul hx p.pencil.left) _)

theorem mirror_post (hp : p ∈ probes D) {x} (hx : x ∈ T.H p.flip.d) :
    (k.rig L D).map (L.anchor D + p.d) (L.anchor D + p.d + p.flip.d) x ⊚
        (k.turn L D p).row (k.rig L D) (L.anchor D) =
      k.mirror L D p x := by
  have hm : L.anchor D + p.d ∈ (k.rig L D).dom :=
    (h.turn_valid hp).add h.rig_ex h.rig_mem
  have he : L.anchor D + p.d + p.flip.d = L.anchor D + p.both := by
    rw [add_assoc, p.reflect]; rfl
  have hm' := h.end_mem hp
  have hx' : x ∈ T.H (L.anchor D + p.both - (L.anchor D + p.d)) := by
    rwa [← he, add_sub_cancel_left]
  rw [he, Turn.row, comp_add, comp_neg, ← comp_assoc, ← comp_assoc,
    show (k.turn L D p).d = p.d from rfl,
    h.rig_ex.map_comp h.rig_mem hm hm' (by rw [add_sub_cancel_left]; exact p.pencil.right) hx',
    h.rig_ex.map_comp h.rig_mem hm hm' (by rw [add_sub_cancel_left]; exact p.pencil.left) hx',
    mirror, beam, h.rig_ex.map_neg h.rig_mem hm'
      (by rw [add_sub_cancel_left]; exact mirror_mul hx p.pencil.right), neg_comp]
  · rfl
  · have hg := (h.turn_valid hp).gear h.rig_mem
    exact ⟨by simp [hg.src], by simp⟩

theorem mirror_kernel (hp : p ∈ probes D)
    {C : Sheet} (η : W.C.Map C) [η.Total] (hex : ((k.rig L D).push η).Ex) :
    (η.arr ((k.turn L D p).row (k.rig L D) (L.anchor D))).ker =
      (η.arr (k.mirror L D p (p.flip.sections T).1)).ker ⊓
      (η.arr (k.mirror L D p (p.flip.sections T).2)).ker := by
  have hm : L.anchor D + p.d ∈ ((k.rig L D).push η).dom :=
    (h.turn_valid hp).add h.rig_ex h.rig_mem
  have hp' : p.flip ∈ probes D := (Probe.mem _).mpr (p.mem.mp hp)
  have ho : p.flip.d.On ((k.rig L D).push η).supp := (h.turn_valid hp').on
  have col := (hex.exAt hm ho p.flip.step p.flip.pencil).mono.ker
  rw [Pen.col, ker_pair (by simp)] at col
  have mid (x) :
      ((k.turn L D p).row (k.rig L D) (L.anchor D)).tgt =
        ((k.rig L D).map (L.anchor D + p.d) (L.anchor D + p.d + p.flip.d) x).src := by
    rw [((h.turn_valid hp).row_on h.rig_mem).tgt, src_map]; rfl
  rw [← h.mirror_post hp p.flip.pencil.left, ← h.mirror_post hp p.flip.pencil.right,
    η.arr_compT (mid _), η.arr_compT (mid _),
    ker_comp (by rw [η.tgt_arr, η.src_arr, mid]), ker_comp (by rw [η.tgt_arr, η.src_arr, mid]),
    ← comap_inf]
  exact (congrArg _ col |>.trans (comap_bot _)).symm

theorem plus_mirror (hp : p ∈ probes D) :
    k.plus L D p =
      (W.η.arr (k.mirror L D p (p.flip.sections T).1)).ker ⊓
      (W.η.arr (k.mirror L D p (p.flip.sections T).2)).ker := by
  rw [← h.mirror_kernel hp W.η h.gen_ex, ← (h.turn_valid hp).gen_row h.rig_mem]
  rfl

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
