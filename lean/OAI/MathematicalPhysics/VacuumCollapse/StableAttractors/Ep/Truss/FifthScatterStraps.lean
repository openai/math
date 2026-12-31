module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterRailLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.X.CalcXTime
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Splitters and periodicity

`split` (`SplitGood`): global width-symbol estimates for the socket
read, mount, and representative maps. This uses the clipped width
argument `clip`, also useful for the event weight.

`Period`: special background periodicity used for the splitters,
print frames, and event weight — these can use data computed in epoch
zero regardless of current epoch.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss

set_option autoImplicit false

open scoped Dominance Est Price
open Fifth ER
open scoped Matrix
open Filter Topology
open scoped EstAuto Accelerate

variable [Epoch]

theorem clip_sym {n : ℕ} (x : ℋ (X n)) :
    K.g.Sym ⊤ clip x (fun _ => 1) (H.val ^ (0.0001 : ℝ)) := by
  let R : ℋ ℝ := H.val ^ (0.0001 : ℝ)
  let f : ℋ (X n → ℝ) := fun x => 2 - (x ⬝ᵥ x)/R^2
  change K.g.Sym ⊤ (fun x => Real.smoothTransition (f x) • x) x (fun _ => 1) R
  have rp [Cur] : 0 < R := Real.rpow_pos_of_pos H.pos _
  by_cases h : Ev (0 ≤ f x)
  · have hx : K.g.Dom x R := by
      refine .pi fun i => ?_
      have he : Ev ((x i)^2 ≤ 2*R^2) := by
        evt [h]
        calc
          _ ≤ x ⬝ᵥ x := by
            rw [pow_two]
            exact Finset.single_le_sum (f := fun i => x i * x i)
              (fun i _ => mul_self_nonneg _) (Finset.mem_univ _)
          _ ≤ _ := (div_le_iff₀ (pow_pos rp 2)).mp (sub_nonneg.mp h)
      dominance only [he]
    have hR : K.g.Dom (1 : ℋ ℝ) R := by unfold R; dominance only [a_pos]
    have hid : K.g.Sym ⊤ (fun x => x) x (fun _ => 1) R := by
      refine (SymbolEst.drift_id ?_).sym hx
      intro; dominance only [hR]
    have hf : K.g.Sym ⊤ f x (fun _ => 1) 1 := by
      unfold f dotProduct
      est
    have hs : K.g.Safe (Set.Icc 0 2) (f x) := by
      refine .of_compact isCompact_Icc ?_
      evt [h]
      exact ⟨h, sub_le_self _ (div_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (sq_nonneg _))⟩
    have ht := hf.smooth (g := Real.smoothTransition)
      (fun _ _ => Real.smoothTransition.contDiff.contDiffAt) hs
    simpa only [one_mul] using ht.smul hid
  · refine (Gauge.Sym.const (a := (0 : ℋ (X n))) (by dominance only)).congr ?_
    evt [Ev.not_iff.mpr h] with h
    have hc : Continuous f := by unfold f dotProduct; fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (not_le.mp h))] with y hy
    simp only [Real.smoothTransition.zero_of_nonpos hy.le, zero_smul]

theorem clip_fixed {n : ℕ} {x : ℋ (X n)} (hx : K.Bd 0 x) : Ev (clip x = x) := by
  have hn : K.Bd 0 (x ⬝ᵥ x) := by unfold dotProduct; est
  let R : ℋ ℝ := H.val ^ (0.0001 : ℝ)
  have he : Ev (|x ⬝ᵥ x| < R ^ 2) := by
    unfold R
    dominance only [hn, a_pos]
  evt [he]
  have hh : 1 ≤ 2 - (x ⬝ᵥ x) / R ^ 2 := by price
  change Real.smoothTransition (2 - (x ⬝ᵥ x) / R ^ 2) • x = x
  rw [Real.smoothTransition.one_of_one_le hh, one_smul]

/-- Label from a birth port used to construct the splitter at a receipt. -/
def seek [Cur] (p : Port) (z : X 3) : X 3 :=
  H.val⁻¹ • (optic.tx p).back (clip z)

theorem socket_eq [Cur] {s : Socket} (h : s ∈ layout.gives) (y : X 3) :
    s.splitter y = (long (sender s) 0 (seek (sender s) y)).splitter :=
  ite_eq_left h

section
variable [Rigged]

theorem tx_reg {p : ℋ Port} (hp : Ev (board.IsWire p)) : Tx.Reg K (optic.tx p) := by
  have t := wire_tx p hp
  exact ⟨t.ok, t.linear, t.inverse, t.offset⟩

private theorem seek_sym {p : ℋ Port} (hp : Ev (board.IsWire p)) (y : ℋ (X 3)) :
    K.g.Sym ⊤ (seek p) y (fun _ => 1) (H.val ^ (-0.999 : ℝ)) := by
  have hc := clip_sym y
  have hi := (tx_reg hp).inverse.dom
  have ho := (tx_reg hp).offset
  have : Ladder := inferInstance
  unfold seek Tx.back
  est

variable [RailLaw]

/-- Global symbol estimate from local estimate on each valid wire. -/
private theorem component {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (M : Splitter → F) {d : ℝ} (hd : 0 ≤ d)
    (wire : ∀ (p : ℋ Port) (x : ℋ (X 3)), Cable p 0 x →
      K.g.Sym ⊤ (fun y => M (long p 0 y).splitter) x
        (fun _ => H.val ^ (0.995 : ℝ)) (K.val ^ d))
    (s : ℋ Socket) :
    (View.all K (X 3)).Band 0 0 d (fun y => M (s.splitter y)) := by
  rw [View.band_zero_all le_rfl]
  intro y
  simp only [Real.rpow_zero]
  by_cases hs : Ev (s ∈ layout.gives)
  · have hp : Ev (board.IsWire (sender s)) := by
      evt [cellNet, hs]
      exact (CellNet.wired.source_spec hs).1
    have t := seek_sym hp y
    have ht : H.Bd (-0.998) (seek (sender s) y) := by
      dominance only [t.val, a_pos]
    have cw := wire _ _ (RailLaw.wire 0 hp ht)
    refine (cw.comp (t.drift.fits ?_)).congr ?_
    · intro; dominance only [a_pos]
    · evt [hs]
      exact .of_forall fun y => congrArg M (socket_eq hs y)
  · let S := Classical.choice splitter_nonempty
    refine (Gauge.Sym.const (a := M S) (by dominance only [hd])).congr ?_
    evt [Ev.not_iff.mpr hs] with hs
    exact .of_forall fun _ => congrArg M (ite_eq_right hs)

theorem split : SplitGood where
  read := component Splitter.read le_rfl fun _ _ h => by
    simpa only [Real.rpow_zero] using h.read
  mount := component Splitter.mount (by norm_num) fun _ _ h => h.mount
  rep := component Splitter.rep le_rfl fun _ _ h => by
    simpa only [Real.rpow_zero] using h.rep

end

/-! ## Epoch independence

Ducts at different epochs are translates; all formulas used for
polarization and weights are covariant under translation.
-/

def Pad.shift (P : Pad) (s : ℝ) : Pad :=
  ⟨P.sill.shift s, P.label⟩

structure Period [Cur] (s : ℝ) : Prop where
  g (x : X 4) : g0 (x + X.cons s 0) = g0 x
  a (x : X 4) : frozenStar.a (x + X.cons s 0) = frozenStar.a x

theorem period [Rigged] (j : ℋ ℤ) : Ev (Period (mark j)) := by
  have := BeamOK.book
  evt [LowBook.periodic, BeamOK.fir.now] with hg h
  exact ⟨Cyl.Periodic.int_mul hg _, Cyl.Periodic.int_mul h.periodic_a _⟩

namespace Period

omit [Epoch] in
private theorem chart_shift (s : ℝ) (a : Sill) (x : X 4) :
    chart (a.shift s) (x + X.cons s 0) = chart a x := by
  unfold chart Sill.shift jac
  simp [fderiv_comp_sub]

variable [Cur] {s : ℝ} (h : Period s) (P : Pad) (d : Duct)
include h

private theorem metric (x : X 4) :
    tensor g0 (x + X.cons s 0) = tensor g0 x := by
  unfold tensor
  rw [h.g]

private theorem gain_shift (u v : ℝ) (y : X 3) :
    (d.shift s).gain g0 (u+s) (v+s) y = d.gain g0 u v y := by
  have flux_shift (q : X 4) :
      (d.shift s).flux g0 (q + X.cons s 0) = d.flux g0 q := by
    unfold Duct.flux Duct.det
    rw [Duct.shift_emb, Duct.shift_cov, Duct.shift_speed, h.g, Duct.shift_jac_emb]
  simp only [Duct.gain, X.cons_add_time, flux_shift]
  rw [Duct.shift_cyl, Duct.shift_cyl, add_sub_add_right_eq_sub]

private theorem parallel_shift (u v : ℝ) (y : X 3) :
    (d.shift s).parallel g0 (u+s) (v+s) y = d.parallel g0 u v y := by
  simp only [Duct.parallel, X.cons_add_time, fun x => d.shift_par s x h.metric]

private theorem relay_shift (u v : ℝ) (y : X 3) (S T : Stage) (r : ℝ) :
    relay (d.shift s) (u+s) (v+s) y S T r = relay d u v y S T r := by
  simp only [relay, h.parallel_shift, h.gain_shift, d.prop_shift h.g h.a]

private theorem stage_shift (u : ℝ) (y : X 3) :
    (P.shift s).stage (d.shift s) (u+s) y = P.stage d u y := by
  have frame_shift (x : X 4) :
      (P.shift s).frame (d.shift s) (x + X.cons s 0) = P.frame d x := by
    simp only [Pad.frame, Pad.target, Pad.shift, chart_shift,
      d.shift_k s x h.metric, h.metric]
    simp [Sill.shift]
  unfold Pad.stage
  rw [X.cons_add_time, Duct.shift_emb]
  simp only [h.g, Duct.shift_cov, frame_shift]

omit h [Epoch] [Cur] in
private theorem pad_shift (s : ℝ) : (P.shift s).sill.time = P.sill.time + s :=
  Sill.time_shift ..

private theorem seat_shift (y : X 3) :
    (P.shift s).seat (d.shift s) y = P.seat d y := by
  simp only [Pad.seat, pad_shift, h.stage_shift]

private theorem short_shift (u v : ℝ) (y : X 3) :
    (P.shift s).short (d.shift s) (u+s) (v+s) y = P.short d u v y := by
  simp only [Pad.short, h.stage_shift, h.relay_shift]

private theorem remote_shift (x : X 4) :
    remote (d.shift s) (P.shift s) (x + X.cons s 0) = remote d P x := by
  simp only [remote, Duct.shift_labels, Duct.shift_cov, Duct.shift_time, pad_shift,
    h.seat_shift, h.parallel_shift, h.g]

end Period

namespace Period
variable [Cur]

private theorem slot_add (i j : ℤ) (g : Addr) (L : Label) :
    slot g (i+j) L = (slot g i L).shift (mark j) := by
  simp only [slot, sillAt_add]
  rfl

private theorem here_add (i j : ℤ) (p : Port) :
    here p (i+j) = (here p i).shift (mark j) :=
  slot_add ..

variable {j : ℤ} (h : Period (mark j))
include h

theorem long_add (i : ℤ) (p : Port) (y : X 3) :
    long p (i+j) y = long p i y := by
  have there_add : there p (i+j) = (there p i).shift (mark j) := by
    unfold there
    rw [add_right_comm, here_add]
  simp only [long, here_add, there_add, duct_add_mark, pad_shift, h.seat_shift, h.relay_shift]

theorem long_zero (p : Port) (y : X 3) : long p 0 y = long p j y := by
  simpa using (h.long_add 0 p y).symm

theorem print_zero (p : Port) (x : X 4) :
    printStage p 0 (x - X.cons (mark j) 0) = printStage p j x := by
  have := h.remote_shift (here p 0) (duct p 0) (x - X.cons (mark j) 0)
  rwa [sub_add_cancel, ← duct_add_mark, ← here_add, zero_add, eq_comm] at this

end Period

private def Hall.shift (b : Hall) (j : ℤ) : Hall := ⟨b.g, b.j+j⟩

namespace Period
variable [Cur] {j : ℤ}

private theorem weight (h : Period (mark j)) (b : Hall) (r : Far.Row) :
    (b.shift j).weight r = b.weight r := by
  have sill : (b.shift j).sill = b.sill.shift (mark j) := sillAt_add ..
  have pad i : (b.shift j).pad i = (b.pad i).shift (mark j) := slot_add ..
  have tube i : (b.shift j).tube i = (b.tube i).shift (mark j) :=
    Cell.tube_shift b.cell _ _
  have time w : (b.shift j).time w = b.time w + mark j := by
    rw [Hall.time, Hall.time, sill, Sill.time_shift, Sill.coframe_shift, add_right_comm]
  have event i w : (b.shift j).event i w = b.event i w + X.cons (mark j) 0 := by
    rw [Hall.event, tube, time, X.cons_add_time, Duct.shift_emb]
    rfl
  have factor i y : (b.shift j).factor i y = b.factor i y := by
    funext l
    simp only [Hall.factor, Hall.send, Hall.shift, h.long_add]
  funext w hv ho
  simp only [Hall.weight, event, factor, Hall.back, Hall.into,
    tube, pad, sill, Sill.time_shift, Duct.shift_time, Duct.shift_labels, h.short_shift]
  rfl

theorem weight_zero (h : Period (mark j)) (g : Gate) (r : Far.Row) :
    Hall.weight ⟨g, 0⟩ r = Hall.weight ⟨g, j⟩ r := by
  simpa only [Hall.shift, zero_add] using (h.weight ⟨g, 0⟩ r).symm

end Period

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss
