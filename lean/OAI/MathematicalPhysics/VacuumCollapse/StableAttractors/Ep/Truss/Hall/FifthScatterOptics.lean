module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterStraps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cast.FifthScatterLaunchLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoreLaw
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralBounds

/-!
# Bridge between cells and principal integral

Internal definitions: maps in the principal comparison, probe and
phase interfaces. See `Packet` (`Hand.packet` comparison), `Anchor`
(event geometry), `Polar` (probe constructions), `Optical` (LF phase),
`Core` to put it together. Also helpers including the flight and receipt
geometry for an outgoing row of a gate (`Outgoing`, `Linked`, `Lit`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall

set_option autoImplicit false

open Fifth ER
open scoped Matrix Accelerate

open Cast (cis)

open scoped Dominance EvRW

/-! ## Installed rows -/

section

abbrev row (b : Hall) (k : Addr) := b.g.recipe.row k

variable [Epoch]

def Good (b : ℋ Hall) : Prop := OnBoard b.g

abbrev flight (b : Hall) (o : Addr) : Cell := Cell.flight (b.g.port o) b.j

structure Installed (b : ℋ Hall) (k : ℋ Addr) : Prop where
  good : Good b
  key : Ev (k ∈ b.g.recipe.keys)

variable {b : ℋ Hall} {k : ℋ Addr}

theorem Installed.has (h : Installed b k) : Ev (b.g.HasRow (b.row k)) :=
  h.key.mono fun hk => ⟨_, hk, rfl⟩

variable [Rigged]

theorem Good.valid (h : Good b) : GateValid b.g :=
  OnBoard.valid h

theorem Installed.wf (h : Installed b k) :
    Ev ((b.row k).WF b.g.ins b.g.outs) := by
  evt [h.good.valid.clear.wf, h.key] with w hk
  exact w.row _ hk

theorem Installed.out (h : Installed b k) : Ev ((b.row k).out ∈ b.g.outs) :=
  h.wf.mono fun h => h.out_mem

end

/-! ## Maps, probe and phase interfaces -/

variable [Epoch]

section
variable [Cur] (b : Hall)

def frame : Cast.Frame where
  ortho := chart b.sill
  invOmega := fun x => (b.sill.omega x)⁻¹
  rate i := b.sill.coframe.inv.mv (b.label i).ray 0

/-- Output reference time of the flight cell. -/
def ref (o : Addr) : ℝ :=
  let c := b.flight o
  (c.outCut (c.port o)).ref

/-- Actual LF phase accruing between the two wire cuts. Width label Y at birth. -/
def legPhase (o : Addr) (Y : X 3) (e : LF) : ℝ :=
  let c := b.flight o
  Cast.shift (Cast.tube c o) e c.lo c.hi (H.val⁻¹ • Y)

def ferry (d : Duct) (u v : ℝ) (y : X 3) : Ten ℂ →L[ℂ] Ten ℂ :=
  (Matrix.toLin' (sailMap d u v y)).toContinuousLinearMap

theorem ferry_apply (d : Duct) (u v : ℝ) (y : X 3) (a : Ten ℂ) :
    ferry d u v y a = sailMap d u v y *ᵥ a := rfl

/-- Model transfer through flight receipt, including phase
and dividing out the delay factor. -/
def receive (o : Addr) (Y : X 3) (e : LF) : Ten ℂ →L[ℂ] Ten ℂ :=
  let p := b.g.port o
  cis (b.legPhase o Y e) •
    Real.exp (-mark (board.shift p)) •
      ferry (duct p b.j) (here p b.j).sill.time (b.ref o) (H.val⁻¹ • Y)

end

abbrev Map := Ten ℂ →L[ℂ] Amp

def birth [Cur] (b : Hall) (o : Addr) (Y : X 3) : Stage :=
  (here (b.g.port o) b.j).seat (duct (b.g.port o) b.j) (H.val⁻¹ • Y)

def Exact [Cur] (b : Hall) (o : Addr) (Y : X 3) (e : LF) (Q : Map) : Prop :=
  ∀ v, (b.birth o Y).Lorenz v → ∀ j, Q v j =
    Cast.cis (b.legPhase o Y e) * b.factor o Y j * (b.birth o Y).read v j

/-- Reading at output end, incorporating the flight LF phase. We
use its bound on all tensors and its polarized action on Lorenz
outputs of the plane collision. -/
structure Probe (b : ℋ Hall) (o : ℋ Addr) (Y : ℋ (X 3)) (e : ℋ LF) (Q : ℋ Map) : Prop where
  reads : Ev (b.Exact o Y e Q)
  bound : K.Bd 0.00001 Q

/-- A usable LF phase for a row integral. -/
structure Phase (b : ℋ Hall) (r : ℋ Far.Row) (e : ℋ LF) (m : ℋ (X 4 → ℝ)) : Prop where
  continuous : Ev (Continuous m)
  pays : K.Pays 0.001 m
  shift {w : ℋ (X 4)} (hw : K.Bd 0 w) :
    K.Bd (-0.98) (Cast.shiftSum b.cell r e (b.event r.out w) +
      b.legPhase r.out (b.labelAt r.out w) e - m w)

theorem relay_send [Cur] (d : Duct) (u v : ℝ) (y : X 3) (S T : Stage) (b : ℝ) (a : Ten ℂ) :
    (relay d u v y S T b).send a = b • (sailMap d u v y *ᵥ a) := by
  simp only [relay, Relay.send, sailMap]
  rw [← Matrix.smul_mulVec]
  congr 1
  ext
  simp [Complex.real_smul]

theorem center_flight [Cur] (p : Port) (j : ℤ) :
    (Cell.flight p j).center = (here p j).sill.time := by
  change vertexTime (.gate p.gate) j = _
  rw [vertexTime_eq, event_gate]
  rfl

/-! ## Shared helpers -/

section
omit [Epoch]

theorem seg_bd {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (X n → E)} {x y : ℋ (X n)} {b d s : ℝ}
    (hf : ∀ z : ℋ (X n), Ev (z ∈ segment ℝ x y) →
      K.g.Drift 1 f z (fun _ => K.val ^ d) (K.val ^ s))
    (he : K.Bd b (y-x)) :
    K.Bd (b + d + s) (f y - f x) := by
  have hm := Gauge.drift_segment (r := K.val ^ (b+d)) hf (by
    intro i
    change K.g.Dom (K.val ^ d * (y-x) i) _
    dominance only [he.coord i])
  dominance only [hm]

theorem cis_norm (x : ℝ) : ‖cis x‖ = 1 := by
  simp [cis]

theorem cis_mag (x : ℋ ℝ) : K.Mag 0 (cis x) := by
  dominance only [show Ev (‖cis x‖ = 1) from Ev.all (cis_norm x)]

theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem cis_dist (x y : ℝ) : ‖cis x - cis y‖ ≤ ‖x-y‖ := by
  have e : cis x - cis y = (cis (x-y) - 1) * cis y := by
    rw [sub_mul, ← cis_add, sub_add_cancel, one_mul]
  rw [e, norm_mul, cis_norm, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem cis_cmp {x y : ℋ ℝ} {c : ℝ} (h : K.Bd c (x - y)) :
    K.Bd c (cis x - cis y) := by
  dominance only [h, show Ev (‖cis x - cis y‖ ≤ ‖x-y‖) from Ev.all (cis_dist x y)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : ℋ ℝ} {f g : ℋ (ℝ → E)} {c d : ℝ}

theorem affine_uIcc (y m s t : ℝ) :
    Set.MapsTo (fun v => y + m*v) (Set.uIcc s t) (Set.uIcc (y + m*s) (y + m*t)) := by
  rcases le_total 0 m with h|h
  · exact Monotone.mapsTo_uIcc fun _ _ l => add_le_add le_rfl (mul_le_mul_of_nonneg_left l h)
  · exact Antitone.mapsTo_uIcc fun _ _ l => add_le_add le_rfl (mul_le_mul_of_nonpos_left l h)

/-- Integral comparison, after affine change of variables to a common interval.
We use this to match rays by clock time. -/
theorem interval_cmp {l r y m p : ℋ ℝ}
    (he : Ev (y + m*s = l ∧ y + m*t = r))
    (hf : Ev (ContinuousOn f (Set.uIcc l r)))
    (hg : Ev (ContinuousOn g (Set.uIcc s t)))
    (h : K.Bd d (t - s))
    (hd : ∀ v : ℋ ℝ, Ev (v ∈ Set.uIcc s t) → Ev (y + m*v ∈ Set.uIcc l r) →
      K.Bd c ((p*m) • f (y + m*v) - g v)) :
    K.Bd (c+d) (p • (∫ v in l..r, f v) - ∫ v in s..t, g v) := by
  have hm : Ev (Set.MapsTo (fun v => y + m*v) (Set.uIcc s t) (Set.uIcc l r)) :=
    he.mono fun he => he.1 ▸ he.2 ▸ affine_uIcc y m s t
  rw [add_comm c d]
  refine (h.intervalIntegral (f := fun v => (p*m) • f (y + m*v) - g v)
    (fun v hv => hd v hv (by evt [hm, hv]; exact hm hv))).congr ?_
  evt [hf, hg, hm, he]
  have hc : ContinuousOn (fun v => (p*m) • f (y + m*v)) (Set.uIcc s t) :=
    continuousOn_const.smul (hf.comp (by fun_prop) hm)
  rw [intervalIntegral.integral_sub hc.intervalIntegrable hg.intervalIntegrable,
    intervalIntegral.integral_smul, ← smul_smul,
    intervalIntegral.smul_integral_comp_add_mul, he.1, he.2]

end

/-! ## Gate-slot identification

For each participating slot, identify tube and pad against a wire
endpoint (or similar). At the outgoing slot we also identify the two
flight cuts and relate to the next cell. Note that gate and flight
cells have the same vertex and epoch: slot tube, local input label,
and cell center time are definitionally equal.
-/

section
variable [Cur]

/-- An incoming leg: recognition of the wire `p` born in epoch `j`. -/
structure Wired (b : Hall) (i : Addr) (p : Port) (j : ℤ) : Prop where
  live : b.g.consumes i ∈ layout.gives
  sender : sender (b.g.consumes i) = p
  wire : board.IsWire p
  tube : b.tube i = duct p j
  pad : b.pad i = there p j
  label (y : X 3) :
    Cast.localIn b.cell i y = (optic.tx p).go (H.val • y)

/-- Outgoing slot, through the start of flight. -/
structure Outgoing (b : Hall) (o : Addr) : Prop where
  has : board.HasOut (b.g.port o)
  tube : b.tube o = duct (b.g.port o) b.j
  pad : b.pad o = here (b.g.port o) b.j
  shift : b.g.shift o = board.shift (b.g.port o)
  label (y : X 3) : Cast.localIn b.cell o y = H.val • y
  ok : (b.flight o).Ok
  input : o ∈ (b.flight o).inputs
  port : (b.flight o).port o = b.g.port o

/-- Delivery through wire. -/
structure Linked (b : Hall) (o : Addr) : Prop where
  wire : board.IsWire (b.g.port o)
  tx : b.g.tx o = optic.tx (b.g.port o)
  label_out (y : X 3) : Cast.localOut (b.flight o) o y = (b.g.tx o).go (H.val • y)
  ref : b.ref o = (there (b.g.port o) b.j).sill.time

abbrev printed (b : Hall) (β : Bool) := Cell.print β b.j

/-- Delivery to a print cell. -/
structure Lit (b : Hall) (o : Addr) (β : Bool) : Prop where
  prints : board.Prints (b.g.port o) β
  zero : board.shift (b.g.port o) = 0
  label_out (y : X 3) : Cast.localOut (b.flight o) o y = H.val • y
  ref : b.ref o = (b.printed β).center
  receives : (b.printed β).slot (b.g.port o) ∈ (b.printed β).inputs
  slot : (b.printed β).port ((b.printed β).slot (b.g.port o)) = b.g.port o
  mark (y : X 3) :
    Cast.localIn (b.printed β) ((b.printed β).slot (b.g.port o)) y = H.val • y

variable {b : Hall} {o : Addr}

private theorem Outgoing.cut (t : Outgoing b o) {c : Cell} {i : Addr}
    (e : (b.flight o).Edge o c i) :
    b.ref o = c.center ∧
      Cast.localOut (b.flight o) o = toLocal (b.g.port o) c.vertex := by
  have slot : (b.flight o).slot (b.g.port o) = o := Cell.slot_flight ..
  simp only [ref, Cast.localOut, Cell.outCut, t.port, ite_eq_right e.alive, slot, e.next, and_self]

end

variable [Rigged] {b : ℋ Hall} {i o : ℋ Addr}

theorem Good.born (h : Good b) (ho : Ev (o ∈ b.g.outs)) : Ev (Outgoing b o) := by
  evt [cellNet, h, ho]
  have hp : b.cell.port o = b.g.port o := Cell.port_gate_out h ho _
  have he : b.cell.vertex = (b.g.port o).birth := rfl
  have hl : optic.label (b.g.port o) = b.g.label o := CellNet.wired.label h
  have edge := Cell.edge_gate_out h ho b.j
  exact {
    has := (CellNet.wired.hasOut h).mpr ho
    tube := by rw [tube, Cell.tube, hp, Cell.birthEp, ite_eq_left he]; rfl
    pad := by rw [here, hl]; rfl
    shift := (CellNet.wired.shift h).symm
    label := fun y => by rw [Cast.localIn, hp, toLocal.eq_def]; exact ite_eq_left he
    ok := edge.dst
    input := edge.input
    port := hp }

theorem Good.linked (h : Good b) (ho : Ev (o ∈ b.g.links)) : Ev (Linked b o) := by
  have ho' : Ev (o ∈ b.g.outs) := ho.mono fun ho => (Finset.mem_filter.mp ho).1
  evt [cellNet, h, ho, h.born ho'] with net h ho ht
  have hw : board.IsWire (b.g.port o) := (net.wired.wire h).mpr ho
  have tx : optic.tx (b.g.port o) = b.g.tx o := net.wired.tx h
  obtain ⟨hr, he⟩ := ht.cut (Cell.edge_flight hw.out hw.arrival _)
  refine ⟨hw, tx.symm, fun y => ?_, hr.trans ?_⟩
  · have ne : Vertex.gate (board.dst (b.g.port o)).gate ≠ (b.g.port o).birth :=
      fun e => CellNet.noloop _ hw (Vertex.gate.inj e)
    rw [he]
    change toLocal _ (.gate _) _ = _
    simp only [toLocal, ite_eq_right ne, tx]
  · exact center_flight _ _

theorem Good.lit (h : Good b) {β : ℋ Bool} (ho : Ev (b.g.Prints o β)) :
    Ev (Lit b o β) := by
  evt [cellNet, h, ho, h.born (ho.mono fun h => h.1)] with net h ho ht
  have hh : board.Prints (b.g.port o) β := (net.wired.prints h).mpr ho
  have hs : board.shift (b.g.port o) = 0 := by simp [Board.shift, hh.2]
  have edge : (b.flight o).Edge o (b.printed β) ((b.printed β).slot (b.g.port o)) := by
    have e := Cell.edge_flight hh.1 (Board.arrival_print.mpr hh.2) b.j
    rw [hs, add_zero] at e
    exact e
  obtain ⟨hr, he⟩ := ht.cut edge
  have slot := edge.port.symm.trans ht.port
  have lbl (y : X 3) : toLocal (b.g.port o) (b.printed β).vertex y = H.val • y := by
    change toLocal _ (.print β) _ = _
    simp [toLocal]
  exact {
    prints := hh
    zero := hs
    label_out := by rw [he]; exact lbl
    ref := hr
    receives := edge.input
    slot := slot
    mark := by rw [Cast.localIn, slot]; exact lbl }

theorem Good.wired (h : Good b) (hi : Ev (i ∈ b.g.ins)) :
    ∃ (p : ℋ Port) (j : ℋ ℤ), Ev (Wired b i p j) := by
  let p : ℋ Port := sender (b.g.consumes i)
  refine ⟨p, b.j - board.shift p, ?_⟩
  evt [cellNet, h, hi, OnBoard.consumes h hi] with net h hi hs
  have hw : board.IsWire p := (net.wired.source_spec hs).1
  have hd : board.dst p = b.g.port i :=
    (net.wired.source_spec hs).2.2.trans (net.wired.target_consumes h hi)
  have hp : b.cell.port i = p :=
    (Cell.port_gate_in h hi _).trans (by rw [← hd]; exact hw.src_dst net.wf)
  have hn : b.cell.vertex ≠ p.birth := by
    change Vertex.gate (b.g.port i).gate ≠ .gate _
    rw [← hd]
    exact fun e => CellNet.noloop p hw (Vertex.gate.inj e)
  have hl : optic.label (b.g.port i) = b.g.label i := net.wired.label h
  exact {
    live := hs
    sender := rfl
    wire := hw
    tube := by rw [tube, Cell.tube, hp, Cell.birthEp, ite_eq_right hn]; rfl
    pad := by rw [there, sub_add_cancel, hd, here, hl]; rfl
    label := fun y => by rw [Cast.localIn, hp, toLocal.eq_def]; exact ite_eq_right hn }

variable [RailLaw]

theorem Good.ends (h : Good b) (hi : Ev (i ∈ b.g.ports)) :
    Pad.EndLaw (b.pad i) (b.tube i) := by
  rcases Ev.or_iff.mp (hi.mono fun h => Finset.mem_union.mp h) with t | t
  · obtain ⟨p, j, hw⟩ := h.wired t
    evrw [hw.mono fun h => h.pad, hw.mono fun h => h.tube]
    exact RailLaw.there_pad j (hw.mono fun h => h.wire)
  · have hw := h.born t
    evrw [hw.mono fun h => h.pad, hw.mono fun h => h.tube]
    exact RailLaw.here_pad _ (hw.mono fun h => h.has)

/-- The read and lift at a subpower receipt label use the actual stage.
In particular lifts are exactly Lorenz there. -/
theorem Good.feed (h : Good b) (hi : Ev (i ∈ b.g.ins)) (y : ℋ (X 3))
    (hy : K.Bd 0 (Cast.localIn b.cell i y)) :
    let S : ℋ Splitter :=
      (b.g.consumes i).splitter (Cast.localIn b.cell i y)
    let X : ℋ Stage := (b.pad i).seat (b.tube i) y
    Ev (⇑S.read = X.read ∧ ∀ u, X.Lorenz (S.mount u)) := by
  obtain ⟨p, j, hw⟩ := h.wired hi
  let Y : ℋ (X 3) := Cast.localIn b.cell i y
  change K.Bd 0 Y at hy
  have hp := hw.mono fun h => h.wire
  have ht := tx_reg hp
  have he : Ev ((optic.tx p).back Y = H.val • y) := by
    evt [hw, ht.ok] with hw ok
    unfold Y
    rw [hw.label, ok.back_go]
  have hy' : H.Bd (-0.998) y := by
    dominance only [he, ht.back hy, a_pos]
  have cab := RailLaw.wire j hp hy'
  have eq : Ev ((b.g.consumes i).splitter Y = (long p j y).splitter) := by
    evt [hw, period j, clip_fixed hy, he] with hw pr fix he
    rw [socket_eq hw.live, hw.sender, pr.long_zero, seek, fix, he,
      inv_smul_smul₀ H.pos.ne']
  evt [eq, hw, cab.splits, cab.feeds] with eq hw splits feeds
  unfold Y at eq
  rw [eq, hw.pad, hw.tube]
  exact ⟨splits.1, feeds⟩

omit [RailLaw] in
theorem Good.sends (h : Good b) (hi : Ev (i ∈ b.g.links)) {Y : ℋ (X 3)}
    (hy : K.Bd 0 Y) :
    Ev ((b.g.sends i).splitter Y = (b.send i ((b.g.tx i).back Y)).splitter) := by
  evt [cellNet, h, hi, period b.j, clip_fixed hy] with net h hi pr fix
  have hp : sender (b.g.sends i) = b.g.port i := net.wired.source_sends h hi
  have ht : optic.tx (b.g.port i) = b.g.tx i := net.wired.tx h
  rw [socket_eq (Layout.sends_mem h hi), hp, pr.long_zero, seek, fix, ht]
  rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall
