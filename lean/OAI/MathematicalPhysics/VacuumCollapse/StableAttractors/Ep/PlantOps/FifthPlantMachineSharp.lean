module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps.FifthPlantMachine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPlantPrograms
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendRasterKit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGraph
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamPasteAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBusScoreAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitCommands
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClockAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitSpaceAPI

/-!
# Closing the machine contracts

On sharp inputs the residual has a much more precise formula.
Insert the sender and bus programs and verify that the resulting
machine has exactly the emission and reply specifications.

Here the strong part of the residual is separated off as an
interference (`noise`) depending only on an external low variation,
not the state of the circuit's memory/drive cuts. This file defines
it and verifies its role and stationarity. Its deeper analytic and
microlocal properties are isolated as the `Interference` requirement;
these are proved separately.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps

set_option autoImplicit false

open scoped Accelerate FastAdditive
open scoped CircuitArithmetic

open scoped Tactic.Generic

open ER Fifth

local notation "Ω" => (workV 20)
local notation "whole" => (View.all K (X 4))

/-! ## Extracting the comparison source -/

section
variable [Epoch]

@[expose] public section

/-- LF increment from external metric variation h. Subtract LF base
(at zero variation) globally; on strong locus no difference. -/
def monitor [Cur] (h : TenF) : LF :=
  fullLF (outward h) - fullLF 0

def compareCell [Cur] (r : Run) (c : Cell) : TenF :=
  unC (r.journal c .cmp).low

/-- Comparison source as function of h. -/
def noise [Cur] (W : Witness) (h : TenF) : TenF :=
  paste (compareCell (plantRun W (monitor h) 0))

/-- The remaining interference obligation. -/
def Noising : Prop :=
  ∀ W : ℋ Witness, Cert layout W →
    ∀ x, Closing x → Interference bendRadius x (noise W)

end

public theorem monitor_zero [LFKit] : Ev (monitor 0 = 0) := by
  have c : (Ω).Cap 0 (0 : ℋ TenF) := View.Cap.zero
  evt [ExtLFKit.outward_smul c 0] with e
  rw [zero_smul, zero_smul] at e
  rw [monitor, e, sub_self]

variable [WiredUp] {W : ℋ Witness} {x : ℝ} {f f' : ℋ LF} {d d' : ℋ Cuts} {h : ℋ TenF}

omit [WiredUp] in
private theorem cap_closed (hx : Closing x) : WorkCap x :=
  ⟨hx.1, hx.2.trans (by norm_num)⟩

public theorem monitor_band (x1 : x ≤ 1)
    (hh : (Ω).Band root x (-0.012*b) h) :
    lfView.Band root x (-(0.01*b)) (monitor h) :=
  (LFKit.fullLF_diff_band
    ((ExtLFKit.outward_band hh).restrict View.of_sub_all)
    (by shop) x1 (by shop)).grow (by shop)

public theorem monitor_disk (cert : Cert layout W) (hx : WorkCap x)
    (hh : (Ω).Band root x (-0.012*b) h) :
    PlantOK x W (monitor h) 0 where
  cert := cert
  cap := hx
  lf := (monitor_band (by shop [hx.2]) hh).lower (Nat.zero_le _)
  cuts _ := TapeOK.zero

omit [WiredUp] in
private theorem low_cmp [Cur] (W : Witness) (p : Desk) :
    paste (compareCell (play W p)) = lowPage W p .cmp :=
  paste_map reCL.toLinearMap _

omit [WiredUp] in
private theorem low_residue [Cur] (W : Witness) (p : Desk) :
    paste (play W p).residue = lowPage W p .rem :=
  paste_map reCL.toLinearMap _

private theorem compare_cap (ok : PlantOK x W f d) :
    (whole).Cap x (paste (compareCell (plantRun W f d))) := by
  have env := ok.disk_exec.logged.env .cmp
  have b := env.band .lf (BeamOK.carrier whole).low_mem
  refine ((b.map reCL).congr ?_).cap
  exact Ev.all (paste_map reCL.toLinearMap
    (fun c => ((plantRun W f d).journal c .cmp).low)).symm

public theorem noise_cap (cert : Cert layout W) (hx : Closing x)
    (hh : (Ω).Band root x (-1.69 * b) h) :
    (Ω).Cap x (noise W h) :=
  (compare_cap (monitor_disk cert (cap_closed hx) (hh.grow (by shop)))).restrict View.of_sub_all

private theorem compare_sync {τ : RefTime} (ok : PlantOK x W f d) (ok' : PlantOK x W f' d')
    (batch : τ.Batch) (agree : τ.Agrees strongView f f') :
    τ.Agrees whole
      (paste (compareCell (plantRun W f d)))
      (paste (compareCell (plantRun W f' d'))) :=
  paste_agrees fun _ hc =>
    agree_map reCL (sync_strong ok ok' batch agree hc .lf (BeamOK.carrier whole).low_mem)

private theorem stationary (cert : Cert layout W) (τ : RefTime) (batch : τ.Batch) :
    τ.Agrees Ω (noise W 0) (noise W 0) := by
  have ok : PlantOK 0.051 W (monitor 0) 0 :=
    monitor_disk cert ⟨by shop, le_rfl⟩ View.Band.zero
  refine (compare_sync ok ok batch ?_).mono fun _ _ => trivial
  intro y _ _
  refine Scale.Negl.zero.congr ?_
  evt [monitor_zero] with e
  rw [e, Pi.zero_apply, Pi.zero_apply, sub_self]

/-- Actual comparison agrees with noise at h when h works on the strong locus. -/
private theorem noise_image
    (base : strongView.Null (gStar - g0))
    {p : ℋ Desk} (ok : PlantOK x W (fullLF p.1) p.2)
    (hh : (Ω).Band root x (-1.69*b) h)
    (gap : strongView.Null (fullLF p.1 - fullLF (outward h))) :
    (whole).Null (lowPage W p .cmp - noise W h) := by
  have LF0 : strongView.Null (fullLF 0) :=
    (base.prod (View.Null.zero (F := _))).congr (by
      evt [LFKit.lowLF_zero] with h0
      funext y
      change ((gStar-g0) y, 0) = (((gStar-g0)+0) y, (lowLF 0 y).2)
      rw [add_zero, h0]; rfl)
  have e : strongView.Null (fullLF p.1 - monitor h) :=
    (gap.add LF0).congr (Ev.all (sub_add _ _ _))
  have agree : RefTime.here.Agrees strongView (fullLF p.1) (monitor h) :=
    RefTime.here_agrees.mpr fun y hy b =>
      View.bd_bare (d := strongView) |>.mp (e.bd b) y hy
  have ok' := monitor_disk ok.cert ok.cap (hh.grow (by shop))
  have sync := RefTime.here_agrees.mp (compare_sync ok ok' RefTime.here_batch agree)
  have N := View.all_reg.null ((compare_cap ok).sub (compare_cap ok'))
    (fun b => View.bd_all.mpr fun y => sync y trivial b)
  exact N.congr (Ev.all (congrArg (· - noise W h) (low_cmp W p)))

end

/-! ## Sharper inputs -/

section
variable [Epoch] [WiredUp] {x : ℝ} {W : ℋ Witness} {f : ℋ LF} {p : ℋ Desk}

private theorem sharp_disk (cert : Cert layout W) (hx : Closing x) (hp : Machine.Sharp x p) :
    PlantSharp x W (fullLF p.1) p.2 where
  toPlantOK := Ready.disk ⟨cert, hx, hp.good⟩
  closing := hx
  sup := (LFKit.fullLF_band (v := p.1) hp.good.1 hx.1 (by shop [hx.2])
    (by shop) (by shop)).grow (by shop)
  band := hp.lf
  paid := hp.paid

private theorem quiet_disk (cert : Cert layout W) (hx : Closing x) (hp : Machine.Sharp x p)
    (hf : lfView.Band root x (-(uBudget-10^6)) f) :
    PlantSharp x W f p.2 where
  cert := cert
  cap := cap_closed hx
  lf := (hf.lower (Nat.zero_le _)).grow (by shop)
  cuts := (sharp_disk cert hx hp).cuts
  closing := hx
  sup := (hf.lower (Nat.zero_le _)).grow (by shop)
  band := hf.grow (by shop)
  paid := hp.paid

private theorem low_ready (hp : Machine.Sharp x p) {l : ℋ LF} (hl : LFGood z b l) :
    Fifth.Low.Good (l, p.2.lowDrive) where
  lf := View.Band.grow hl (by shop)
  drive j _ n := dLow_rapid ((hp.paid (.inr j) n).mono (by shop)).ok

private theorem score_change {c b : ℝ} {u v t : ℋ HTrace}
    (uok : TraceOK x b u) (vok : TraceOK x b v)
    (sim : K.TrSimilar u v) (h : Score x c (v - t)) :
    Score x c (u - t) := by
  have Δ := Score.transfer (Score.zero (x := x) (c := c)) (uok.sub vok)
    (.symm (by simpa only [Scale.TrSimilar, sub_zero] using sim))
  exact (Δ.add h).congr (Ev.all (sub_add_sub_cancel _ _ _))

/-- Apply bus program to quieter input using locality. -/
private theorem send {w : ℋ Witness} {R : ℋ Bus.Reply}
    (cert : Cert layout W) (bus : BusProgram R w) (sto : Stores W busLayout w)
    (hx : Closing x) (hp : Machine.Sharp x p)
    (hf : lfView.Band root x (-(uBudget-10^6)) f)
    (hs : lfView.Band root 0 (-(uBudget-10^6)) (fun y => (f y).2))
    (gap : busView.Null (fullLF p.1 - f)) :
    Cuts.Paid x (uBudget+10^5) ((play W p).reply - returnTpl R p.2 (Machine.readings f)) := by
  have ok := (sharp_disk cert hx hp).toPlantOK
  have q := quiet_disk cert hx hp hf
  have sync := sync_reply ok q.toPlantOK RefTime.here_batch
    (RefTime.here_agrees.mpr fun y hy b =>
      (View.bd_bare (d := busView)).mp (gap.bd b) y hy)
    (fun _ => RefTime.TSync.here_iff.mpr .refl)
  intro o i
  exact score_change (ok.disk_reply o i) (q.toPlantOK.disk_reply o i)
    (RefTime.TSync.here_iff.mp (sync o) i)
    (bus.feedback sto q hf hs o i)

end

/-! ## Printing and tiling

An intended on-cell source, supported solely on the print cells.
The raster support law ensures the partition is one there on its
emission. Thus pasting recovers precisely the tiled raster.
-/

section

private def half (α : Album) (k : Bool) : Album :=
  α.filter (fun s => s.loom.sender = k)

private theorem half_split (α : Album) : half α true + half α false = α := by
  unfold half
  simpa using Multiset.filter_add_not (fun s : Spot => s.loom.sender = true) α

variable [Epoch]

private theorem half_valid {α : ℋ Album} (h : Album.Valid α) (k : Bool) :
    Album.Valid (half α k) := by
  have e : Ev (half α k ≤ α) := Ev.all (Multiset.filter_le _ _)
  have s : ∀ {x : ℋ Spot}, Ev (x ∈ half α k) → Ev (x ∈ α) :=
    fun hx => hx.mono fun k => (Multiset.mem_filter.mp k).1
  refine ⟨h.card.mono_left ?_, ?_, (fun x hx => h.spot x (s hx)),
    fun _ _ hx hy => h.apart _ _ (s hx) (s hy)⟩
  · evt [e] with e
    simpa using Multiset.card_le_card e
  · exact h.nodup.mono fun h => h.filter _

private def goalCell [Cur] (α : Album) (v : Fifth.Low) : Cell → TenF :=
  cellTarget α v true + cellTarget α v false

private theorem target_else [Cur] (α : Album) (v : Fifth.Low) (k : Bool)
    (c : Cell) (hz : c.zone ≠ .send k) :
    cellTarget α v k c = 0 := by
  unfold cellTarget
  apply ite_eq_right
  exact fun e => hz (by rw [e]; rfl)

private theorem goal_other [Cur] (α : Album) (v : Fifth.Low)
    (c : Cell) (hz : ∀ k, c.zone ≠ .send k) :
    goalCell α v c = 0 := by
  rw [goalCell, Pi.add_apply, target_else _ _ _ _ (hz _), target_else _ _ _ _ (hz _), zero_add]

private theorem goal_send [Cur] (α : Album) (v : Fifth.Low)
    (k : Bool) (c : Cell) (hz : c.zone = .send k) :
    goalCell α v c = cellTarget α v k c := by
  have h := target_else α v (!k) c (by rw [hz]; cases k <;> decide)
  cases k <;> simp only [Bool.not_true, Bool.not_false] at h <;>
    simp only [goalCell, Pi.add_apply, h, add_zero, zero_add]

private theorem tile_target [Cur] (α : Album) (v : Fifth.Low) (k : Bool) :
    paste (cellTarget α v k) =
      tile (fun i => (Cell.print k i).trim (rasterAt (half α k) v i)) := by
  refine congrArg tile (funext fun i => ?_)
  have ok := Cell.print_ok k i
  rw [Finset.sum_eq_single (Cell.print k i).toPiece]
  · change (Cell.print k i).trim (cellTarget α v k (Cell.print k i)) = _
    exact congrArg _ (ite_eq_left rfl)
  · intro j _ ne
    change Cell.trim _ (cellTarget α v k ⟨j, i⟩) = _
    rw [cellTarget, ite_eq_right (fun e => ne (congrArg Cell.toPiece e))]
    funext x
    exact smul_zero _
  · exact fun h => (h (Board.mem_pieces.mpr ok)).elim

variable [RasterKit] {α : ℋ Album} {v : ℋ Fifth.Low} (ha : Album.Valid α) (hv : Fifth.Low.Good v)
include ha hv

private theorem target_band (k : Bool) (c : ℋ Cell) :
    (whole).Band 0 p (-theta) (cellTarget α v k c) := by
  by_cases eq : Ev (c = Cell.print k c.ep)
  · exact (RasterKit.bandAt (half_valid ha k) hv c.ep).congr (by
      evt [eq] with e
      rw [cellTarget, ite_eq_left e]; rfl)
  · exact View.Band.zero.congr (by
      evt [Ev.not_iff.mpr eq] with e
      rw [cellTarget, ite_eq_right e]; rfl)

private theorem goal_band (c : ℋ Cell) :
    (Cell.view c).Band 0 p (-theta) (goalCell α v c) :=
  ((target_band ha hv true c).add (target_band ha hv false c)).restrict
    (View.sub_all_of_bare rfl)

variable [WiredUp]

private theorem target_paste (k : Bool) :
    (whole).Null (paste (cellTarget α v k) - raster (half α k) v) := by
  let u : ℋ (ℤ → TenF) := rasterAt (half α k) v
  have tile_gap : (whole).Null (tile (fun i => (Cell.print k i).trim (u i) - u i)) := by
    refine tile_null fun i => ?_
    have ub : (whole).Band 0 p (-theta) (u i) := RasterKit.bandAt (half_valid ha k) hv i
    have ok := Ev.all (Cell.print_ok k i)
    have cap := Cell.trim_band ok (by shop) (ub.restrict (View.sub_all_of_bare rfl))
    refine View.all_reg.null (cap.cap.sub ub.cap) fun b => View.bd_all.mpr fun x => ?_
    change K.Bd b ((Cell.print k i).part x • u i x - u i x)
    by_cases n : K.Negl (u i x)
    · have pb := (Cell.part_band ok).bd.all_val x
      exact ((pb.smul (n b)).mono (by rw [zero_add])).sub (n b)
    have hk : Ev (∀ s ∈ half α k, s.loom.sender = k) :=
      Ev.all fun _ h => (Multiset.mem_filter.mp h).2
    have sup : K.Bd (-l) (x - (Cell.print k i).loc) ∧ ∃ p : ℋ Port, Ev ((Cell.print k i).Has p) :=
      RasterKit.supportAt (half_valid ha k) hv i x n hk
    obtain ⟨hx, p, hp⟩ := sup
    exact Scale.Bd.zero.congr (by
      evt [Cell.part_one hp (Ev.all rfl) (by shop) hx] with e
      have eq : (Cell.print k i).part x = 1 := e.eq_of_nhds
      rw [eq, one_smul, sub_self])
  refine tile_gap.congr (Ev.all ?_)
  intro _
  rw [tile_target]
  exact tile_sub _ _

private theorem goal_paste :
    (whole).Null (paste (goalCell α v) - raster α v) := by
  refine ((target_paste ha hv true).add (target_paste ha hv false)).congr (Ev.all ?_)
  intro _
  change (_ - _ : TenF) + (_ - _) = _
  rw [sub_add_sub_comm, ← raster_add, half_split, ← paste_linear.map_add]
  rfl

end

/-! ## Emission from all cells -/

section

variable [Epoch] [WiredUp] {x : ℝ} {c : ℋ Cell}

omit [Epoch] [WiredUp] in
private theorem zone_std (z : ℋ Zone) : ∃ w : Zone, Ev (z = w) := by
  have h : Ev (z = .bank ∨ z = .dac ∨ z = .bus ∨ z = .send true ∨ z = .send false) := by
    evt []
    cases z with
    | send b => cases b <;> simp
    | _ => simp
  simp only [Ev.or_iff] at h
  rcases h with h | h | h | h | h <;> exact ⟨_, h⟩

private theorem supply_low {r : ℋ Run} (e : Exec x r)
    (hc : Ev c.Ok) (hz : Ev (c.zone = .bank) ∨ Ev (c.zone = .dac)) :
    (Cell.view c).Low root (-6 * theta) (r.residue c) := by
  have h : Ev (800*s ≤ c.zone.floor) ∨ Ev (c.zone = .bank) := by
    rcases hz with b | d
    · exact .inr b
    · exact .inl (d.mono fun d => by rw [d]; exact le_rfl)
  exact (((e.residue_band hc h).widen e.cap.2) root).mono le_rfl
    (by rw [max_eq_left (by norm_num), Nat.sub_zero]; shop)

private theorem rough_cell {r : ℋ Run} (e : Exec x r) (hc : Ev c.Ok) :
    (Cell.view c).Band 0 1 0 (r.residue c) := by
  have k := ((e.journal_bounds hc).at_field .rem).env.band .lf
    (BeamOK.carrier whole).low_mem
  exact ((k.map reCL).widen (by shop [e.cap.2])).grow (by shop)

omit [Epoch] [WiredUp] in
/-- To paste low estimates, augment to a band estimate (here at
some large cap). Uses a rough global cost. -/
private theorem low_to_band {d : View K (X 4)} {n : ℕ} {b : ℝ} {u : ℋ TenF}
    (bu : d.Band 0 1 0 u) (lu : d.Low n b u) (hb : b ≤ 0) :
    d.Band n ((n : ℝ)+1-b) b u := by
  intro m
  by_cases h : m ≤ n
  · simpa [Nat.sub_eq_zero_of_le h] using lu.mono h le_rfl
  refine (bu m).mono le_rfl ?_
  have hm : 1 ≤ ((m-n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - n by omega)
  have diff : ((m-n : ℕ) : ℝ) = m - (n : ℝ) := Nat.cast_sub (by omega)
  have hn : 0 ≤ (n : ℝ)-b := sub_nonneg.mpr (hb.trans (Nat.cast_nonneg _))
  have hn' : 0 ≤ (n : ℝ)+1-b := by linarith only [hn]
  rw [max_eq_left (by norm_num), max_eq_left hn', Nat.sub_zero]
  linarith only [diff, mul_le_mul_of_nonneg_right hm hn]

/-- Full program storing both prescribed programs. -/
structure Playing (α : ℋ Album) (R : ℋ Bus.Reply) (W : ℋ Witness) : Prop where
  album : Album.Valid α
  cert : Cert layout W
  bus : ∃ w : ℋ Witness, BusProgram R w ∧ Stores W busLayout w
  sender : ∃ w : ℋ Witness, SenderProgram α w ∧ Stores W senderLayout w

variable {α : ℋ Album} {R : ℋ Bus.Reply} {W : ℋ Witness}
    {f l : ℋ LF} {d : ℋ Cuts} (plan : Playing α R W)
    (disk : PlantSharp x W f d)
    (hl : LFGood z b l)
    (gap : lfView.Bd (-(0.45 * s * z)) (f - l))
include plan

section
include disk hl gap

private theorem emission_cell (hc : Ev c.Ok) :
    (Cell.view c).Low root (-6 * theta)
      ((plantRun W f d).residue c - goalCell α (l, d.lowDrive) c) := by
  have e := disk.toPlantOK.disk_exec
  obtain ⟨q, hz⟩ := zone_std c.zone
  by_cases other : ∀ k, q ≠ .send k
  · have null : Ev (goalCell α (l, d.lowDrive) c = 0) := by
      evt [hz] with eq
      exact goal_other _ _ _ (by rw [eq]; exact other)
    have ok : (Cell.view c).Low root (-6 * theta) ((plantRun W f d).residue c) := by
      cases q with
      | send k => exact (other k rfl).elim
      | bank => exact supply_low e hc (.inl hz)
      | dac => exact supply_low e hc (.inr hz)
      | bus =>
        obtain ⟨w, p, s⟩ := plan.bus
        exact p.residue s disk c hc hz
    exact ok.congr (by evt [null] with eq; rw [eq, sub_zero])
  · push Not at other
    obtain ⟨k, rfl⟩ := other
    obtain ⟨w, p, s⟩ := plan.sender
    exact (p.residue s disk hl gap k c hc hz).congr (by
      evt [hz] with eq; rw [goal_send _ _ k _ eq])

variable [RasterKit]

private theorem emission_paste (hv : Fifth.Low.Good (l, d.lowDrive)) :
    (whole).Low root (-(5 * theta))
      (paste (plantRun W f d).residue - raster α (l, d.lowDrive)) := by
  let u : ℋ (Cell → TenF) := (plantRun W f d).residue - goalCell α (l, d.lowDrive)
  have cell (c : ℋ Cell) (hc : Ev c.Ok) := low_to_band
    ((rough_cell disk.toPlantOK.disk_exec hc).sub
      (((goal_band plan.album hv c).widen (by shop)).grow (by shop)))
    (emission_cell plan disk hl gap hc)
    (by shop)
  have bound := (paste_band (u := u) (by shop) cell).low
  have gap := goal_paste plan.album hv
  refine ((bound.mono le_rfl (by shop)).add (gap _ _)).congr ?_
  evt []
  change paste ((plantRun W f d).residue - goalCell α (l, d.lowDrive)) + _ = _
  rw [(paste_linear (E := Ten ℝ)).map_sub, sub_add_sub_cancel]

end

private theorem Playing.programmed [RasterKit] (base : strongView.Null (gStar - g0))
    (works : Machine.Works (machine W (noise W))) (quiet : Noising) :
    Machine.Programmed (machine W (noise W)) (raster α) R where
  toWorks := works
  stationary := stationary plan.cert
  interference := quiet W plan.cert _
  send hx hp hf hs gap := by
    obtain ⟨_, bus, sto⟩ := plan.bus
    exact send plan.cert bus sto hx hp hf hs gap
  emission {x} {p} {h} {l} hx hp hh gap hl near := by
    have disk := sharp_disk plan.cert hx hp
    have img := noise_image base disk.toPlantOK hh gap
    have emit := emission_paste plan disk hl near (low_ready hp hl)
    refine (((img _ _).add emit).neg.restrict View.of_sub_all).congr ?_
    evt []
    change -((lowPage W p .cmp - noise W h) + (paste (play W p).residue - _)) =
      output W p - (_ - noise W h - _)
    rw [low_residue, output]
    abel

end

/-- The sharp residual assembly, with the interference, raster, and
the two programming inputs abstracted. -/
public theorem assemble : Usually (
    Noising → RasterKit →
    ∀ (α : ℋ Album) (R : ℋ Bus.Reply), Album.Valid α →
      (∃ w, SenderProgram α w) → (∃ w, BusProgram R w) →
      ∃ M : ℋ Machine, Machine.Programmed M (raster α) R) := by
  generic e =>
    have : WiredUp := demand% wiredUp
    rintro quiet rasterKit α R album ⟨v, sender⟩ ⟨w, bus⟩
    let W : ℋ Witness := Witness.union busLayout w v
    have both : Installed (busLayout + senderLayout) := Ev.all layout_add.ge
    have plan : Playing α R W := by
      refine ⟨album, ?_, ⟨_, bus, .left⟩, ⟨_, sender, .right both⟩⟩
      have le : (layout : ℋ Layout) = (fun [Cur] => busLayout + senderLayout) :=
        funext fun _ => layout_add
      rw [le]
      exact Cert.union both bus.cert sender.cert
    exact ⟨_, plan.programmed (demand% strong_base)
      ((demand% machine_works) _ _ plan.cert) quiet⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.PlantOps
