module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Market
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.AxialMasksAndPhaseIssue
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Ribbon
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Rules
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Rates
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Year
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Certify
import OAI.Analysis.AsymptoticField.ChangeOfChart
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.SupplementaryPaths.Stitch


open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack
open Real (exp)
open scoped FastCol

open Cadence LayerMatching LaunchLabels WindingPlacement SupplementaryPaths
open BufferedCylinder (Day Hall Signal)
open HarmonicTransfer (FarApart)

namespace Admission

open PortEnvironment MovingDomain
open ReferenceMotion (Plate)

section
variable [Scale] [p : Params] [BufferedCylinder.Day]
  [Act] [Address] [Plate] [Material.Farm]

def badge : SupplementaryPaths.Badge where
  d := R₂ nodeV
  H := width
  g := p.B 299
  p := p.B 807
  S := Address.disk ∩ WindingPlacement.active
  K := vault

lemma base [FarApart] [Room] [Stage] [Gates] {π} (a : Slow π)
    (dirs : (flag false).xdirs = window width⁻¹ (R₂ nodeV ^ 2)⁻¹) : badge.Base π :=
  ⟨a.reg, a.shell, fun x =>
    ((a.jet x).mono_set dirs.symm.subset).mono (by tfast)⟩

wvariable FarApart GridOK Plate.OnScreen AddressOK VorticityPreparation.LaunchDepth.Cabinet

lemma packed : Studio.two.Backed badge vault := by
  have ins : MovingDomain.Inset badge.S badge.K := inset_core Shelf.inset
  refine ⟨?_, inter_subset_left, ?_, .rfl⟩
  · exact {
      g := rfl
      lower := by tfast
      upper := by tfast
      pays := lt_of_lt_of_le (by tfast) GridOK.v.lo
      inset := ins
    }
  refine ⟨ins.left inter_subset_left, ?_⟩
  intro x y hx hy
  refine ⟨Shelf.stable hx.1 ?_, cars_local ?_ hx.2⟩
  · rw [add_sub_cancel_left, norm_asymptoticVector3]
    exact max_le (hy.1.trans (by tfast)) (hy.2.trans (by tfast))
  · rw [Pi.add_apply, add_sub_cancel_left, GridOK.norm_kappa]
    exact hy.2.trans_lt (by tfast)

wvariable Depth₂ Location Stage Gates Studio.Issued BandLaw Issued Strung

lemma admits : badge.Ready (flag false) ∧ Ready := by
  have vd : 0 < badge.d := (Real.exp_pos _).trans_le GridOK.v.lo
  have h : 0 < badge.H := Real.exp_pos _
  have dx (i) : ‖(flag false).dx i‖ = tariffRate badge.d badge.H i := by
    change ‖Room.dxStatic i‖ = _
    rw [Location.dxStatic]
    exact labels_norm (sq_pos_of_pos vd) _
  have dirs : (flag false).xdirs = window width⁻¹ (R₂ nodeV ^ 2)⁻¹ :=
    Subset.antisymm
      (fun _ => cap_widths vd h (fun i => (dx i).ge))
      (fun _ => widths_cap vd h (fun i => (dx i).le))
  have q := Strung.room Issued.ready (BandLaw.gates false)
  have entry : badge.Ready (flag false) := {
    toCosts := packed.costs Studio.Issued.two
    sub := Location.W.subset.trans (inter_subset_inter arena_disk subset_union_left)
    core := room_pen.trans (inter_subset_inter_left _
      ((yard_band (by norm_num)).trans Shelf.band))
    horiz_eq i hi := (dx i).trans (ite_eq_right hi)
    vert := (dx 2).le
    warrant := ⟨badge.d, le_rfl, q.warrant (p.B 804) GridOK.v.lo
      (by tfast) (by tfast) (by tfast) (by tfast)⟩
    ticket := q.ticket GridOK.v.lo (by tfast) (by tfast)
  }
  have band {i} (hi : i ≤ nodeV) : Studio.two.Band i (stint i) := by
    have u := hi.trans_lt GridOK.v.lt
    unfold stint
    split
    · exact .pair u
    · exact .short u.le
  have leg {i} (hi : i ≤ nodeV) :=
    packed.band Studio.Issued.two (band hi) (Depth₂.gear.anti hi)
  exact ⟨entry, {
    blue hi := (leg hi).1
    pass hi := entry.pass (leg hi).2
    seed a _ hi := entry.seed (leg hi).2 (base a dirs)
    dirs := dirs
  }⟩

/-! ## Warm runs and trims -/

wvariable Ready Routes ReferenceMotion.Safety Warranty VV.Harness Calendar YardLaws

lemma slices {w : Warm} (a : w.Runs) :
    w.Slices ∧
    (∀ β, Holds pen (w.start β)) ∧
    (∀ β, badge.Clear (flag false) 17 w.launch β) ∧
    ∀ β, Hop t2 nodeV (LaunchDepth.Track.shortBand t2 nodeV) Address.disk vault gate₂
      (w.start β) (w.leg nodeV β) := by
  have clear (β) : badge.Clear (flag false) 17 w.launch β :=
    admits.1.clear ⟨base a.opens.slow Ready.dirs, a.opens.loud⟩ _
  have holds (β) := (clear β).holds room_pen a.opens.slow.spin
  have pen_margin : MovingDomain.Inset arena pen :=
    (show MovingDomain.Inset arena (yard 7.2) from YardLaws.margin
      (by norm_num) (by norm_num)).right inter_subset_left
  have safe {i} (hi : i ≤ nodeV) (y) (hy : y ∈ ((extra i).stage (flag false)).S) :
      Repinning.Safe y.1 ((w.player i).Y y) := by
    have e := a.earned hi
    have b := Ready.blue hi
    rw [e.position _ hy]
    exact ReferenceMotion.Safety.early ((b.early hy.1).2.le.trans (by norm_num))
      _ (b.size _ ⟨hy.1, e.in_Ω _ hy⟩)
  have disk {i} (hi : i ≤ nodeV) (β) :
      Hop t2 i (stint i) Address.disk vault gate₂ (w.start β) (w.leg i β) :=
    (Ready.blue hi).hop ((a.earned hi).pose β)
  have trim {i} (hi : i ≤ nodeV) (β) :
      Hop t2 i (stint i) arena pen gate₂ (w.start β) (w.leg i β) ∧
      EqOn (aura arena (w.leg i β)) (aura Address.disk (w.leg i β)) (stint i) :=
    (disk hi β).trim (Ready.blue hi).ok.ord
      arena_disk (YardLaws.region _) pen_margin (holds β)
  have disk_pair {i} (hi : i < nodeV) (β) :
      Hop t2 i (LaunchDepth.Track.pairBand t2 i) Address.disk vault gate₂
        (w.start β) (w.leg i β) := by
    simpa only [stint, ite_eq_left hi] using disk hi.le β
  have rolls {i} (hi : i ≤ nodeV) :
      VV.Rolls VV.Run.second.P width (stint i) i (w.leg i) :=
    VV.rolls_two .second (Ready.blue hi)
      (inter_subset_right.trans core_active) (a.earned hi).kept
      (fun x _ => (a.opens.slow.jet x).norm.trans (by tfast))
      fun β => ⟨_, (a.earned hi).pose β⟩
  have short {i} (hi : i ≤ nodeV) (β) :=
    Launch.K.roll_ok.short_hop hi (disk hi β)
  have drive : VV.Drive .second width w.leg := {
    pays := ⟨by tfast, le_rfl⟩
    pair _ hi := by
      change _ < nodeV at hi
      simpa only [stint, ite_eq_left hi] using rolls hi.le
    short := by simpa only [VV.Run.stop, stint, ite_eq_right (lt_irrefl nodeV)] using rolls le_rfl
    matched _ hi := VV.Harness.matched Warranty.two (hi.trans GridOK.v.lt) fun β =>
      ⟨_, _, _, (clear β).pattern.mono (Depth₂.gear.anti hi), disk_pair hi β, short hi β⟩
  }
  exact ⟨⟨fun hi β => (trim hi β).1, safe, drive, fun hi β => (trim hi β).2⟩,
    holds, clear, short le_rfl⟩

end

public theorem admission :
    WStep (FarApart GridOK Depth₂ Location Studio.Issued
      Plate.OnScreen AddressOK BandLaw Issued Strung) (: Ready) := by
  filter_upwards
  intros
  exact admits.2

end Admission

/-!
## Archive: splicing pictures

Catalog plays and hence true readings from the station and all
local pieces. More precisely:

* `PressureFeedback.PortEnvironment.Launch.forecast` gives the wake. Hence this is a single
  `Cast` on each phase.
* Thus station is a short `Hop` there (`Cast.short`); replay against
  the V local leg via the handoff bearing of the first tour.
* Obtain readings by the bridge (can use *any* second tour).
-/

section

open Admission VorticityClearance VV PortEnvironment
open ReferenceMotion (Plate)

public theorem archive :
    WStep (HarmonicTransfer.FarApart BufferedCylinder.Dates
      GridOK Routes Cadence.Calendar Repinning.Weather
      Across Relayed VV.Bridge Depth₂ Location Studio.Issued
      Plate.OnScreen AddressOK YardLaws ArcOK BandLaw Issued Strung
      Ready ReferenceMotion.Safety Warranty VV.Harness)
      (: Archive) := by
  filter_upwards
  intros
  refine ⟨fun h => (slices h).1, ?_⟩
  intro a ha
  have ok := Launch.K.roll_ok
  have runs := ha.spool.toRuns
  obtain ⟨fit, holds, clear, short⟩ := slices runs
  have active : pen ⊆ WindingPlacement.active :=
    inter_subset_right.trans WindingPlacement.core_active
  have plays (u β) : (a.carriage u).Plays pen (a.start β) a.pack β := by
    have hold := holds β
    refine ⟨active, hold.mono pen_arena,
      Launch.K.forecast (Ports.Dial.Sub.refl _) ha.pin, fun _ _ => rfl, ?_, ?_⟩
    · change SupplementaryPaths.Tour t2 nodeV _ _ _ _ (seat ((a.carriage u).piece nodeV) β) _ _
      rw [Carriage.piece_station, SupplementaryPaths.Tour, Carriage.anchor_station]
      exact ha.run β
    · intro i hi
      change i < nodeV at hi
      rw [Carriage.piece_leg _ hi, SupplementaryPaths.Hop, Carriage.anchor_leg _ hi]
      have h := fit.hop hi.le β
      rw [stint, ite_eq_left hi] at h
      exact h
  apply a.plays_of _ plays
  intro u
  refine ⟨YardLaws.region _, Across.range, ?_, fit.drive, ?_⟩
  · change Bias _ _ Handoff.bias
    rw [Relayed.bias]
    exact Across.relay
  intro β
  have hv : nodeV ≤ t2.m := ok.le
  have b := Across.bearing le_rfl hv
  rw [Across.start, ← Relayed.bias] at b
  refine Harness.replay Warranty.two hv
    (clear β).pattern ((holds β).mono pen_arena)
    (short β) (K' := pen) ?_
    (b.onto.mapsTo.mono_left Across.range.sub)
    (b.holds.mono (inter_subset_inter_left _ Across.range.sub))
  have h := (plays u β).cast.short ok (show nodeV ≤ nodeV from le_rfl)
  rw [Carriage.piece_station, SupplementaryPaths.Hop, Carriage.anchor_station] at h
  exact h

end

/-!
# Advance on earnings

The broad repair for the first Q voice has to see even the effect
of adding that voice on earnings at earlier legs! In the hull
description this is well posed and very cheap; at the broader dial,
gain wavelength squared (over depth squared).
Furthermore it can be calculated as that difference on *unchanged*
slow launch: adding the effect of one voice and adding a broad repair
to the slow launch commute to leading order. Here discharging this
commutator price and also throwing away later voice effects at
acceptable price.

Steps:

* Pay at the broad dial.
* Bill through hulls in a cache even when predicting the final
  trajectory (the deployment earnings agree with the hull bills).
  Even the broader replay's previous earnings agree with those bills
  at cut zero.
* Each upgrade has the price above. The cache supports interpolation
  *on those differences of earnings*, even for the seal variations;
  thus we can use the difference with/without broad repair of the price
  of an upgrade.

Also, tips are even on discs with parity; this too is read from hulls.
No station charges here.
-/

namespace Forecast
open Repinning (Bill Cash)

abbrev Cut := Node 16

section
variable [Scale] [p : Params]

lemma quarter [FarApart] : radius / exp 4 ≤ radius / 4 :=
  div_le_div_of_nonneg_left (by tfast) (by norm_num)
    (le_trans (by norm_num) (Real.add_one_le_exp 4))

section
variable [BufferedCylinder.Day] [Act]

lemma seal_add [Address] [Material.Farm] [ReferenceMotion.Plate] {A B f g}
    (a : VorticityClearance.Seal f A) (b : VorticityClearance.Seal g B) :
    VorticityClearance.Seal (f + g) (max A B) where
  reg := a.reg.add b.reg
  jet x := (a.jet x).add (b.jet x)
  inside := (Function.support_add ..).trans (union_subset a.inside b.inside)
  curl := Holds.add a.curl b.curl a.reg b.reg

wvariable GridOK

lemma depth [Interlude] [Depth₂] {i} (hi : i ≤ nodeV) : exp (p.B 811) ≤ R₂ i :=
  GridOK.v.lo.trans (Depth₂.gear.anti hi)

wvariable FarApart BufferedCylinder.Dates Calendar

lemma ok : RP.D.OK := PortEnvironment.Launch.Strip.dial_ok

wvariable Repinning.Purses
lemma good : (Repinning.cashPurse RP.D).Good := Repinning.Purses.cash ok

end

variable [Room] [Stage] [Gates]

lemma empty (f : Songs) : potential (flag false) 0 f 0 = f.π := by
  funext x
  simp [potential, Banner.total, Banner.chord]

variable [BufferedCylinder.Day] [Act] [Address] [ReferenceMotion.Plate]
abbrev Loud m j := (flag false).Loud m j (exp (p.B 807))

variable [Material.Farm]

def Can (j : Cut) (f : Songs) : Prop := Slow f.π ∧ Loud f.m j

variable {j : Cut} {f : Songs} {i : ℕ}

lemma full (a : Opens f) : Can 17 f := ⟨a.slow, a.loud⟩

lemma Can.empty (a : Can j f) : Can 0 f :=
  ⟨a.1, a.2.nonneg, fun _ h => False.elim (Fin.not_lt_zero _ h),
    fun _ h => False.elim (Fin.not_lt_zero _ h)⟩

wvariable Ready

lemma slowly [FarApart] [GridOK] {π} (a : VorticityClearance.Seal π) : Slow π where
  reg := a.reg
  shell := a.inside.trans (inter_subset_inter_right _ VorticityClearance.lantern_core)
  spin := a.curl.trans (inter_subset_inter (yard_mono (by norm_num)) VorticityClearance.lantern_core)
  jet x := by
    rw [Ready.dirs]
    refine ((a.jet x).mono_set ?_).mono (by tfast)
    intro v hv
    have v2 : exp (p.B 811) ^ 2 ≤ R₂ nodeV ^ 2 :=
      pow_le_pow_left₀ (Real.exp_pos _).le GridOK.v.lo _
    have axial : VorticityClearance.waxZ ≤ R₂ nodeV ^ 2 := le_trans (by tfast) v2
    exact ⟨hv.1.trans (by tfast), hv.2.trans (inv_anti₀ (by tfast) axial)⟩


lemma Can.valid (a : Can j f) (hi : i ≤ nodeV) :
    Valid (extra i) (flag false) j f :=
  ⟨Ready.seed a.1 hi, a.2⟩

lemma trial {c} (a : Order c) (hi : i ≤ nodeV) :
    Trial (extra i) (flag false) 17 c where
  valid _ hz := (full (a.opens _ hz)).valid hi
  π x _ := (Disc.const ((c 0).π x)).congr fun _ hz => congrFun (a.fixed _ hz).symm x
  m k _ := a.plot k

variable [ServiceTheory]

lemma exists_play {i} (hi : i ≤ nodeV) :
    ∃ x, Service (extra i) (flag false) x :=
  ServiceTheory.offer (Ready.blue hi).ok (Ready.pass hi)

def play (i) := (exists_play (min_le_right i nodeV)).choose

lemma service {i} (hi : i ≤ nodeV) :
    Service (extra i) (flag false) (play i) :=
  have a : Service (extra (min i nodeV)) (flag false) (play i) :=
    (exists_play (min_le_right i nodeV)).choose_spec
  by rwa [min_eq_left hi] at a

local instance closet : Closet :=
  ⟨fun f i => play i 17 f⟩

lemma Can.earned (a : Can j f) (hi : i ≤ nodeV) :
    Earned (extra i) (flag false) j f (play i j f) :=
  (service hi).play (a.valid hi)

lemma tinted {c} (a : Rainbow c) (hi : i ≤ nodeV) :
    Tinted (extra i) 18 (play i 17 ∘ c) := by
  apply (service hi).tinted
  exact {
    toTrial := trial a.toOrder hi
    even := fun z hz x _ =>
      congrFun ((a.fixed _ ((norm_neg z).trans_lt hz)).trans (a.fixed _ hz).symm) x
    shade := fun k _ x hx θ => a.prism k (x, θ) ⟨hx, trivial⟩
  }

wvariable FarApart GridOK

section
wvariable Depth₂

lemma spread (a : Can j f) (hi : i ≤ nodeV) (y)
    (hy : y ∈ ((extra i).stage (flag false)).S) (θ) :
    ‖(play i j f).Y y - (play i j f).Y (y.1, y.2.1, θ)‖ ≤
      exp (-p.B 824) / R₂ i := by
  have e := a.empty.earned hi
  have m := (service hi).upgrade (Fin.zero_le _) (a.empty.valid hi) (a.valid hi)
    ⟨rfl, fun _ _ => rfl⟩
  have hz : (y.1, y.2.1, θ) ∈ ((extra i).stage (flag false)).S := hy
  have g : (play i 0 f).Y y = (play i 0 f).Y (y.1, y.2.1, θ) :=
    (e.empty rfl hy).trans (e.empty rfl hz).symm
  have z := m.position _ hz
  rw [← g] at z
  refine (um_trans' (m.position _ hy) z).trans ?_
  have hd : 1 ≤ R₂ i := le_trans (by tfast) (depth hi)
  refine div_le_div₀ (Real.exp_pos _).le ?_ (lt_of_lt_of_le one_pos hd)
    (le_self_pow₀ hd (by decide))
  change ‖Master.ell 0‖ * _ ≤ _
  rw [Master.ell, norm_cpowN]
  simp only [Master.toll, Fin.val_zero, Nat.cast_zero]
  tfast

end

/-! ## Tickets at any cut -/

wvariable Rates ReferenceMotion.Safety

def ticket (j : Cut) (f : Songs) (i : ℕ) :=
  (extra i).ticket (strip light₂ i) (play i j f).h

def total (j : Cut) (f : Songs) := extras nodeV (ticket j f)

omit [ServiceTheory] in
lemma office (hi : i < nodeV) : (extra i).Office (strip light₂ i) := by
  refine (Ready.blue hi.le).office (lighting₂.mild_strip _) ?_
  change _ ⊆ stint i
  rw [stint, ite_eq_left hi]
  exact fun _ => lighting₂.pair GridOK.timed₂ (hi.trans GridOK.v.lt)

lemma plot {c : 𝓡 → Songs} (a : ∀ i, i ≤ nodeV → Trial (extra i) (flag false) j c) :
    Bill.Plot (total j ∘ c) := by
  refine Bill.Plot.sum (f := fun i z => ticket j (c z) i) (Finset.range nodeV) ?_
  intro i hi
  have hi := Finset.mem_range.mp hi
  have t := a _ hi.le
  have s := service hi.le
  exact (office hi).plot (fun _ hz => (s.play (t.valid _ hz)).kept) (s.recital t).plot

lemma final_cut (a : Opens f) : tips f = total 17 f :=
  extras_congr fun _ hi =>
    have e := (full a).earned hi.le
    (office hi).eq e.kept (e.pose 0)

section
wvariable Depth₂

lemma staff : Staffed where
  runs a := ⟨a, (full a).earned⟩
  spread a _ := spread (full a)
  recital a _ hi := (service hi).recital (trial a hi)
  rainbow a _ := tinted a
  plot a := (plot (fun _ => trial a)).congr fun _ hz => (final_cut (a.opens _ hz)).symm
  even a z hz := by
    rw [final_cut (a.opens _ ((norm_neg _).trans_lt hz)), final_cut (a.opens _ hz)]
    exact extras_congr fun _ hi => (office hi).congr ((tinted a hi.le).w z hz)

end

section
wvariable VorticityClearance.Customs ReferenceMotion.Plate.OnScreen

lemma empty_cut (a : Can 0 f) {r : VorticityClearance.Pass} (b : r.Valid) (e : r.π = f.π) :
    r.prev = total 0 f := by
  apply extras_congr
  intro i hi
  have u := a.earned hi.le
  have g := (Ready.blue hi.le).hop (u.pose 0)
  rw [empty, ← e] at g
  have dom : (extra i).U = (LaunchDepth.Track.pairBand t2) i := ite_eq_left hi
  rw [dom] at g
  have h : Holds pen r.π := e.symm ▸ (show Holds pen f.π from a.1.spin)
  exact (VorticityClearance.Customs.coupon b hi (h.mono (pen_arena.trans arena_disk)) g).trans
    ((office hi).eq u.kept (u.pose 0))

end

/-! ## First-slot and later upgrades -/

def cap (j : Cut) := exp (-Master.toll j) ^ 2 / exp (p.B 811) ^ 2

wvariable Depth₂ BufferedCylinder.Dates Calendar Repinning.Purses

lemma upgrade {k : Cut} {f' : Songs} (le : j ≤ k) (a : Can j f) (a' : Can k f')
    (same : Same j f f') :
    Cash RP.D (total k f' - total j f) (cap j) := by
  rw [total, total, ← extras_sub]
  refine good.sum (by unfold cap; positivity) ?_
  intro i hi
  have h := Finset.mem_range.mp hi
  have t := (service h.le).upgrade le (a.valid h.le) (a'.valid h.le) same
  have c := (office h).upgrade ok (a.earned h.le).kept (a'.earned h.le).kept t
  refine good.mono c ?_
  change ‖Master.ell j‖ ^ 2 / R₂ i ^ 2 ≤ _
  rw [Master.ell, norm_cpowN]
  unfold cap
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    (pow_le_pow_left₀ (Real.exp_pos _).le (depth h.le) _)

def kick (f : Songs) := total 1 f - total 0 f

lemma advance_price (a : Can 1 f) : Cash RP.D (kick f) reserve :=
  good.mono (upgrade (Fin.zero_le _) a.empty a ⟨rfl, fun _ _ => rfl⟩) (by
    simp only [cap, reserve, budget, Master.toll, Fin.val_zero, Nat.cast_zero]
    tfast)

/-- Gain one more wavelength by variation through larger launches.
(Actually could get almost two.) -/
lemma mixed {π π' m} (a : VorticityClearance.Seal π)
    (b : VorticityClearance.Seal (π' - π) change) (h : Loud m 1) :
    Cash RP.D (kick ⟨π', m⟩ - kick ⟨π, m⟩) (radius / 4) := by
  let t := cpowN (-p.B 835)
  have t0 : t ≠ 0 := (cpowN_pos _).ne'
  have nt : ‖t‖ = exp (-p.B 835) := norm_cpowN _
  have ht : ‖t‖ < 1 := by rw [nt]; tfast
  let c (z) : Songs := ⟨π + (z * t⁻¹) • (π' - π), m⟩
  have valid z (hz : ‖z‖ < 1) : Can 1 (c z) := by
    refine ⟨slowly ((seal_add a (b.smul _)).mono (max_le le_rfl ?_)), h⟩
    rw [norm_mul, norm_inv, mul_assoc]
    have u : ‖t‖⁻¹ * change ≤ VorticityClearance.waxCash := by
      simp only [nt, change, reserve, budget, Master.toll, Fin.val_zero, Nat.cast_zero]
      tfast
    exact (mul_le_mul_of_nonneg_left u (norm_nonneg _)).trans
      (mul_le_of_le_one_left (by tfast) hz.le)
  have line {j} (g : ∀ z, ‖z‖ < 1 → Can j (c z)) :
      Bill.Plot (total j ∘ c) :=
    plot fun _ hi => ⟨fun _ hz => (g _ hz).valid hi,
      fun x _ => (Disc.const _).add ((Disc.id.mul (.const _)).smul (.const _)),
      fun _ _ _ _ => Disc.const _⟩
  have v : (Repinning.cashPurse RP.D).Plot (kick ∘ c) :=
    (line valid).sub (line (fun _ hz => (valid _ hz).empty))
  have s := good.schwarz (r := reserve) (by unfold reserve; positivity) v
    (fun _ hz => advance_price (valid _ hz)) ht
  simp only [Function.comp_apply, c, mul_inv_cancel₀ t0, one_smul,
    add_sub_cancel, zero_mul, zero_smul, add_zero] at s
  refine good.mono s (le_trans ?_ quarter)
  simp only [nt, reserve, budget, radius, Master.toll, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one]
  tfast

wvariable VorticityClearance.Customs ReferenceMotion.Plate.OnScreen VorticityClearance.Bonded

lemma credit : Credit where
  slowly := slowly
  advance {m} h := by
    have a : VorticityClearance.Seal (VorticityClearance.Cleared.launch 0) :=
      (VorticityClearance.Bonded.valid 0).seal
    refine ⟨kick ⟨VorticityClearance.Cleared.launch 0, m⟩, advance_price ⟨slowly a, h⟩, ?_⟩
    intro f hf first δ r hr old
    have g : Can 1 ⟨f.π, m⟩ := ⟨hf.slow, h⟩
    refine good.trans ?_ (mixed a δ h)
    rw [empty_cut g.empty hr old, kick, sub_sub_sub_cancel_right]
    -- Later upgrades are negligible, by the gain of two wavelengths.
    rw [final_cut hf]
    have e : Same 1 ⟨f.π, m⟩ f := by
      refine ⟨rfl, ?_⟩
      intro i hi
      change i.val + 1 ≤ 1 at hi
      have : i = 0 := Fin.ext (show i.val = 0 by omega)
      rw [this]
      exact first.symm
    refine good.mono (upgrade (by decide) g (full hf) e) (le_trans ?_ quarter)
    simp only [cap, radius, Master.toll, Fin.val_one, Nat.cast_one]
    tfast

end

public theorem start [ServiceTheory] :
    WStep (Ready ReferenceMotion.Plate.OnScreen FarApart GridOK
      Depth₂ Rates ReferenceMotion.Safety VorticityClearance.Customs
      BufferedCylinder.Dates Calendar Repinning.Purses VorticityClearance.Bonded)
        (Closet Staffed : Credit) := by
  filter_upwards
  intros
  exact ⟨closet, staff, credit⟩

end Forecast
end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
