module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStress.Cassette
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Safety
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.Place
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Drive.Anchor

/-!
# Construction of the charged prelude

Archiving Paper II A4 + A6 at actual loading. Here:

* Track the actual load from the solver input (`Prompt`). We'll call
  the run at fixed prompt and with stress parameter varying a `Session`.
  Produce a printed reel (`ChamberSolution`), using the stamp for each classified
  performance and the analytic dependence.
* The slow-bridge estimate now ensures the sharper flux bound,
  from the exact outer kinematics.
* Before spacing restoration, the archived vacuum uses the reference
  geometry, over all times of charging. Branches and reference vacuum
  vary analytically with stress, even including variation of prompt.
* The bank height witness (`Session.drift`) supplies the exact
  kinematics along the inner surface. This lets the vacuum API also
  provide the restored vacuum.
* These proofs yield `PreludeLaw` and the safety statement. Subsequent
  steps verify in particular that both the charging proof for the
  archive and the continuation through the second era can use this
  same prelude.
-/

open OAI.Analysis AsymptoticField.AnalyticDisc
open AsymptoticField.SeparatedParameters
open AsymptoticField.SmoothRepresentative
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.SingleStress

open AsymptoticField LayerCharging FiberEquations Set
open scoped FastPack Fast

variable [Scale] [Params] [FarApart]

open ThroughLayer Cavity
open ChamberSolution (first loose base Prelude)
open Filter
open scoped Topology

lemma small_preset {σ} (h : σ ∈ loose) : ‖σ‖ ≤ presetCost :=
  le_trans (show ‖σ‖ ≤ Slot.sigLoose from h) (by trop [])

lemma long_dom : longDays ⊆ hours.dom := after_dom le_rfl

lemma first_long : first ⊆ longDays :=
  inter_subset_inter_right _ (Iio_subset_Iio onset_hi)

lemma window {I} (op : OpenRep I) (ord : I.OrdConnected) (join : ChargingGeometry.join ∈ I)
    (sub : I ⊆ hours.dom) : Gap.Window (base I) where
  op := op.prod ChamberSolution.open_disk
  size h := hours.norm_le (sub h.1)
  adjust h _ ht := ⟨ord.uIcc_subset h.1 join ht, h.2⟩

lemma long_window : Gap.Window (base longDays) :=
  window ((ChamberSolution.open_after _).inter (OpenRep.Iio _))
    ((ChamberSolution.upper_after _).ordConnected.inter ordConnected_Iio)
    (first_long ChamberSolution.join_first) long_dom

lemma first_window : Gap.Window (base first) :=
  window ChamberSolution.open_first ChamberSolution.ord_first ChamberSolution.join_first first_dom

/-! ## The prelude and what we get from the solver -/

-- We fix one solver context here.
wvariable FarApart MovingLoop.Room EngineLaw EngineSpec LayerCharging.Finale
  BankGood SkylineLaw ProtocolLaw PlayPrice MalletLaw
  MeterLaw RefGood Choir.Law
  PagesTheory DriftLaw
  HarpOK TuneOK PedalLaw

abbrev bids (g : Prompt) (σ) := bid (g, σ)

def record (g : Prompt) : ChamberSolution.Reel := fun σ => pic (load g σ)

omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [RefGood]
  [Choir.Law] [PagesTheory] [DriftLaw] [HarpOK] [TuneOK] [Score] [PedalLaw] in
lemma record_vac (g) : (record g).vac = (family (bids g)).1 := rfl
omit [MovingLoop.Room] [EngineLaw] [Play] [Riff] [EngineSpec] [Layout] [Skyline]
  [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood]
  [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [RefGood]
  [Choir.Law] [PagesTheory] [DriftLaw] [HarpOK] [TuneOK] [Score] [PedalLaw] in
lemma record_branch (g) : (record g).branch = (family (bids g)).2 := rfl

abbrev offset (g) := (record g).offset
abbrev surface (g) := Gap.position (offset g)

/-- Choose revised exterior vacuum. -/
def restored (g : Prompt) : Gap.Water :=
  Classical.epsilon (Calf (base first) (bids g) (offset g))

@[implicit_reducible]
def prelude : Prelude where
  reel := record
  exterior := restored

/-- A good prompt; we'll consider its fixed-prompt reel. -/
abbrev Session (g : Prompt) := g.OK

/-! ### Varying prompt and stress -/

omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma Session.conn {g : Prompt} (s : Session g) {σ} (h : σ ∈ loose) : Connected (load g σ) :=
  preset_connected (s.request h).note.gr (small_preset h)

omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma load_rig :
    RigOn (fun s : Prompt × 𝓡 => load s.1 s.2) (promptSet ×ˢ loose) := by
  intro γ d ok
  have req : Disc (fun z => (γ z).1.request (γ z).2) :=
    d.fst.fst.fst.prodMk (d.fst.fst.snd.prodMk d.snd)
  have v z hz : ((γ z).1.request (γ z).2).OK :=
    Prompt.OK.request (ok z hz).1 (ok z hz).2
  exact preset_disc (Harp.rig_note req v).snd d.snd
    (fun z hz => (v z hz).note.gr) (fun z hz => small_preset (ok z hz).2)

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
  [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma bid_rig : RigOn bid (promptSet ×ˢ loose) :=
  fun _ d ok => (perform_disc (load_rig d ok)
    (fun z h => (Session.conn (ok z h).1 (ok z h).2).valid)).offer

/-! ### Fixed prompt -/

namespace Session
variable {g : Prompt} (s : Session g)
include s

omit [MovingLoop.Wind] [MovingLoop.Room] [Engine] [BankJump] [EngineLaw] [Meter]
  [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma actual {σ} (h : σ ∈ loose) : Actual (load g σ) :=
  preset_actual (s.request h).note.gr (s.request h).near (small_preset h)

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
  [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma take {σ} (h : σ ∈ loose) : Take false false (load g σ) :=
  perform_lit (s.conn h).valid

omit [MovingLoop.Room] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice]
  [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma arc {f : 𝓡 → 𝓡} (d : Disc f) (m : ∀ z, ‖z‖ < 1 → f z ∈ loose) :
    Arc false false (fun z => load g (f z)) where
  disc := (load_rig ((Disc.const g).prodMk d) (fun z h => ⟨s, m z h⟩) : _)
  takes z h := s.take (m z h)
  steady z h b i :=
    ((s.conn (m z h)).phase_sub (s.conn (m 0 (by simp))) b i).trans (by trop [])

theorem prints : (record g).Prints ChamberSolution.charge 1 first id ChamberSolution.fare where
  stamp _ h := ((s.take h).stamp (s.actual h)).mono first_dom le_rfl
  rig b i _ _ _ d m := (cells b i).rig (s.arc d m) _

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
  [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma bid_valid {σ} (h : σ ∈ loose) : BankJump.Valid false (bids g σ) :=
  (s.take h).offer_valid

omit [MovingLoop.Wind] [MovingLoop.Room] [Meter] [Play] [Riff] [EngineSpec]
  [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray]
  [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [PlayPrice] [MalletLaw]
  [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma rig_bids : RigOn (bids g) loose :=
  fun _ d m => bid_rig ((Disc.const g).prodMk d) (fun z h => ⟨s, m z h⟩)

omit [MovingLoop.Room] [Meter] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma safe {I} (win : Gap.Window (base I)) (sub : I ⊆ hours.dom) :
    Safe false Slot.sigWorking (base I) (bids g) :=
  Cavity.safe win (fun p h => ⟨sub h.1, (show ‖p.2‖ < Slot.sigWorking from h.2).le⟩) (Real.exp_pos _)
    (by rw [ChamberSolution.stressUnit_norm]; trop []) (ChamberSolution.disc_loose s.rig_bids)
    (fun z hz => s.bid_valid (by rw [ChamberSolution.stressUnit_norm] at hz; exact hz.le))

omit [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]
  [PlayPrice] [MalletLaw] [MeterLaw] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma warm :
    let B := base longDays
    (Gap.reference B).Good ((record g).vac, (record g).branch) ∧
      Gap.Decays B (record g).vac := by
  let h := s.safe long_window long_dom
  rw [record_vac, record_branch]
  exact ⟨h.good, Safe.decay_ref h⟩

omit [BankGood] [ProtocolLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma sharp : Sharp (base first) (bids g) := by
  intro p hp x
  let hm := ChamberSolution.disk_loose hp.2
  let t := s.take hm
  have sharp :=
    Drive.flux_sharp ((s.conn hm).slowBridge bass_valid)
      t.bank_flux (p.1, x) ⟨first_dom hp.1, trivial⟩
  exact sharp.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (MovingLoop.weight_le _)) (Real.exp_nonneg _))

end Session

/-! ## Surface estimates

We return to a single performance briefly.
-/

namespace Take

variable {slow red : Bool} {l : Load} (t : Take slow red l)
include t

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [Choir.Law] [PagesTheory] [DriftLaw] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw]

lemma rise_cost (i) {x} (hx : x ∈ skin.dom) :
    ‖SingleStress.rise l i x‖ ≤ scalePowerNorm (-0.8) := by
  rw [t.rise_at _ hx, norm_algebraMap']
  exact ((RefGood.match_bank t.offer_valid hx.1 i (x.2, 0)).1.trans
    (mul_le_of_le_one_left (Real.exp_nonneg _) (MovingLoop.Room.r_upper _))).trans (by trop [])

lemma dt_rise (i) {x} (hx : x ∈ skin.dom) (early : x.1 ≤ ChargingGeometry.join) :
    ‖TrigonometricField.dt (SingleStress.rise l i) x‖ ≤ scalePowerNorm (-0.8) := by
  have tempo : tempo false x.1 ≤ 1 := by
    apply inv_le_one_of_one_le₀
    calc 1 = ‖1 - ChargingGeometry.join‖ := by
              rw [show (1 : 𝓡) - ChargingGeometry.join = 1/2 by norm_num [ChargingGeometry.join]]
              simp
         _ ≤ ‖1 - x.1‖ := AsymptoticField.norm_mono
           (by norm_num [ChargingGeometry.join]) (sub_le_sub_left early _)
  exact (pd_promote tempo_ok (t.rise_clean i).time hx (fun _ _ => t.rise_cost i)).trans
    (mul_le_of_le_one_right (Real.exp_nonneg _) tempo)

lemma dx_rise (i) {x} (hx : x ∈ skin.dom) :
    ‖TrigonometricField.dz (SingleStress.rise l i) x‖ ≤ scalePowerNorm (-0.8) * ‖MovingLoop.g x‖ :=
  pd_promote space_ok (t.rise_clean i).space hx (fun _ _ => t.rise_cost i)

end

omit [ProtocolLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw]
  [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma velocity_surface (s : Shore) :
    s.test.displacement l Frame.et +
      s.test.val (u l) • s.test.displacement l Frame.ez =
        s.test.imposed l + s.test.induced l := by
  have z : s.test.Reads (w l) 0 := by
    rw [Test.Reads, ← s.ev, t.mute s.endpt, map_zero, map_zero, map_zero]
  rw [← t.crossing s.test, z.val, zero_smul, add_zero]

end Take

/-! ### Slice-to-joint calculus

To compute the joint derivatives in time or space here we can use a
formula differentiating per slice (i.e., at fixed stress), once we
have full regularity.
-/

/-- Scope for calculation at a point on the surface. -/
structure Box where
  p : Gap.Panel
  x : 𝓡
  ok : p ∈ base first

namespace Box

variable (b : Box)

abbrev σ := b.p.2
abbrev here := (b.p.1, b.x)
abbrev here' := (b.p, b.x)
abbrev shore : Shore := ⟨.inner, (b.here, 0), first_dom b.ok.1⟩
abbrev test := b.shore.test
omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory]
  [DriftLaw] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma mem : b.σ ∈ loose := ChamberSolution.disk_loose b.ok.2
omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory]
  [DriftLaw] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma nhds : (base first) ×ˢ univ ∈ 𝓝 b.here' :=
  (first_window.op.isOpen.prod isOpen_univ).mem_nhds ⟨b.ok, trivial⟩

abbrev lift (d : SkinPt) := ((d.1, (0 : 𝓡)), d.2)
abbrev slice (x : SkinPt) := ((x.1, b.σ), x.2)

abbrev vary (x : SkinPt) (h : x.1 ∈ first) : Box :=
  ⟨(x.1, b.σ), x.2, h, b.ok.2⟩

omit [MovingLoop] [MovingLoop.Wind] [MovingLoop.Room] [Engine] [Protocol] [BankJump]
  [EngineLaw] [Meter] [Choir] [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet]
  [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw]
  [ProtocolLaw] [PlayPrice] [MalletLaw] [MeterLaw] [Reference] [RefGood] [Choir.Law] [PagesTheory]
  [DriftLaw] [Capacity] [Harp] [HarpOK] [Tune] [TuneOK] [Pedal] [Score] [PedalLaw] in
lemma derivative {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
    [NormedSpace 𝓡 Y] {F : Gap.Panel × 𝓡 → Y} (r : RegularOn F ((base first) ×ˢ univ))
    {d f y} (j : HasRegularDerivAlongAt b.here d f y)
      (e : ∀ x : SkinPt, x.1 ∈ first → F (b.slice x) = f x) :
    dirDerivWithin univ (lift d) F b.here' = y := by
  have path : HasRegularDerivAlongAt b.here d b.slice (lift d) :=
    (HasRegularDerivAlongAt.id.fst.prod (.const _)).prod HasRegularDerivAlongAt.id.snd
  refine (path.after F (r.regAt b.nhds)).eqn.symm.trans ?_
  refine Eq.trans ?_ j.eqn
  apply dirDerivWithin_congr_near
  have op : Prod.fst ⁻¹' first ∈ 𝓝 b.here :=
    (ChamberSolution.open_first.isOpen.preimage continuous_fst).mem_nhds b.ok.1
  filter_upwards [op] with x hx using e x hx

end Box

/-! ## Inner bank drift -/

namespace Session
variable {g : Prompt} (s : Session g)
include s

section

omit [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected] [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw] [MalletLaw] [RefGood] [Choir.Law] [PagesTheory] [DriftLaw]

lemma offset_rise (b : Box) :
    offset g b.here' = Cavity.rise (bids g b.σ) .inner b.here :=
  (s.take b.mem).rim_height .inner b.shore.hn

lemma offset_slice (b : Box) :
    offset g b.here' = cre (SingleStress.rise (load g b.σ) .inner b.here) := by
  rw [s.offset_rise, (s.take b.mem).rise_at .inner b.shore.skin, cre_ofReal]
  rfl

lemma position (b : Box) :
    surface g b.here' = b.test.pos (load g b.σ) := by
  change MovingLoop.chart (b.here, offset g b.here') = _
  rw [s.offset_rise, Test.pos, (s.take b.mem).bank_arg]
  rfl

lemma period {p} (h : p ∈ base first) : Function.Periodic (fun x => offset g (p, x)) 1 := by
  intro x
  refine (s.offset_slice ⟨p, x+1, h⟩).trans (Eq.trans ?_ (s.offset_slice ⟨p, x, h⟩).symm)
  let b : Box := ⟨p, x, h⟩
  have e := ((s.take b.mem).rise_clean .inner).period (p.1, x)
  rw [show Frame.ez = ((0, 1) : SkinPt) from rfl, Prod.mk_add_mk, add_zero] at e
  exact congrArg cre e

lemma join (b : Box) (h : b.p.1 = ChargingGeometry.join) : offset g b.here' = 0 := by
  rw [s.offset_rise]
  change MovingLoop.height ((b.p.1, b.x), cre ((perform (load g b.σ)).yi (b.p.1, b.x))) = _
  rw [h, (s.take b.mem).anchor.join, map_zero, MovingLoop.height_zero]

end

/-- Joint regularity follows by reading offset off the now printed
reel: the archive proves the general cell result `Prints.reg` by
analyticity of printed reels. -/
lemma offset_reg : RegularOn (offset g) ((base first) ×ˢ univ) := by
  let f : Gap.Panel × 𝓡 → 𝓡 × ChamberSolution.Site := fun x =>
    (x.1.2, ((((x.1.1, x.2), 0), 0), Strip.lf.start))
  have r : RegularOn f ((base first) ×ˢ univ) :=
    RegularOn.id.fst.snd.prod
      ((((RegularOn.id.fst.fst.prod RegularOn.id.snd).prod (.const _)).prod
        (.const _)).prod (.const _))
  have h := (s.prints.reg ChamberSolution.open_first.isOpen .inner .lf).comp r
    (fun _ h => ⟨h.1.2, h.1.1, zero_mem_yBand, Strip.lf.start_mem⟩)
  exact h.fst.fst.snd.snd.fst

lemma offset_dirDerivWithin (b : Box) (d) :
    dirDerivWithin univ (Box.lift d) (offset g) b.here' =
      cre (TrigonometricField.pd d (SingleStress.rise (load g b.σ) .inner) b.here) := by
  let f := SingleStress.rise (load g b.σ) .inner
  have j : HasRegularDerivAlongAt b.here d f (TrigonometricField.pd d f b.here) :=
    ⟨f.reg.regAt (skin.isOpen.mem_nhds b.shore.skin),
      (TrigonometricField.pd_apply _ _ b.shore.skin).symm⟩
  exact b.derivative s.offset_reg (j.clm cre)
    (fun x h => s.offset_slice (b.vary x h))

lemma surface_reg : RegularOn (surface g) ((base first) ×ˢ univ) :=
  MovingLoop.regular_chart.comp ((RegularOn.id.fst.fst.prod RegularOn.id.snd).prod s.offset_reg)
    (fun _ _ => trivial)

lemma surface_dirDerivWithin (b : Box) (d) :
    dirDerivWithin univ (Box.lift d) (surface g) b.here' =
      b.test.displacement (load g b.σ) ((d, 0), 0) := by
  have p : HasRegularDerivAlongAt b.here d b.shore.endpt.pt ((d, 0), 0) :=
    (HasRegularDerivAlongAt.id.prod (.const _)).prod (.const _)
  exact b.derivative s.surface_reg
    (HasRegularDerivAlongAt.comp (f := b.shore.endpt.pt) ((s.take b.mem).position_cd b.test _) p)
    (fun x h => s.position (b.vary x h))

lemma kin (b : Box) :
    dirDerivWithin univ (Box.lift (1, 0)) (surface g) b.here' +
      b.test.val (u (load g b.σ)) • dirDerivWithin univ (Box.lift (0, 1)) (surface g) b.here' =
      MovingLoop.u (b.p.1, surface g b.here') +
        Gap.restrictMeridian ((family (bids g)).2 .inner
          (b.p, Gap.coord (b.x, 0) (offset g b.here'))).2 := by
  rw [s.surface_dirDerivWithin, s.surface_dirDerivWithin, s.position, s.offset_rise]
  refine ((s.take b.mem).velocity_surface b.shore).trans (congrArg₂ _ rfl ?_)
  change _ = Gap.restrictMeridian (water (load g b.σ) b.shore).2
  rw [((s.take b.mem).water_match b.shore).2, show b.shore.n.a = 0 from rfl]
  simp [Gap.restrictMeridian, MovingLoop.rev]

lemma drift : Gap.Drift (base first) (family (bids g)) (offset g) where
  reg := s.offset_reg
  period := s.period
  initial hp e x := s.join ⟨_, x, hp⟩ e
  small {p} hp _ x := by
    let b : Box := ⟨p, x, hp⟩
    change ‖offset g b.here'‖ ≤ _
    rw [s.offset_slice]
    exact (norm_cre_le _).trans ((s.take b.mem).rise_cost _ b.shore.skin)
  time {p} hp e x := by
    let b : Box := ⟨p, x, hp⟩
    change ‖dirDerivWithin univ (Box.lift (1, 0)) _ b.here'‖ ≤ _
    rw [s.offset_dirDerivWithin]
    exact (norm_cre_le _).trans ((s.take b.mem).dt_rise _ b.shore.skin e)
  space {p} hp _ x := by
    let b : Box := ⟨p, x, hp⟩
    change ‖dirDerivWithin univ (Box.lift (0, 1)) _ b.here'‖ ≤ _
    rw [s.offset_dirDerivWithin]
    exact (norm_cre_le _).trans ((s.take b.mem).dx_rise _ b.shore.skin)
  kin hp _ x := ⟨_, s.kin ⟨_, x, hp⟩⟩

/-! ## Closing the prelude -/

lemma calf : Calf (base first) (bids g) (offset g) (restored g) :=
  Classical.epsilon_spec
    (Safe.calf (s.safe first_window first_dom) s.drift)

end Session

attribute [local instance] prelude

omit [Play] [Riff] [EngineSpec] [Layout] [Skyline] [Mallet] [ChargingGeometry.Selected]
  [ChargingGeometry.Ray] [Finale] [BankGood] [SkylineLaw] [ProtocolLaw]
  [PlayPrice] [MalletLaw] [MeterLaw] [Choir.Law] [PagesTheory] [DriftLaw] in
lemma bottle : PreludeLaw where
  connected hp _ h := Session.conn hp h
  actual hp _ h := Session.actual hp h
  reel _ _ := rfl
  rig_bid := bid_rig
  valid_bid _ h := Session.bid_valid h.1 h.2
  warm := Session.warm

lemma safety : ChamberSolution.PreludeSafety where
  good {p} hp :=
    let s : Session p := hp
    ⟨bids p, s.safe first_window first_dom, s.calf, record_branch _, record_vac _, s.sharp⟩
  rig_vac t ht x hx := by
    have : PreludeLaw := bottle
    exact ((RefGood.rig false (first_dom ht) hx).comp PreludeLaw.rig_bid PreludeLaw.valid_bid).mono
      fun _ h => ⟨h.1, ChamberSolution.disk_loose h.2⟩

end HarmonicTransfer.SingleStress

end

end OAI.MathematicalPhysics.NavierStokes
