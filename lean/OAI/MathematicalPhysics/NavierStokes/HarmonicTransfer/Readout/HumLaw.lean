module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Readout.ReadoutStep
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SingleStressBasic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapBeam
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChamberSolution.ProofInk
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FreeFlightSignal.Pricing.ReceptionOfMomentSignal
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates
import OAI.Analysis.AsymptoticField.Length

/-!
# The interior hum law

On the quiet part of the charging era we have

* the quiet observable formula on the physical film and the resulting
  bounds from the quiet interior solution;
* small film volume, for the energy argument.

Here we get these from the archive, i.e., the correspondence with the
charging reel, and estimates from the charging construction.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.StandardScale
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Readout

open Analysis.AsymptoticField Set Filter ChamberSolution LayerCharging ThroughLayer Slot
open scoped Matrix Topology FastPack

section

variable [Scale]

/-! ## Preliminary geometry -/

section
open PhysicalLayer hiding Spot
open MovingLoop (rev)
open Cavity (az)

lemma cd_az (s : Spot) :
    HasRegularDerivAlongAt s (ax 1) (fun z => az (z.2 1)) (-rev (s.2 1) (1, 0)) := by
  have ha : HasRegularDerivAlongAt s (ax 1)
    (fun z => z.2 1) 1 := HasRegularDerivAlongAt.id.snd.apply 1
  refine HasRegularDerivAlongAt.pi (f := fun i (z : Spot) => az (z.2 1) i) ?_
  intro i; fin_cases i
  · exact ha.csin.neg.of_eq (by simp [rev])
  · exact ha.ccos.of_eq (by simp [rev])
  · exact (HasRegularDerivAlongAt.const 0).of_eq (by simp [rev])

lemma unit (a) {p : Meridian.Plane} (hp : 0 < p.1) :
    PhysicalLayer.unitVec (swivel (rev a p)) = az a := by
  rw [SingleStress.swivel_rev]
  change (clen _)⁻¹ • _ = _
  rw [clen_smul, abs_of_pos hp, clen, Cavity.az_dot, csqrt_one, mul_one,
    inv_smul_smul₀ hp.ne']

lemma normal {M : Slab} {t z} (A : Hoop) (hr : RegularAt M.Y (t, z))
    (hy : M.Y (t, z) = rev (z 1) A.pos)
    (hx : dirDerivWithin univ (ax 0) M.Y (t, z) = rev (z 1) A.tangent)
    (ha : dirDerivWithin univ (ax 1) M.Y (t, z) = swivel (M.Y (t, z))) :
    surface (sectionY M t) z = rev (z 1) A.normal := by
  have d (i) : dirDerivWithin univ (asymptoticUnitVec i)
    (sectionY M t) z = dirDerivWithin univ (ax i) M.Y (t, z) :=
    hr.dirDerivWithin_right _
  rw [surface, d, d, hx, ha, hy, SingleStress.swivel_rev, map_smul,
    ← smul_neg, cross_anticomm, Cavity.az_cross_rev, ← Cavity.rev_smul]
  simp [Hoop.normal]

end

section
open MovingLoop Meridian
wvariable MovingLoop.Room

def flange (n : Node) (h : 𝓡) := g n.1 * areaY (n.1, h)

/-- Height primitive of the volume density. -/
lemma area_jac (n : Node) :
    Regular (flange n) ∧ ∀ h, dirDerivWithin univ 1 (flange n) h = charge.jac n h := by
  have r : Regular (fun h => areaY (n.1, h)) :=
    Sheet.regular_area.after ((RegularOn.const n.1).prod .id)
  refine ⟨(RegularOn.const _).mul r, fun h => ?_⟩
  unfold flange
  rw [(r.regAt Filter.univ_mem).cdr.dirDerivWithin_const_mul,
    (Sheet.regular_area.regAt Filter.univ_mem).dirDerivWithin_right,
    dirDerivWithin_areaY, mul_div_cancel₀ _ (g_pos _).ne']
  rfl

wvariable EngineLaw EngineSpec SingleStress.EulerLaw

lemma rim_area {l : Load} (v : Valid false false l)
    (n : Node) (hn : n.t ∈ LayerCharging.hours.dom) (i : Side) :
    flange n ((SingleStress.pic l).rim i n).h =
      g n.1 * cre (Cavity.bank (perform l).offer i n.1) := by
  rw [flange, (SingleStress.EulerLaw.exact v).rim_height i hn, Cavity.rise]
  refine congrArg (g n.1 * ·)
    (areaY_height (w := (n.1, cre (Cavity.bank (perform l).offer i n.1))) ?_)
  cases i
  · exact (perform_lit v).anchor.inner.areaTube ⟨hn, trivial⟩
  · exact (perform_lit v).coda.outer.areaTube ⟨hn, trivial⟩

end

/-! ## Interior profile and observable -/

section
variable [Params] [FarApart] [MovingLoop] [MovingLoop.Wind] [Choir] [Protocol]

def hoop (a : FreeFlightSignal.Site) (σ : 𝓡) : Hoop where
  pos := a.pos
  tangent := a.tangent
  vel := a.vel
  mass := a.mass
  load := σ * a.threadSq

/-- Candidate profile from sampling the charging log. -/
def rings (d : LayerCharging.Log) (t : 𝓡 × 𝓡) : Profile :=
  fun x b i y q => hoop (FreeFlightSignal.site d (t.1, x) b i y q) t.2

lemma rings_tone (d : LayerCharging.Log) (t : 𝓡 × 𝓡) (k : ℕ) :
    tone (rings d t) k = FreeFlightSignal.signal d t.2 k t.1 := by
  simp only [tone, tally, Hoop.field_grad, Hoop.edge_grad]
  rfl

variable [Capacity] [Engine] [Pedal] [Tune] [Harp]

def pitch (p : Prompt) (σ : 𝓡) : ℕ → 𝓡 → 𝓡 :=
  FreeFlightSignal.signal (perform (SingleStress.load p σ)) σ

lemma pitch_jet [FreeFlightSignal.QuietLaw] [TuneOK] [HarpOK]
    {p : Prompt} (hp : p.OK) {σ s} (hσ : σ ∈ disk) (hs : s ∈ hum) {k} (hk : k ∈ Icc 1 degree) :
    JetBound (Match.steps Match.emitRate) (pitch p σ k) s costTop := by
  have hl : ‖σ‖ ≤ sigLoose := disk_loose hσ
  have ht : s ≤ 1 - 2 / 3 * t0 :=
    (mem_Iio.mp hs.1.2).le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (by norm_num) t0_pos.le) _)
  refine ((FreeFlightSignal.jet_signal (hp.request hl).note.gr (hl.trans (by trop [])) k hk s
    ⟨(mem_Ioi.mp hs.2).le, ht⟩).mono_set ?_).mono ?_
  · intro v hv; change ‖v‖ ≤ _ at hv ⊢
    exact hv.trans (by trop [])
  · trop []

end

/-! ## Reading the archive -/

open Report (left)
open ReportLaw (news)
open SingleStress (site load)

variable [Params] [Capacity]
variable {p : Prompt} (hp : p.OK) {σ s : 𝓡}
include hp

section
wvariable AnnalsLaw NearlyInternal.ColKernelTheory

lemma curl (hs : s ∈ hum) (hσ : σ ∈ disk) :
    ccurl univ (velocity p σ s) = (Annals.layer p (s, σ)).ω :=
  (AnnalsLaw.historic hp).toEvolving.ccurl_b ⟨first_hours hs.1, hσ⟩

end

wvariable ReportLaw

lemma base_mem (hs : s ∈ hum) (hσ : σ ∈ disk) : (s, σ) ∈ (left p).base := by
  rw [(news hp).leftHead.base]
  exact ⟨hs.1, hσ⟩

wvariable SingleStress.PreludeLaw

lemma date {t} (ht : t ∈ (left p).base) :
    t.1 ∈ LayerCharging.hours.dom ∧ Valid false false (load p t.2) := by
  rw [(news hp).leftHead.base] at ht
  exact ⟨SingleStress.first_dom ht.1,
    (SingleStress.PreludeLaw.connected hp _ (disk_loose ht.2)).valid⟩

/-! ## Physical volume late in the interval

The integral of the absolute Jacobian in height is
the metric factor times the width in area.
-/

wvariable MovingLoop.Room EngineLaw EngineSpec

section
open MovingLoop
variable [SingleStress.EulerLaw]

lemma width (n : Node) {σ} (hb : (n.t, σ) ∈ (left p).base) :
    intervalIntegral 0 (left p).top (fun q => |(left p).J ((n.t, σ), n.atHeight q)|) =
      g n.1 * cre ((perform (load p σ)).offer.1.2 n.1) := by
  obtain ⟨hn, v⟩ := date hp hb
  have d := (news hp).firstEra.toDisplays
  refine (intervalIntegral_congr (fun q hq => abs_of_neg
    (d.neg ((n.t, σ), n.atHeight q)
      ⟨hb, core_sub (news hp).direct.toAtlas (a := n.atHeight q) hq⟩))).trans ?_
  rw [d.integral hb _ (area_jac n).1 (area_jac n).2, SingleStress.PreludeLaw.reel,
    rim_area v n hn, rim_area v n hn,
    Cavity.bank, Cavity.bank, TrigonometricField.add_apply,
    map_add, mul_add, add_sub_cancel_left]

lemma shell_small {t} (hb : t ∈ (left p).base) (ht : ChargingGeometry.join ≤ t.1) :
    HasSmallVolume ((left p).shell t.2 t.1) := by
  intro f hf hs M hM hi
  refine (space_le (news hp).direct.toAtlas hb hf hs hM hi
    (g := fun x => g (t.1, x)) (H := thin)
    (regular_g.ni.after ((NearlyInternalOn.const _).prod .id)) (fun x => (g_pos _).le)
    (Real.exp_pos _).le (fun x y => ?_)).trans ?_
  · obtain ⟨hn, v⟩ := date hp hb
    have h := (perform_lit v).coda.width (t.1, x) ⟨hn, trivial⟩
    rw [weight_eq, Room.neck_product (p := (t.1, x)) ht, inv_one, one_mul] at h
    refine (congrArg norm (width hp ((t.1, x), y) hb)).trans_le ?_
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_cre_le _).trans h) (norm_nonneg _)
  · have per : (left p).period = 1 := (news hp).firstEra.period
    rw [norm_mul, norm_ofNat_col, norm_cpi, per,
      show intervalIntegral 0 1 (fun x => g (t.1, x)) = len t.1 from rfl, Room.len_neck ht,
      one_mul, one_mul, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (by unfold thin; trop []) hM

end

/-! ## Circling

Verify correspondence on the slab. Use the estimates on the
site, in particular positivity of radius. Thus strings give a
purely radial tension with the required thread weight.
-/

wvariable MeterLaw PlayPrice
variable {r : Spot} {k : StripGridPoint}

open FreeFlightSignal.Pricing in
omit [PlayPrice] in
lemma bounds_at_pin (hr : r ∈ (left p).full) (hk : k.Covers (r.2 2)) :
    0 < (site (load p r.1.2) k r).pos.1 ∧ ‖(site (load p r.1.2) k r).vel‖ ≤ scalePowerNorm 1.02 := by
  have h := perform_lit (date hp hr.1).2
  have a : Receives _ _ _ _ (site (load p r.1.2) k r) :=
    ⟨h.work _ _, SingleStress.seat_ok (news hp).firstEra.toDisplays hr hk⟩
  refine ⟨?_, a.speed.trans (by trop [])⟩
  rw [← chart]
  exact MovingLoop.pos_chart (MovingLoop.height_mem (MovingLoop.offY_mem a.tube))

wvariable SkylineLaw ProtocolLaw SingleStress.CurlLaw

omit [PlayPrice] in
/-- Weighted radial direction. -/
lemma tension (hr : r ∈ (left p).full) (hk : k.Covers (r.2 2)) :
    (left p).tension r =
      (site (load p r.1.2) k r).threadSq • -MovingLoop.rev (r.2 1) (1, 0) := by
  have mass : (site (load p r.1.2) k r).threadSq = (left p).a (r.2 2) ^ 2 := by
    have d := (news hp).firstEra.toDisplays
    change cre (thread k.block k.strip (SingleStress.seat k r)) = _
    rw [thread_apply _ _ (SingleStress.seat_ok d hr hk), ← map_pow, cre_ofReal, d.a, root_eq _ hk]
    rfl
  have hu : PhysicalLayer.unitVec ∘ (left p).strand =ᶠ[𝓝 r] fun z => Cavity.az (z.2 1) := by
    filter_upwards [(news hp).direct.fullOpen.mem_nhds hr] with z hz
    have cov := readPin_covers (z.2 2)
    have u := (news hp).charging hp hz cov
    rw [Function.comp_apply, PhysicalLayer.Trial.strand, u.angular,
      show ((0, asymptoticUnitVec 1) : PhysicalLayer.Spot) = PhysicalLayer.ax 1 from rfl, u.spin, u.Y]
    exact unit _ (hp := (bounds_at_pin hp hz cov).1)
  rw [mass, PhysicalLayer.Trial.tension, ((news hp).charging hp hr hk).angular,
    dirDerivWithin, hu.fderivWithin_eq_of_nhds]
  exact congrArg (_ • ·) (cd_az r).eqn

variable [AnnalsLaw] [VJet.ColPotential] [NearlyInternal.ColKernelTheory]

section

variable (hs : s ∈ hum) (hσ : σ ∈ disk)
include hs hσ

omit [PlayPrice] in
/-- Full hoop correspondence (any choice of covering pin) and speed bound. -/
lemma reading {z} (hz : ((s, σ), z) ∈ (left p).film) (hk : k.Covers (z 2)) :
    (hoop (site (load p σ) k ((s, σ), z)) σ).Fits
      (left p).toSlab (s, σ) (velocity p σ s) (driving p σ s) z ∧
      ‖velocity p σ s ((left p).Y ((s, σ), z))‖ ≤ scalePowerNorm 1.02 := by
  have n := (news hp).leftHead
  have hr := n.filmFull hz
  have q := (news hp).charging hp hr hk
  have hh := hush hp hs
  have hb : velocity p σ s ((left p).Y ((s, σ), z)) =
      MovingLoop.rev (z 1) (site (load p σ) k ((s, σ), z)).vel := by
    refine Eq.trans ?_ (q.vel (mem_Ioi.mp hs.2).le)
    have base : (s, σ) ∈ (left p).base := hz.1
    rw [← n.vel _ hz, PhysicalLayer.Slab.place, n.H ((s, σ), _)
      ⟨base, trivial⟩, hh, Pi.zero_apply, zero_add]
    rfl
  refine ⟨⟨q.Y, ?_, hb, ?_, ?_⟩, ?_⟩
  · rw [abs_of_neg ((news hp).firstEra.neg _ hr), q.J, neg_neg]; rfl
  · exact normal _ (n.reg hr) q.Y q.dY q.spin
  · rw [driving, drive, hh, Pi.zero_apply, zero_add, curl hp hs hσ, n.force _ hz,
      tension hp hr hk, smul_smul, smul_neg]
    rfl
  · rw [hb, Gap.rev_norm]
    exact (bounds_at_pin hp hr hk).2

omit [PlayPrice] in
lemma circling :
    Circling (left p).toSlab (s, σ) (velocity p σ s) (driving p σ s)
      (rings (perform (load p σ)) (s, σ)) := by
  have d := (news hp).firstEra.toDisplays
  have n := (news hp).leftHead.toAtlas
  have hb := base_mem hp hs hσ
  refine ⟨n, hb, d.top, d.period, fun _ hz => (d.neg _ ⟨hb, core_sub n hz⟩).le,
    ?_, fun hz hk => (reading hp hs hσ hz hk).1⟩
  intro x hx
  have hz := (news hp).leftHead.zero ((s, σ), x) (PhysicalLayer.Slab.vacuum_of_outside hb hx)
  refine ⟨drive_zero _ hz, ?_⟩
  rw [curl hp hs hσ, Raw.ω, hz]; rfl

end

/-! ## Consequences -/

omit [PlayPrice] in
lemma hums [TuneOK] [HarpOK] [FreeFlightSignal.QuietLaw] (hσ : σ ∈ disk) :
    Humming (velocity p σ) (driving p σ) := by
  refine ⟨pitch p σ, fun s hs => ?_, fun _ hs _ hk₁ hk₂ => pitch_jet hp hσ hs ⟨hk₁, hk₂⟩⟩
  exact ⟨_, _, _, circling hp hs hσ, funext (rings_tone _ _)⟩

omit [PlayPrice] in
lemma concentrated [BeamLaw] [SingleStress.EulerLaw] (hσ : σ ∈ disk) (hs : s ∈ hum) :
    Concentrated (velocity p σ s) := by
  have ht := (mem_Ioi.mp hs.2).le
  have hb := base_mem hp hs hσ
  refine ⟨_, shell_small hp hb
    ((show ChargingGeometry.join ≤ (13 / 20 : 𝓡) by norm_num [ChargingGeometry.join]).trans ht),
    ?_, fun _ hx => (BeamLaw.mild hp _ ⟨hs.1, hσ⟩ _ hx).1⟩
  intro x hx
  obtain ⟨z, hz, rfl⟩ := PhysicalLayer.Slab.mem_shell.mp hx
  exact (reading hp hs hσ hz (readPin_covers _)).2

end

public theorem humStep
    [NearlyInternal.ColKernelTheory] [HarmColAlgebra] :
    WStep (FarApart AnnalsLaw ReportLaw BeamLaw
      SingleStress.PreludeLaw SingleStress.CurlLaw
        SingleStress.EulerLaw SkylineLaw ProtocolLaw EngineLaw
      MeterLaw PlayPrice EngineSpec FreeFlightSignal.QuietLaw
      MovingLoop.Room TuneOK HarpOK)
      (: HumLaw) := by
  filter_upwards
  intros
  exact ⟨fun hp => hums hp, fun hp => concentrated hp⟩

end HarmonicTransfer.Readout

end

end OAI.MathematicalPhysics.NavierStokes
