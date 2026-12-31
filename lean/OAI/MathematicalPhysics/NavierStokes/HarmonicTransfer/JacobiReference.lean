module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Route
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Spin.SectionDataInPhaseGauge
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BroadInversion.Transfer
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.InnerPressureAndFaces
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.WakeRegularityTiers
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayoutElasticDrive
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.OpVert

/-!
# The Jacobi reference background

Checks that the nominal Engine bundles and geometry satisfy the
hypotheses in the Jacobi moment law (Paper II A10). Here the wake
regularity upgrade in tiers is converted to joint jets; we have also
kept a unit rate in y through all Engine operations.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer
open Analysis.AsymptoticField ElasticDrive Ride Packet
open scoped FastPack

variable [Scale]

/-- Jet for a coefficient, if packet price is preserved by
differentiation in the given directions. -/
public theorem Packet.jet_closed {X : Type} {X₀ : ℕ → Type}
    [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
    {a : Tile X} {u : Packet a} {i : Label} {x} {P : Set X} {k : ℝ}
    (good : Packet a → Prop) (hu : good u)
    (step : ∀ f, good f → ∀ v ∈ P, good (pd v f))
    (base : ∀ f, good f → ‖f i x‖ ≤ k) (hx : x ∈ a.dom) :
    JetBound P (u i) x k := by
  refine ⟨((u i).jet hx).reg, fun vs hv => ?_⟩
  rw [← TrigonometricField.pds_apply _ _ hx]
  suffices ∃ f, good f ∧ f i = TrigonometricField.pds vs (u i) by
    obtain ⟨f, h, e⟩ := this
    rw [← e]
    exact base f h
  induction vs with
  | nil => exact ⟨u, hu, rfl⟩
  | cons v vs ih =>
    rw [List.forall_mem_cons] at hv
    obtain ⟨f, h, e⟩ := ih hv.2
    exact ⟨_, step f h v hv.1, congrArg (TrigonometricField.pd v) e⟩

namespace BroadInversion

private theorem wake {z : 𝓡} (hz : Bs/4 < z) : z ∈ wakeT := by
  have hp : 0 < Bs/4 := div_pos (cpowN_pos _) (by norm_num)
  exact ⟨(show ‖B‖ < ‖Bs/4‖ by rw [norm_div, norm_ofNat_col, div_one]; tfast).trans_le
    (norm_mono hp.le hz.le), hp.trans hz⟩

/-! ### The y derivative preserves tier -/

section
variable {f : Ypk} {n : ℕ} {k : ℝ}

private theorem tier_y (h : Tier n f k) (hy : f.YRate) :
    Tier n (pd (0,1) f) k := by
  have b {f : Ypk} {n k} (h : Tier n f k) (hy : f.YRate) : Tier 0 (pd (0,1) f) k := by
    refine Tier.mk₀ h.nonneg (h.macro.pd _) (fun x hx hw i => ?_)
    have hr : TrigonometricField.RateAt (0,1) 1 (f i) x k :=
      (hy i).promote yRateOK hx fun t _ ht => by
        have htw : x + t • ((0,1) : BandPt) ∈ Column wakeT := by
          change (x.1 + t • 0).2 ∈ wakeT
          rw [smul_zero, add_zero]
          exact hw
        have hh := h.bound _ ht htw i
        rwa [Cost.eval_const] at hh
    rw [Cost.eval_const]
    exact hr.pd.val.trans (mul_one _).le
  induction n generalizing f k with
  | zero => exact b h hy
  | succ n ih =>
    apply (b h hy).promote
    change Tier _ (dz _) _
    rw [pd_comm]
    exact ih h.spend (hy.dz yRateOK)

private theorem tier_cap (h : Tier (n+1) f k) (hy : f.YRate)
    {v : BandPt} (hv : v ∈ Jac.macroCap) : Tier n (pd v f) k := by
  have factor {a : 𝓡} (ha : ‖a‖ ≤ ‖v.1‖) : ‖a‖ * (‖sig‖ * k) ≤ k := by
    rw [← mul_assoc]
    refine mul_le_of_le_one_left h.nonneg ?_
    exact (mul_le_mul_of_nonneg_right (ha.trans hv.1) (norm_nonneg _)).trans (by tfast)
  have e : v =
      v.1.1 • (Frame.et : BandPt) + v.1.2 • Frame.ez + v.2 • (0,1) := by
    change v = v.1.1 • (((1,0),0) : BandPt) + v.1.2 • (((0,1),0) : BandPt) + v.2 • (0,1)
    ext <;> simp
  rw [e, pd_add_dir, pd_add_dir, pd_smul_dir, pd_smul_dir, pd_smul_dir]
  exact (((h.prev.dt.smul _).mono (factor (norm_fst_le _))).add_same
    ((h.spend.smul _).mono (factor (norm_snd_le _)))).add_same
    (((tier_y h.prev hy).smul _).mono (mul_le_of_le_one_left h.nonneg hv.2))

private theorem asSlow (h : ∀ n, Tier n f k) (hy : f.YRate) :
    Jac.AsSlow (playY f) (f 0) k := by
  refine ⟨(f 0).reg, fun x hx => ?_, fun x hx hz => ?_⟩
  · apply Packet.jet_closed (fun g : Ypk => (∀ n, Tier n g k) ∧ g.YRate) ⟨h, hy⟩ _ _ hx.1
    · exact fun g hg v hv => ⟨fun _ => tier_cap (hg.1 _) hg.2 hv, hg.2.pd _ yRateOK⟩
    · intro g hg
      simpa only [Cost.eval_const] using (hg.1 0).bound x hx.1 (wake hx.2) 0
  · change deckY.play f x = _
    rw [← (deckY.hasSum_play_apply f hx).tsum_eq, tsum_eq_single 0]
    · simp
    · intro i hi
      rw [(h 0).macro.wake_zero hi (deckY.dom hx) (wake hz), mul_zero]

private abbrev start (x : BandPt) := ((Time.start,x.1.2),x.2)

private theorem start_mem {x : BandPt} (hx : x ∈ ySlab.dom) : start x ∈ ySlab.dom :=
  ⟨⟨Time.start_mem, trivial⟩, hx.2⟩

private theorem early (h : Silent f) {x : BandPt} (hx : x ∈ ySlab.dom)
    (he : Early x.1.1) : f 0 x = f 0 (start x) :=
  (h _ _ hx he).trans (h _ _ (start_mem hx) early_start).symm

private theorem playing_slow (h : ∀ n, Tier n f k) (hy : f.YRate) (hs : Silent f) :
    Jac.Slow (playY f) k :=
  ⟨_, asSlow h hy, fun _ hx => early hs hx.1⟩

end

/-! ### Background data for a Jacobi bundle -/

private theorem shore (b) :
    majorant b qBand.lo = 0 ∧ majorant b qBand.hi = 0 := by
  have hh : ‖D‖ ^ 2 / ‖K‖ < 1 := by tfast
  have test (q : 𝓡) (h : 1 ≤ ‖q - 1‖) (h' : 1 ≤ ‖q - 2‖) :
      majorant b q = 0 := by
    rw [majorant, ite_eq_right (hh.trans_le h).not_ge,
      ite_eq_right (fun he => (hh.trans_le h').not_ge he.1)]
  constructor
  · apply test (1/2)
    · rw [show (1/2:𝓡) - 1 = -(1/2) by norm_num, norm_neg, col_half_norm]
    · rw [norm_sub_rev]
      simpa using norm_mono (zero_le_one' 𝓡) (show (1:𝓡) ≤ 2 - 1/2 by norm_num)
  · exact test 4 (by norm_num) (by norm_num)

variable [ElasticDrive.Base] [Vacuum] [GratingSpectrum] [Solver] [Reference]

private def bedRun (s : State) := s.run false
private def bedMass (s : State) (b : Bank) : Qpkt := (s.kit b).m (bedRun s b)
private def bedBundle (s : State) (b : Bank) := playBundle b (s.kit b) (bedRun s b)
private def bed (s : State) (b : Bank) := Jac.base b (s.drive b) (bedBundle s b)

private structure BedGood (s : State) (b : Bank) : Prop extends s.Regular b where
  slow (n) : s.Slow n
  face : BoreBounds.Face false .narrow s b
  ride : Ride.Good false .narrow (majorant b) (s.kit b) (bedRun s b)
  kit_real : (s.kit b).All ElasticDrive.IsReal
  real : (bedRun s b).All ElasticDrive.IsReal
  bundle : Bundle.Good .narrow b (s.drive b) (bedBundle s b)

namespace BedGood

omit [Reference] in
private theorem bed_C (s : State) (b : Bank) :
    (bed s b).C = playQ (2 * (s.kit b).Y) := by
  have he : (s.kit b).Y = liftQ (s.Y b) := (map_add liftQ _ _).symm
  change 2 * TrigonometricField.fst (playY (s.Y b)) = _
  have e : playQ (liftQ (s.Y b)) = _ := deckY.play_fst _ _
  rw [he, two_mul, two_mul, map_add, e]

variable {s : State} {b : Bank} (h : BedGood s b)

include h

private theorem mass_bound (i) (x) (hx : x ∈ qSlab.dom) :
    ‖bedMass s b i x‖ ≤ majorant b x.2 := by
  have h := (h.ride.m _ _).plain x hx ⟨ZNear.refl .., QNear.refl _⟩ i
  rwa [Cost.eval_const] at h

private theorem ok : (bed s b).OK := by
  refine Jac.base_ok h.bundle ?_ ?_ (fun x hx => ?_)
  · have hc := (deckQ.norm_play_le _).trans_lt h.ride.ready.near
    change ‖(bed s b).C - 1‖ < 1
    rw [bed_C]
    rwa [map_sub, deckQ.play_one] at hc
  · let f : Qpkt := liftQ (s.dY b)
    have hc : ‖f‖ ≤ BoreBounds.size :=
      (vert_liftQ.norm _).trans h.face.dY.bound.norm_const
    have e : playQ f = (bed s b).z := deckY.play_fst _ _
    change ‖TrigonometricField.dz (bed s b).z‖ < _
    have e' : playQ (dz f) = TrigonometricField.dz
      (playQ f) := deckQ.play_pd (v := Frame.ez) rfl rfl rfl f
    rw [← e, ← e']
    exact (deckQ.norm_play_le _).trans_lt ((dz_bound _).trans_lt
      ((mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_lt (by tfast)))
  · have e (q) (hq : q ∈ qBand.dom) (hz : majorant b q = 0) :
        playQ (bedMass s b) (x,q) = 0 :=
      deckQ.play_apply_eq_zero ⟨hx, hq⟩ fun i => norm_le_zero_iff.mp
        ((h.mass_bound i _ (deckQ.dom (show (x,q) ∈ physQ.dom from ⟨hx,hq⟩))).trans hz.le)
    exact ⟨e _ qBand.lo_mem (shore b).1, e _ qBand.hi_mem (shore b).2⟩

private theorem packet_mass : Wake.Axis.Packet (bedMass s b) :=
  ⟨h.ride.compact_m, h.kit_rate.m₀.add h.run_rate.dm, by
    change star ((s.kit b).m₀ + (bedRun s b).dm) = _
    rw [star_add, h.kit_real.m₀, h.real.dm]
    rfl⟩

private theorem packet_spin : Wake.Axis.Packet (s.spin b) := by
  refine ⟨h.ride.spin_sym, h.spin_rate, ?_⟩
  let k := s.kit b
  change star (2 * (k.Y₀ + k.dY) * (k.v₀ + (bedRun s b).dv)) = _
  rw [star_mul', star_mul', star_ofNat, star_add, star_add,
    h.kit_real.Y₀, h.kit_real.dY, h.kit_real.v₀, h.real.dv]
  rfl

variable [Challenge] [KPop] [DPop] [BaseLaw]

private theorem slow_area :
    Jac.Slow (playY (2 * s.Y b - 1)) ‖hM‖ := by
  have y : (s.Y b).YRate := (BaseLaw.Yref_YRate b).add h.dY_rate
  refine ⟨_, asSlow (fun n => (h.slow n).area b) ?_, fun x hx he => ?_⟩
  · rw [two_mul]
    exact (y.add y).sub (.one yRateOK)
  · classical
    have e : s.Y b 0 x = s.Y b 0 (start x) := by
      simp only [State.Y, Pack.add_apply, TrigonometricField.add_apply,
        BaseLaw.Yref_apply b hx.1, BaseLaw.Yref_apply b (start_mem hx.1),
        early h.face.dY.good.silent hx.1 he]
      rfl
    rw [two_mul, Pack.sub_apply, Pack.add_apply, Pack.one_apply, ite_eq_left rfl,
      TrigonometricField.sub_apply, TrigonometricField.add_apply,
        TrigonometricField.sub_apply, TrigonometricField.add_apply, e]
    rfl

private theorem jac_slow : (bed s b).Slow := by
  have p := h.face.p.good
  constructor
  · have hh := h.slow_area
    rw [two_mul, map_sub, map_add, deckY.play_one, ← two_mul] at hh
    exact hh
  · exact playing_slow (fun n => ((h.slow n).dY b).mono (by tfast)) h.dY_rate h.face.dY.good.silent
  · exact playing_slow (fun n => ((h.slow n).p b).gz.mono (by tfast))
      (h.p_rate.gz yRateOK) p.gz.silent
  · exact fun x hx hz => deckY.play_apply_eq_zero hx fun i =>
      congrArg (· i) (p.macro.core.da_far (deckY.dom hx) (wake hz).1)
  · have e : playY (s.totalMass b) = Jac.sumQ (bed s b).l.m :=
      deckY.play_integ qBand _ _ (bedMass s b)
    rw [← e]
    exact ⟨_, asSlow (fun n => (h.slow n).total b) ((h.slow 0).total_rate b)⟩

private theorem ready :
    Paths.Ready b (bed s b) (bedRun s b).du (bedRun s b).dv (s.spin b) (bedMass s b) where
  ok := h.ok
  slow := h.jac_slow
  cont := h.bundle.physics.cont
  drift := h.bundle.physics.drift
  vel_z := ⟨⟨h.ride.sym.du, h.run_rate.du, h.real.du⟩,
    h.ride.du.norm.trans (by tfast), h.ride.silent.du, h.run_short.du⟩
  vel_a := ⟨⟨h.ride.sym.dv, h.run_rate.dv, h.real.dv⟩,
    h.ride.dv.norm.trans (by tfast), h.ride.silent.dv, h.run_short.dv⟩
  angular := h.packet_spin
  mass := h.packet_mass
  bound := h.mass_bound
  axial := by
    change playQ ((Compact.speed + 0) + _) = _
    rw [add_zero, map_add]
  turn := congrArg playQ (zero_add _)
  momentum := by
    rw [bed_C]
    exact (deckQ.play_mul _ _).symm
  density := rfl

end BedGood

end BroadInversion
end HarmonicTransfer

namespace HarmonicTransfer.BroadInversion
open Analysis.AsymptoticField ElasticDrive Ride

public theorem buildBaseline :
    WStep (Spin.Law CastLaw Admission ActiveLaw ActiveCore ReferenceLaw BaseLaw
      ElasticLaw BoreLaw SlowLaw)
      (: Baseline) := by
  filter_upwards with p
  intros
  have h := ReferenceLaw.core.trial
  have r (b) : BedGood origin b :=
    ⟨ActiveCore.regular ReferenceLaw.core ReferenceLaw.feed b,
      SlowLaw.slow ReferenceLaw.core ReferenceLaw.feed, h.bore.face b,
      ActiveLaw.good h b, ActiveLaw.kit_real h b, ActiveLaw.real h b, by
        have hh := CastLaw.good .dry (Admission.ok _ b)
        rw [CastLaw.seed] at hh
        exact hh⟩
  have e (b) : Jac.reference b = bed origin b := by
    rw [Jac.reference, CastLaw.seed]
    rfl
  constructor
  · intro b
    rw [e]; exact (r b).ok
  · intro b
    rw [e]; exact (r b).jac_slow
  · intro b
    rw [e]; exact Paths.deriveChart (r b).ready (Spin.Law.ready b)

end HarmonicTransfer.BroadInversion

end

end OAI.MathematicalPhysics.NavierStokes
