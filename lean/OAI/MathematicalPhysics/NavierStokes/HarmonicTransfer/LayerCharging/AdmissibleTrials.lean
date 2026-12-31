module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ScoreRealize
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.RelativeGratingBoundsInCoreBank
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.EchoLaw
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FldDisc
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerCharging.Tempo
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Legal trial performances

The angle mean is insensitive to the spectral packet and gains the
full angular support width. Thus on ordinary strips we may amplify
the oscillatory part, without affecting this crucial estimate.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.LayerCharging.Seed
open Analysis.AsymptoticField Slot AxisymmetricTransport Set Filter Topology
open scoped FastPack

variable [Scale] [Params]

/-! ## Tail, rigidity, angle mean and trial profiles -/

open Classical in
private theorem wrap_interval (d : Dial) {α} (h : α ∈ uIcc 0 d.period) :
    ∃ c ∈ ({0, d.period} : Finset 𝓡), cbar d.period α = α - c := by
  rw [uIcc_of_le d.period_pos.le] at h
  rcases lt_or_ge α (d.period / 2) with ha | ha
  · refine ⟨0, by simp, ?_⟩
    rw [sub_zero]
    exact cbar_of_mem ⟨le_trans (neg_nonpos.mpr (half_pos d.period_pos).le) h.1, ha⟩
  refine ⟨d.period, by simp, ?_⟩
  rw [← (cbar_periodic d.period_pos.le).sub_eq α]
  refine cbar_of_mem ⟨?_, (sub_nonpos.mpr h.2).trans_lt (half_pos d.period_pos)⟩
  simpa only [half_sub] using sub_le_sub_right ha d.period

variable [FarApart]

open SeedWidth

variable [KPop] [DPop] [PadPop] [Capacity] [GratingSpectrum]
variable {g : Skt} {b : Block} {s : Strip} {i : Label} {x : EchoPt}

namespace Authentic
variable [Choir]
variable [Score] (H : Authentic)

include H

theorem rig : RigOn ordinary {gr | Attested .wide gr} := by
  refine RigOn.pi fun b => RigOn.pi fun s =>
    Pack.rigOn_iff.mpr fun i => TrigonometricField.rigOn_iff.mpr fun x hx => ?_
  refine RigOn.congr ?_ (fun g h => (H.eq h b s i hx).symm)
  refine (RigOn.const μ).mul ?_
  by_cases hi : i = 0
  · simp only [ite_eq_left hi]; exact RigOn.const _
  simp only [ite_eq_right hi]
  by_cases hb : b = .core ∧ s = .rc
  · simp only [ite_eq_left hb]
    exact (RigOn.const _).mul (TrigonometricField.rigOn_iff.mp
      (Pack.rigOn_iff.mp (rigOn_clm (spectra.restrictScalars 𝓡)) i)
      (_, x.1.2) ⟨trivial, hx.1.2⟩)
  · simp only [ite_eq_right hb]; exact RigOn.const _

theorem mean_eq (h : Attested .wide g) (b s) :
    trunk b s = call ((dial b s).avg (ordinary g b s)) := by
  rw [H.trunk_eq]
  congr 1
  refine TrigonometricField.ext fun x hx => ?_
  rw [Dial.avg_apply _ _ hx, Dial.avg_apply _ _ hx]
  congr 2
  funext α
  have hy : (x, α) ∈ drum.dom := ⟨hx, trivial⟩
  rw [H.eq h _ _ _ hy, H.eq .zero _ _ _ hy, line_zero, line_zero]

private theorem fixed (h : Attested .wide g) {p p' y q}
    (hx : ((p, y), q) ∈ plain.dom) (hx' : ((p', y), q) ∈ plain.dom) (α) :
    ordinary g b s i (((p, y), q), α) = ordinary g b s i (((p', y), q), α) := by
  rw [H.eq h _ _ _ (x := (_, α)) ⟨hx, trivial⟩, H.eq h _ _ _ (x := (_, α)) ⟨hx', trivial⟩]
  rfl

private theorem trunk_fixed {p p' y q}
    (hx : ((p, y), q) ∈ plain.dom) (hx' : ((p', y), q) ∈ plain.dom) (α) :
    trunk b s i (((p, y), q), α) = trunk b s i (((p', y), q), α) := by
  rw [H.trunk_eq]
  by_cases hi : i = 0
  · rw [hi, call_zero_apply _ hx, call_zero_apply _ hx',
      Dial.avg_apply _ _ hx, Dial.avg_apply _ _ hx']
    congr 2
    funext β
    rw [H.fixed .zero hx hx', Dial.fac_apply _ (p := (_, β)) ⟨hx, trivial⟩,
      Dial.fac_apply _ (p := (_, β)) ⟨hx', trivial⟩]
  · rw [call_ne_zero _ hi]; rfl

private theorem ped (h : Attested .wide g) (hx : x ∈ drum.dom) :
    pedestal (ordinary g b s) x =
      cOfReal (rStar ^ 2 * ground b s (dial b s) x + ns (-20000)) := by
  rw [pedestal, H.eq h _ _ _ hx, line_zero, map_add, map_mul, map_pow]

variable [FilmPopBounds]

private theorem nped (h : Attested .wide g) (hx : x ∈ drum.dom) :
    ‖pedestal (ordinary g b s) x‖ =
      max (‖μ‖ * ‖ground b s (dial b s) x‖) ‖ns (-20000)‖ := by
  have pos := mul_nonneg (sq_nonneg rStar) (ground_nonneg b s (dial b s) x)
  rw [H.ped h hx, norm_algebraMap', norm_add_of_nonneg pos (cpowN_pos _).le,
    norm_mul, norm_pow, norm_mu]

variable [LaunchLaw] [MovingLoop] [Skyline] [Choir.Law]

theorem support (h : Attested .wide g) (hx : x ∈ drum.dom) (hn : ordinary g b s i x ≠ 0) :
    x.1.2 ∈ Itin.stripe b s ∧ ‖(dial b s).axial x.1.2 x.2‖ ≤ ‖L0‖ := by
  rw [H.eq h _ _ _ hx] at hn
  exact (line_support h hx hn).2

theorem tail (h : Attested .wide g) (hb : Block.reserve ≤ b) (s) : ordinary g b s = 0 :=
  Pack.ext fun _ => TrigonometricField.ext fun _ hx =>
    not_not.mp fun hn => (stripe_front (H.support h hx hn).1).not_ge hb

private theorem volume_at (h : Attested .wide g) (b s) {p} (hp : p ∈ plain.dom) :
    (dial b s).At (ordinary g b s) p volume := by
  refine ⟨hp, fun i α => ?_⟩
  have hy : (p, α) ∈ drum.dom := ⟨hp, trivial⟩
  rw [H.eq h _ _ _ hy]
  exact line_weight h hy

/-- Mean cost: integrate with width charge at the nearest endpoint of the period.
Gain because of axial support and norm preservation by χ on centered residues. -/
private theorem average (h : Attested .wide g) (b s) :
    ‖(dial b s).avg (ordinary g b s)‖ ≤ scalePowerNorm (-2.9999) := by
  classical
  refine TrigonometricField.norm_le (fun x hx => ?_)
  rw [Dial.avg_apply _ _ hx, norm_smul, norm_inv, Dial.norm_period, inv_one, one_mul]
  refine norm_intervalIntegral_le_of_centers ?_ {0, (dial b s).period} ?_
  · exact ((dial b s).fac.reg.ni.mul (ordinary g b s 0).reg.ni).comp
      ((NearlyInternalOn.const x).prod NearlyInternalOn.id) (fun _ _ => ⟨hx, trivial⟩)
  intro α hα
  obtain ⟨c, hc, he⟩ := wrap_interval (dial b s) hα
  refine ⟨c, hc, ?_⟩
  have hy : (x, α) ∈ drum.dom := ⟨hx, trivial⟩
  rw [norm_mul, Dial.fac_apply _ hy, norm_algebraMap',
    (dial b s).norm_jac hy.1.2, one_mul, ← he]
  by_cases hz : ordinary g b s 0 (x, α) = 0
  · rw [hz, norm_zero, mul_zero]; exact Real.exp_nonneg _
  have hs := ((pitch b s).beat_chi_norm α hx.2).ge.trans (H.support h hy hz).2
  rw [Dial.beat] at hs
  trop [hs, (H.volume_at h b s hx).val 0 α]

variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

private theorem trunk_off (hx : x ∈ drum.dom) (ha : x.1.2 ∉ (dial b s).ang) :
    trunk b s i x = 0 := by
  rw [H.trunk_eq]
  by_cases hi : i = 0
  · obtain ⟨p, α⟩ := x
    rw [hi, call_zero_apply _ hx.1]
    exact norm_le_zero_iff.mp ((dial b s).norm_avg_at _ hx.1 (fun β => by
      rw [H.off .zero (x := (p, β)) ⟨hx.1, trivial⟩ ha, norm_zero]))
  · rw [call_ne_zero _ hi]; rfl

variable [MovingLoop.Wind] [MovingLoop.Room]

/-- Profile test: oscillatory amplification doesn't affect the mean. -/
theorem profile (h : Attested .wide g) (slow red b s) {a : 𝓡}
    (ha : ‖a‖ ≤ scalePowerNorm 20000) (hs : slow = true → a = 0) :
    Profile slow red b s (fortissimo g a b s) := by
  change Profile _ _ _ _ (trunk b s + a • (ordinary g b s - trunk b s))
  constructor
  · rw [H.mean_eq h]
    have c := H.clear h slow b s
    have t := c.toClearAux.avg.call
    exact t.add ((c.sub t).smul _)
  · intro hslow
    rw [hs hslow, zero_smul, add_zero, H.trunk_eq, Dial.osc_call]
  · intro p hp hn i α
    have hx : (p, α) ∈ drum.dom := ⟨hp, trivial⟩
    change trunk b s i _ + a • (ordinary g b s i _ - trunk b s i _) = 0
    rw [H.off h hx hn, H.trunk_off hx hn, sub_zero, smul_zero, add_zero]
  · intro y q α p p' hx hx' i
    simp only [Pack.add_apply, Pack.smul_apply, Pack.sub_apply,
      TrigonometricField.add_apply, TrigonometricField.smul_apply, TrigonometricField.sub_apply]
    rw [H.fixed h hx hx', H.trunk_fixed hx hx']
  · intro p _ hp
    have c := H.volume_at h b s hp
    have t : (dial b s).At (trunk b s) p volume := by
      rw [H.mean_eq h]; exact .call hp c.avg
    exact (t.add_max ((c.sub t).smul a)).mono (by trop [ha])
  · intro _
    have smul (z : Echo) : (dial b s).avg (a • z) = a • (dial b s).avg z :=
      ((dial b s).avg.restrictScalars 𝓡).map_smul _ _
    rw [H.mean_eq h, map_add, smul, map_sub, Dial.avg_call, sub_self, smul_zero, add_zero]
    exact H.average h b s
  · intro p hb hp
    rw [H.mean_eq h, H.tail h hb, map_zero, map_zero, sub_self, smul_zero, add_zero]
    exact (Dial.At.zero hp).mono (div_nonneg (purse_positive _).le (sq_nonneg _))

theorem trunk_profile (slow red b s) : Profile slow red b s (trunk b s) := by
  simpa only [fortissimo, zero_smul, add_zero] using
    H.profile .zero slow red b s (a := 0) (by trop []) (fun _ => rfl)

theorem ordinary_profile (h : Attested .wide g) (red b s) :
    Profile false red b s (ordinary g b s) := by
  have hp := H.profile h false red b s (a := 1) (by trop []) (by simp)
  rwa [fortissimo, one_smul, add_sub_cancel] at hp

end Authentic

/-!
## Firmness and stability

The final check (for this bank in isolation) towards physical positivity
is a comparison at fixed speed and angle: even on the grating strip,
nonzero modes cost strictly less than the pedestal there. And since the
grating does not affect the pedestal at all, we still have relative
derivative control of that pedestal.
-/

variable [MovingLoop]

omit [Capacity] [GratingSpectrum] in
variable [FilmPopBounds] in
/-- Relative jets imply constant norm on the strict box
(interpolation along the chord, where cap is stable). -/
private theorem stable {d : Dial} (hd : Pitch b s d)
    {y} (hx : x ∈ drum.dom) (hy : y ∈ drum.dom) (hn : d.Close x y) :
    ‖ground b s d x‖ = ‖ground b s d y‖ := by
  have hm (t : 𝓡) (ht : t ∈ Icc 0 1) : x + t • (y - x) ∈ drum.dom :=
    ⟨plain_chord hx.1 hy.1 t ht, trivial⟩
  refine (chord_stable (reg_ground b s d) drum.isOpen hm ?_).1.symm
  intro t ht V hv _ hle
  let z := x + t • (y - x)
  have small := (norm_mono ht.1 ht.2).trans_eq norm_one
  have hp : plainNear _ _ x.1 z.1 := hn.1.chord small
  have hr : d.rate z.1.2 z.2 = d.rate x.1.2 x.2 := by
    apply d.rate_eq hp.2.le
    change ‖x.2 + t * (y.2 - x.2) - x.2‖ ≤ _
    rw [add_sub_cancel_left, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) small).trans hn.2.le
  have hv' := (div_le_one hv).mpr hle
  refine (jet_ground (slow := false) (hm t ht) hd).dirDerivWithin_lt hv ?_
  unfold Dial.cap
  rw [hr, hp.cap_eq hx.1]
  refine .prod (.prod (.prod ?_ (.ball_one hv' hn.1.1.2)) (.ball_one hv' hn.1.2))
    (.ball_one hv' hn.2)
  exact .prod (.ball_one hv' hn.1.1.1.1) (.ball_one hv' hn.1.1.1.2)

variable [DPopBounds] [KPopBounds] [BankPopBounds] [KBands]

variable [LaunchLaw]

omit [MovingLoop] in
private theorem small_peal (h : Attested .wide g) (ht : TouchesNarrow g)
    {d : Dial} (hd : Tuned d) (hx : x ∈ drum.dom) :
    ‖peal g d i x‖ ≤ Real.exp (-0.002) * ‖ground .core .rc d x‖ := by
  by_cases hz : peal g d i x = 0
  · rw [hz, norm_zero]; positivity
  have hs : ‖d.axial x.1.2 x.2‖ < ‖L0‖ :=
    (hd.beat_chi_norm x.2 hx.1.2).trans_lt (peal_supp h x hx hz)
  rw [peal, norm_mul, norm_wave, one_mul, ground, base,
    show curtain .core .rc _ _ = 1 from taper_eq_one hs, mul_one]
  exact h.spectra_live ht hx.1.2

variable [Choir] [Skyline] [Choir.Law]

private theorem small_line (h : Attested .wide g) (ht : TouchesNarrow g)
    (hi : i ≠ 0) (hx : x ∈ drum.dom) :
    ‖line g b s i x‖ ≤ ‖μ‖ * (Real.exp (-0.002) * ‖ground b s (dial b s) x‖) := by
  rw [line, norm_mul, ite_eq_right hi]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  split
  · rename_i he
    obtain ⟨rfl, rfl⟩ := he
    exact small_peal h ht (pitch _ _) hx
  · rw [norm_zero]; positivity

variable [Score] [FilmPopBounds]

private theorem firm (H : Authentic) (h : Attested .wide g)
    (ht : TouchesNarrow g) (b s) : Firm (dial b s) (ordinary g b s) := by
  have pos (x) := mul_nonneg (sq_nonneg rStar) (ground_nonneg b s (dial b s) x)
  constructor
  · intro x hx
    rw [H.ped h hx, cre_ofReal]
    exact le_add_of_nonneg_left (pos x)
  · intro x i hx hi
    rw [H.eq h _ _ _ hx, H.nped h hx]
    exact (small_line h ht hi hx).trans_lt (by trop [])
  · intro x y hx hy hn
    rw [H.nped h hx, H.nped h hy, stable (pitch _ _) hx hy hn]

/-! ## Installing the program -/

variable [MovingLoop.Wind] [MovingLoop.Room]
variable [Layout] [ChargingGeometry.Selected] [SkylineLaw]

theorem Authentic.spec (H : Authentic) : ScoreSpec where
  rig := H.rig
  ordinary_tail h _ hb := H.tail h hb
  at_bound h b s _ := H.volume_at h b s
  support h _ _ _ _ _ hx hn := H.support h ⟨hx, trivial⟩ hn
  ordinary_eq h b s i x hx α :=
    (H.eq h b s i (x := (x, α)) ⟨hx, trivial⟩).trans (line_data h ⟨hx, trivial⟩)
  trunk_ok := H.trunk_profile
  mean_eq h := H.mean_eq h
  play h := H.ordinary_profile h
  loud h a ha red b s := H.profile h false red b s ha (by simp)
  firm h ht := firm H h ht
  relative h ht h₀ ht₀ b s x hx i := by
    rw [H.eq h _ _ _ hx, H.eq h₀ _ _ _ hx, H.nped h₀ hx]
    rcases eq_or_ne i 0 with rfl | hi
    · rw [line_zero, line_zero, sub_self, norm_zero]
      positivity
    exact (um_sub (small_line h ht hi hx) (small_line h₀ ht₀ hi hx)).trans (by trop [])

end HarmonicTransfer.LayerCharging.Seed

namespace HarmonicTransfer.LayerCharging

theorem score_step :
    WStep (FarApart LaunchLaw FilmPopBounds MovingLoop.Room Choir.Law
      SkylineLaw DPopBounds KPopBounds BankPopBounds KBands)
      (Score : ScoreSpec) := by
  filter_upwards with p
  intros
  obtain ⟨s, h⟩ := Seed.exists_authentic
  exact ⟨s, h.spec⟩

end HarmonicTransfer.LayerCharging

end

end OAI.MathematicalPhysics.NavierStokes
