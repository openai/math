module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Ensemble
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Repair
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Embark.EmbarkBasic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPScriStability
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.NewsAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Scri.Bridge

/-!
# Starting the chain

In a fixed regime (a yard), build the initial family on chopped news.
The ideal manifest from a shell experiment is ready for this perturbation:
its signal is purely a pulse family, and its cargo has a ticket.
Chopping itself already produces genuine bookings with compact-time
news and zero aimed signal beyond a band, still missing the pulse.
The total AP signal starting at the cut is the ready pulse plus a
single small late repair (for exact angular energy accounting).
For the waveform add the booking's news to the news of this total
signal sent through a standard bridge. They add in this simple way
because of the quiet condition on the booking; by a small-perturbation
argument the tank experiment runs on this exact signal.

The waveform must have been arranged for any finite number of linear
readings: they must be constant across this initial family. To achieve
that, for the ideal experiment use a reading challenge depending on
the cargo, departure cut and lapse history of the ideal experiment.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation

open scoped Extensions.Matrix

set_option autoImplicit false

sb_fix_matrix
noncomputable section

section
namespace Pulse
open Set Filter AP AP.Scri
open scoped ContDiff Topology

namespace Ignite
open SmoothBranching
open Function Manifest ADM Post

lemma extend {q : ℕ} (W : SNews →L[ℝ] V q) :
    ∃ G : News →ₗ[ℝ] V q, ∀ f : SNews, G f.val = W f := by
  let v : SNews →ₗ[ℝ] News := ⟨⟨SNews.val, SNews.val_add⟩, SNews.val_smul⟩
  obtain ⟨g, hg⟩ := v.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr SNews.val_injective)
  exact ⟨W.toLinearMap.comp g, fun f => congrArg W (LinearMap.congr_fun hg f)⟩

lemma slope_shift {mode : Mode} {f : ℝ → ℝ} (h : mode.Slope f) (c : ℝ) :
    mode.Slope (fun t => f t + c) := by
  cases mode with
  | line =>
    exact ⟨h.1.add contDiff_const, fun b hb => by simpa using h.2 b hb⟩
  | curve =>
    obtain ⟨_, rfl⟩ := h
    exact ⟨_, rfl⟩

lemma split_flux {L : Tilt} {S R : Beam} {a : ℝ} {u : Q} (ha : a ≤ 0.01)
    (h : Live L (S + R) univ) (hR : Live L R univ)
    (hs : ∀ v ≥ 0.01, ∀ q, q ≠ 0 → S (v, q) = 0)
    (hr : ∀ v ≤ 0.4, ∀ q, R (v, q) = 0) (hu : u ≠ 0) :
    ∫ v in a..1, flux L (S+R) (v, u) =
      (∫ v in a..0.01, flux L S (v, u)) + energy L R u := by
  -- Split the two contributions in the payment.
  have cd {A : Beam} (hA : Live L A univ) : Continuous (fun v => flux L A (v, u)) :=
    continuous_iff_continuousAt.mpr fun v =>
      (hA.cd_flux (p := (v, u)) trivial hu).continuousAt.comp (f := fun v => (v, u))
        (continuousAt_id.prodMk_nhds continuousAt_const)
  have he {v : ℝ} (hv : v ≤ 0.01) : R =ᶠ[𝓝 (v, u)] 0 :=
    (continuousAt_fst.eventually (ge_mem_nhds (hv.trans_lt (by norm_num : (0.01:ℝ) < 0.4)))).mono
      fun _ hv => hr _ hv _
  have zero : (∫ v in (0:ℝ)..0.01, flux L R (v, u)) = 0 := by
    conv_rhs => rw [← intervalIntegral.integral_zero (a := (0:ℝ)) (b := 0.01) (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 0.01)]
    intro v hv
    dsimp only
    rw [Trace.flux_congr rfl (he hv.2), flux_zero]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((cd h).intervalIntegrable a 0.01) ((cd h).intervalIntegrable ..)]
  apply congrArg₂ (· + ·)
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro v hv
    apply Trace.flux_congr rfl
    filter_upwards [he hv.2] with x hx
    simp [hx]
  · rw [energy, ← intervalIntegral.integral_add_adjacent_intervals
      ((cd hR).intervalIntegrable 0 0.01) ((cd hR).intervalIntegrable ..), zero, zero_add]
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_le (by norm_num : (0.01:ℝ) ≤ 1)]
    intro v hv
    apply Trace.flux_congr rfl
    filter_upwards [continuousAt_fst.eventually (le_mem_nhds hv.1),
      continuousAt_snd.eventually_ne hu] with ⟨w, q⟩ hw hq
    rw [Pi.add_apply, hs w hw q hq, zero_add]

section

variable {n : ℕ} {Z δ : ℝ} {a : V 3} {m : Manifest} {D : Set Cargo}
  {q : ℕ} {mode : Mode} {read : Reader q}
  (h : m.Ready n Z δ a D mode read)

include h

lemma lapse (p : Sky) (hp : p.2 ≠ 0) : 0 < tilt m.tank.L p := by
  rcases le_total m.tank.a p.1 with hv|hv
  · exact (h.runs.at zero_mem_params).slab.live.pos hv _ hp
  rw [tilt, h.early hv, level, aim_time]
  exact zero_lt_one

lemma cd_lapse : ContDiff ℝ ∞ m.tank.L := by
  refine contDiff_iff_contDiffAt.mpr fun v => ?_
  rcases le_or_gt m.tank.a v with hv|hv
  · exact (h.runs.at zero_mem_params).slab.live.cdL hv
  exact contDiff_level.contDiffAt.congr_of_eventuallyEq
    ((ge_mem_nhds hv).mono fun _ hw => h.early hw)

lemma start_sweep : ∃ T, Sweep T m.tank.L ∧ T =ᶠ[𝓝 m.tank.a] straight := by
  obtain ⟨r, hr, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.runs.flat_start
  rw [Real.closedBall_eq_Icc] at he
  have hs : EqOn m.tank.L level (Iic (m.tank.a+r)) := by
    intro v hv
    rcases le_total v m.tank.a with hl|hl
    · exact h.early hl
    · exact he ⟨(sub_le_self _ hr.le).trans hl, hv⟩
  have htop : m.tank.L =ᶠ[atTop] level :=
    (eventually_gt_atTop 0).mono fun _ hv => h.runs.flat_end hv
  obtain ⟨T, ht, hT⟩ := sweep_start (cd_lapse h) (lapse h) hs htop
  exact ⟨T, ht, hT.eventuallyEq_of_mem (Iic_mem_nhds (lt_add_of_pos_right _ hr))⟩

/-- Smooth signal in a neighborhood of parameters. -/
lemma near : ∀ᶠ z in 𝓝ˢ params,
    Live m.tank.L (m.signal z) univ ∧
    (∀ p : Sky, p.2 ≠ 0 → ContDiffAt ℝ ∞ (uncurry m.signal) (z, p)) ∧
    (∀ v, v ≤ m.tank.a ∨ 0.01 ≤ v → ∀ u, u ≠ 0 → m.signal z (v, u) = 0) := by
  obtain ⟨A, hA, hq⟩ := h.quiet
  filter_upwards [h.runs.near, hq.eventually_nhdsSet] with z hz hq'
  have cd (p : Sky) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (uncurry m.signal) (z, p) := by
    rcases le_or_gt m.tank.a p.1 with hv|hv
    · exact hz.S_joint hv hp
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hq',
      continuousAt_snd.snd.eventually_ne hp,
      continuousAt_snd.fst.eventually (ge_mem_nhds (hv.trans hA))]
      with w hw hq hv'
    exact hw _ (.inl hv') _ hq
  refine ⟨⟨fun _ => (cd_lapse h).contDiffAt, fun _ _ hp => lapse h _ hp,
    fun {v} _ u hp => (cd (v, u) hp).comp (f := fun p => (z, p)) _
      (contDiffAt_const.prodMk contDiffAt_id),
    hz.slab.live.spin⟩, cd, fun v hv =>
      hq'.self_of_nhds _ (hv.imp_left fun e => e.trans hA.le)⟩

lemma cost [PredictionAPI] {B : Bridge} (hB : B.Good)
    {T} (ht : Sweep T m.tank.L) (he : T m.tank.a = straight m.tank.a)
    {F : Seal} {b r} (hb : Booking.Valid F n m.tank.a B b r)
    {R c} (hr : Repair m.tank.L R b.e.inlet.bill c) (hR : Live m.tank.L R univ)
    {f y} (hy : Aligned m.tank.a B T b (waveform f) y (m.signal + fun _ => R)) :
    Costed mode B f := by
  obtain ⟨g, hg, pay⟩ := h.money
  have ha : m.tank.a ≤ 0.01 := h.runs.neg.le.trans (by norm_num)
  refine ⟨_, slope_shift hg c, fun t ht => add_pos_of_nonneg_of_pos ?_ hr.pos, fun z hz => ?_⟩
  · obtain ⟨u, hu⟩ := exists_ne (0 : Q)
    have hz : (t, 0) ∈ params := ⟨ht, zero_mem_params.2⟩
    exact ((pay.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds u hu) ▸
      intervalIntegral.integral_nonneg ha fun v _ => flux_nonneg _ (lapse h (v, u) hu).le
  · obtain ⟨hl, -, hq⟩ := ((near h).filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
    refine PredictionAPI.of_flux (hy.reading hB hb ht he hz (f z).schwartz)
      ((hl.add hR).mono (subset_univ _)) (ha.trans (by norm_num : (0.01:ℝ) ≤ 1)) ?_ _ ?_
    · intro v hv u hu
      rw [Pi.add_apply, Pi.add_apply, hq _ (.inr (le_trans (by norm_num) hv)) u hu,
        hr.quiet _ (fun e => e.2.not_ge (le_trans (by norm_num) hv)), add_zero]
    · intro u hu
      rw [Pi.add_apply, split_flux ha (hl.add hR) hR (fun _ e => hq _ (.inr e))
        (fun _ e => hr.quiet _ (fun h => h.1.not_ge e)) hu,
        (pay.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds u hu,
        ← hr.mass u hu]
      abel

/-- Send the signal on one booking.
`J` reads a live signal as sent by mail. -/
lemma send [PredictionAPI] [MailAPI] {B : Bridge} (hB : B.Good)
    {T} (ht : Sweep T m.tank.L) (he : T m.tank.a = straight m.tank.a)
    {G : News →ₗ[ℝ] V q} {W : SNews →L[ℝ] V q}
    (hG : ∀ f : SNews, G f.val = W f)
    {J : Beam →ₗ[ℝ] News}
    (hJ : ∀ S, Live m.tank.L S univ → J S = (B.mail T S).f)
    (hread : read m.cargo m.tank.a m.tank.L = G.comp J)
    {F : Seal} {b r} (hb : Booking.Valid F n m.tank.a B b r)
    (hcp : b.x.f.CompactTime) (hbal : B.Balanced b.x.σ (m.tank.a-r))
    {R c} (hr : Repair m.tank.L R b.e.inlet.bill c)
    (hR : Sound fun _ => R) :
    ∃ f, Initial mode W B f ∧ ∃ y, Aligned m.tank.a B T b (waveform f) y
      (m.signal + fun _ => R) := by
  obtain ⟨σ, cd, idσ, good⟩ := saturate (near h)
  have id z (hz : z ∈ params) : σ z = z :=
    (idσ.filter_mono (nhds_le_nhdsSet hz)).self_of_nhds
  let S z := m.signal (σ z) + R
  have l := (good 0).1
  have liveR : Live m.tank.L R univ :=
    ⟨l.cdL, l.pos, fun _ _ hp => hR.cd_at (z := 0) hp, hR.spin 0⟩
  have live z : Live m.tank.L (S z) univ := (good z).1.add liveR
  have quiet z v (hv : v ≤ m.tank.a ∨ 1 ≤ v) (u : Q) (hu : u ≠ 0) : S z (v, u) = 0 := by
    simp only [S, Pi.add_apply, (good z).2.2 v (hv.imp_right (le_trans (by norm_num))) u hu,
      zero_add]
    refine hr.quiet _ (fun e => ?_) _
    rcases hv with hv|hv
    · exact e.1.not_ge ((hv.trans h.runs.neg.le).trans (by norm_num))
    · exact e.2.not_ge (le_trans (by norm_num) hv)
  let y z := B.mail T (S z)
  have fam : PulseFamily univ (fun z => (y z).f) := by
    refine MailAPI.family hB ht ?_ (.of_forall fun z => (live z).spin)
      ⟨max (-m.tank.a) 1, fun z _ p hp hv => quiet z p.1 ?_ _ hp⟩
    · intro z _ p hp
      exact (((good z).2.1 p hp).comp (f := fun x => (σ x.1, x.2)) (z, p)
        ((cd.contDiffAt.comp _ contDiffAt_fst).prodMk contDiffAt_snd)).add (hR.cd z hp)
    · rcases le_abs.mp hv with h|h
      · exact .inr ((le_max_right ..).trans h)
      · exact .inl (neg_le_neg_iff.mp ((le_max_left ..).trans h))
  have hlate z := MailAPI.good_late hB ht he (live z)
    (fun p hp hv => quiet z p.1 (.inl hv) _ hp)
  have hf := (PulseFamily.const _ hb.notice.smooth hcp).add fam
  let f (z : Param) : SNews := ⟨_, hf.schwartz (mem_univ z)⟩
  have hy : Aligned m.tank.a B T b (waveform f) y (m.signal + fun _ => R) := by
    refine ⟨fun z _ => (hlate z).2, fun z _ => (hlate z).1, fun _ _ => rfl,
      fun z hz p hv hq => ?_⟩
    have hmono : m.tank.a ≤ tilt T p := by
      have h := (ht.mono (rad_n hq)).monotone hv
      rw [he, straight, aim_time] at h
      exact h
    have zro : B.aimed b.x.σ T p = 0 := by
      rw [B.as_straight]
      exact hbal _ ((sub_lt_self _ hb.good.width).trans_le hmono) hq
    rw [Post.aim_add hB, zro, zero_add]
    refine Eq.trans ?_ (hB.via_ship ht (live z).spin hq).symm
    dsimp only [S]; rw [id z hz]
    rfl
  have form z (hz : z ∈ params) :
      (f z).val = b.x.f + J R + J (m.signal z) := by
    show b.x.f + (B.mail T (S z)).f = _
    rw [← hJ _ (live z)]
    dsimp only [S]
    rw [id z hz, map_add, add_comm (J _) (J R), ← add_assoc]
  refine ⟨f, ⟨hf, fun z hz => ?_, fun hm w => ?_, cost h hB ht he hb hr liveR hy⟩, y, hy⟩
  · have eq := h.same_reading z
    rw [hread, LinearMap.comp_apply, LinearMap.comp_apply] at eq
    rw [← hG, ← hG, form z hz, form 0 zero_mem_params, map_add, eq, ← map_add]
  · refine ⟨b.x.f + J R + J (m.signal (0, w)), J (m.signal (1, w) - m.signal (0, w)),
      fun t hz => ?_⟩
    have eq : m.signal (t, w) = m.signal (0, w) + t • (m.signal (1, w) - m.signal (0, w)) :=
      funext fun p => by simpa only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        Complex.real_smul] using h.affine hm t w p
    rw [waveform, form _ hz, eq, map_add, map_smul, ← add_assoc]

end

/-- Design the challenge at a given schedule, then respond using a
ready manifest at that schedule. -/
lemma challenge [PredictionAPI] [MailAPI]
    [ProfileTheory] [Edge.TankAPI] {n k N q : ℕ} (hk : 10 ≤ k) (hn : k ≤ n) (hr : Responds k n)
    (Y : Yard N) (mode : Mode) (W : SNews →L[ℝ] V q)
    (c : Cargo) (a : ℝ) (L : Tilt) :
    ∃ M, ∀ (read : Reader q), read c a L = M →
      ∀ m : Manifest, m.Ready (n+2) Y.Z Y.δ Y.M.a (allowable Y.F (n+2)) mode read →
        Y.Inside (n+2) m → m.cargo = c → m.tank.a = a → m.tank.L = L →
        ∃ B f m', Initial mode W B f ∧ Y.Station k 3 B f m' := by
  by_cases ticket : Ticket Y.F (n+2) a c
  swap
  · use 0
    rintro _ _ m h _ rfl rfl rfl
    exact (ticket (h.mem _)).elim
  by_cases sw : ∃ T, Sweep T L ∧ T =ᶠ[𝓝 a] straight
  swap
  · use 0
    rintro _ _ m h _ rfl rfl rfl
    exact (sw (start_sweep h)).elim
  obtain ⟨T, ht, hts⟩ := sw
  obtain ⟨B, hB, e, he, r₀, hg, h0, r', u, hc, hu⟩ := ticket
  obtain ⟨G, hG⟩ := extend W
  obtain ⟨J, hJ⟩ := MailAPI.linearity hB ht
  refine ⟨G.comp J, ?_⟩
  rintro read hread m h hi rfl rfl rfl
  obtain ⟨_, hb, -⟩ := hu.exists
  have hr' := hb.good.width

  -- A common matching width with zero signal.
  obtain ⟨A, hA, hquiet⟩ := h.quiet
  obtain ⟨r, hpos, hr₂, hr₁, -⟩ :=
    width (lt_min hg.width (neg_pos.mpr h.runs.neg)) (lt_min (half_pos hr') (sub_pos.mpr hA)) hts
  obtain ⟨hr₀, hr₃⟩ := le_min_iff.mp hr₂
  have hr₁' := ((le_min_iff.mp hr₁).1).trans_lt (half_lt_self hr')
  have heq : ∀ᶠ z in 𝓝ˢ params, ∀ v ∈ Embark.band m.tank.a r,
      ∀ q : Q, q ≠ 0 → m.signal z (v, q) = 0 := by
    have hlt : m.tank.a + r ≤ A :=
      by linarith only [(le_min_iff.mp hr₁).2]
    filter_upwards [hquiet] with z hz v hv
    exact hz _ (.inl (hv.2.trans hlt))
  have hed : m.tank.Dock e r m.c :=
    heq.mono fun _ hz v hv q hq => (hz v hv q hq).trans
      (h0 _ (Embark.band_mono hr₀ hv) hq).symm

  -- Make a small repair, common across parameters.
  have comp : e.toCargo.Composed := he.symm ▸ h.composed
  obtain ⟨R, hsmall, hR⟩ := repair hg comp (hu.mono fun _ h => h.1.good)
    hc (le_refl (n+2)) h.runs.flat_end
  have dock : ∀ᶠ z in atTop ×ˢ 𝓝ˢ params,
      m.tank.DockAt (u z.1).e r ((m.signal + fun _ => R z.1 : Param → Beam) z.2) := by
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually heq,
      tendsto_fst.eventually hR]
      with z hu hz ⟨_, hrepair⟩ v hv q hq
    have hv' : v ∉ Ioo 0.4 0.6 := fun e => by linarith only [hv.2, hr₃, e.1]
    have hlo := (sub_lt_sub_left hr₁' m.tank.a).trans_le hv.1
    rw [Pi.add_apply, Pi.add_apply, hz v hv q hq, hrepair.quiet v hv', add_zero,
      hu.1.anchor (Embark.band_mono hr₁'.le hv) hq,
      hu.2.2.1 _ hlo hq]

  have first : ∀ᶠ i in atTop, ∃ f, Initial mode W B f ∧
      ∃ y, Aligned m.tank.a B T (u i) (waveform f) y (m.signal + fun _ => R i) := by
    filter_upwards [hu, hR, hsmall.sound] with i ⟨hb, hcp, hbal, _⟩ ⟨_, hr⟩ hsound
    exact send h hB ht hts.eq_of_nhds hG (fun S hl => hJ S hl S (by simp))
      hread hb hcp hbal hr hsound
  obtain ⟨f, hf⟩ := first.choice

  -- Run these signals.
  have hle : n ≤ n+2 := by omega
  obtain ⟨v, hv, -, room⟩ := hi.room hk (hn.trans hle) h.toGood one_pos
  have serve : ∀ᶠ i in atTop, ∃ w : Manifest,
      w.Service Y.F k Y.Z Y.δ Y.M.a B (waveform (f i)) 3 ∧ Close k Y.Z Y.M.a w m v := by
    refine hr (u := u) (f := fun i => waveform (f i)) Y.width (h.toGood.lower hle)
      he ((hg.shrink hpos hr₀).lower hle) hed hB ht hts (hc.lower hle) hsmall dock ?_ v hv
    filter_upwards [hu, hf] with i ⟨hb, _, _, hrm⟩ hi
    exact ⟨(hb.shrink hpos hr₁'.le).lower hle, hrm.lower hle, hi.2⟩
  obtain ⟨i, hi, w, hw, hclose⟩ := (hf.and serve).exists
  exact ⟨B, f i, w, hi.1, hw, room _ hclose hw.toGood⟩

public theorem start [PredictionAPI] [MailAPI]
    [ProfileTheory] [Edge.TankAPI] [Tank.PerturbAPI] : StartAPI where
  plan k hk := by
    obtain ⟨n, hn, hr⟩ := responds k hk
    refine ⟨n+2, by omega, ?_⟩
    intro N Y hY mode q W
    choose read hread using challenge hk hn hr Y mode W
    obtain ⟨m, h, hi⟩ := hY mode q read
    exact hread _ _ _ read rfl m h hi rfl rfl rfl

end Ignite

end Pulse
end

namespace Assembly.Main
attribute [scoped instance] BlackHoleFormation.Pulse.Ignite.start
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation
