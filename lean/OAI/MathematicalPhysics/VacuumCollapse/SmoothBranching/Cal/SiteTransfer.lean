module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteCycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal.SiteIntro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.API

/-!
# Transfer of the header

Proofs of `HeaderStrong` and `HeaderWeak`. Unified fixed-period transfer,
optionally with high comparisons (`high`). See `Weak` for background. Both
correction conventions (identity and chamber corrections derived from a
physical one) are needed. The weak comparisons in physical coordinates are
on the fake; in chamber I we **keep** the fake for weak comparisons, while
in E we localize off the dirt.

Proof map:

* `Preliminary`: testable data independent of the chamber corrections.
* `Prepared`: data after the chamber corrections have been specified, still
  not including tangency or any pin-orbit test. From this we already get the
  edge *comparison*, so we can invoke the Edge transfer theorem.
* `Prepared.transfer`: add just the E verdict (`GoodE`). We get the global
  front by passing signal, Killing, and damping tests; but we also need the I
  front on the same header. Use strict graph transfer for the fake on I.
  Recapture `Only`; transfer also the precise rates at the poles, giving
  gentleness of the new graph. Then sector transfer uses the two comparisons
  (physical fake, chamber-I fake) to secure in particular flights beyond
  the rim. Now we have a header and can suppress all choices; allowing
  ourselves to just appeal to `ICycleAPI` at this point makes recording the
  tracking clauses especially easy. Finally promote to high-order convergence
  if requested (also for the poles and the red ray by finite-slab comparisons).
* Produce prepared data and the E verdict: in strong comparison use direct
  smooth convergence and unrestricted (not just tangency) Edge transfer.
  In weak comparison pass corrections through charts and use equality off
  the dirt; then use tangency transfer. For this the extra plus-comparison is
  needed only by the pin ray and goes through the same E chart.
* Revert from NSA wherever requested.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal

set_option autoImplicit false
noncomputable section

open scoped Ultra.UPar
open Set Filter Geometry Bichar Ultra Cyl World
open scoped Topology ContDiff Matrix.Norms.Elementwise

section
variable {g g' : Hy Met} {c : Hy Corr} {g₀ g₀' : Met} {U : Set (V 4)}

lemma agreeOn (h : IsOpen U) (he : Ev (EqOn g g' U)) (z) (hz : z ∈ U) :
    ∀ᶠ y in uf ×ˢ 𝓝 z, @g y.1 y.2 = @g' y.1 y.2 :=
  ((tendsto_fst.eventually he).and (tendsto_snd.eventually (h.eventually_mem hz))).mono
    fun _ hy => hy.1 hy.2

lemma weak_congrOn (hw : Weak uf (@g) (@c) g₀ U) (h₀ : EqOn g₀ g₀' U)
    (he : Ev (EqOn g g' U)) : Weak uf (@g') (@c) g₀' U := by
  exact hw.congr_local h₀ (agreeOn hw.op he) corrAgreement_self

lemma plus_congrOn (hw : Plus uf (@g) (@c) g₀ U) (h₀ : EqOn g₀ g₀' U)
    (he : Ev (EqOn g g' U)) : Plus uf (@g') (@c) g₀' U := by
  exact hw.congr_local h₀ (agreeOn hw.op he) corrAgreement_self

end

/-! ## Before transfer -/

def disk := {z : V 4 | rad (sp z) < 0.14}
def band (r : ℝ) := {z : V 4 | 0.112 < rad (sp z) ∧ rad (sp z) ≤ r}

structure ChamberPair (P : ℝ) (k : ℕ) (D : Set (V 4))
    (g : Hy Met) (c : Hy Corr) (g₀ : Met) : Prop where
  periodic : Ev (c.shift P = c)
  regular : Ev (∀ z ∈ D, c.Regular k z)
  weakly : ∃ U, D ⊆ U ∧ Weak uf (@g) (@c) g₀ U

lemma r_cont : Continuous (fun z : V 4 => rad (sp z)) :=
  continuous_rad.comp continuous_sp

lemma open_disk : IsOpen disk := isOpen_lt r_cont continuous_const

lemma sub_disk : shell 0 Sector.R ⊆ disk :=
  fun _ hz => hz.2.trans_lt (by norm_num [Sector.R])

lemma shift_metric {P : ℝ} {g : Hy Met} (hg : Ev (Bichar.shift P g = g)) (n : Hy ℤ) :
    Ev (g = Bichar.shift (n * P) g) :=
  hg.mono fun he => by simpa only [zsmul_eq_mul] using (Sheet.regionShift_zsmul he n).symm

lemma shift_corr {P : ℝ} {c : Hy Corr} (hc : Ev (c.shift P = c)) (n : Hy ℤ) :
    Ev (c = c.shift (n * P)) :=
  hc.mono fun he => by
    simpa only [zero_add, zsmul_eq_mul, Corr.shift_zero] using
      ((Sheet.periodic_corr he).zsmul n 0).symm

lemma ChamberPair.seam {P : ℝ} {k : ℕ} {D S : Set (V 4)}
    {g : Hy Met} {c : Hy Corr} {g₀ : Met} (h : ChamberPair P k D g c g₀)
    (hs : S ⊆ D) (hg : Ev (Bichar.shift P g = g)) (n : Hy ℤ) :
    ∃ U, S ⊆ U ∧ Weak uf (fun _ => Bichar.shift (n * P) g)
      (fun _ => c.shift (n * P)) g₀ U := by
  obtain ⟨U, hU, w⟩ := h.weakly
  exact ⟨U, hs.trans hU, w.congr (shift_metric hg n) (shift_corr h.periodic n)⟩

open Geometry.Sheet in
lemma bounds_tracked {P a b : ℝ} {h : Hy Sheet} {h₀ : Sheet}
    (hc : Ev h.Canonical)
    (hP : 0 < P) (ht : ∀ i : Hy ℤ, Tracks 0 h (i * P) h₀)
    (hb : ∀ t x, h₀.r t x ∈ Ioo a b) :
    Ev (∀ t x, h.r t x ∈ Ioo a b) := by
  refine ev_forall.mpr fun t => ev_forall.mpr fun x => ?_
  obtain ⟨n, s, hs⟩ := near_seam hP t
  obtain ⟨y, hy, hx⟩ := near_of_isCompact (x := angle x) (isCompact_rad_eq 1)
    (Ev.of_forall fun {_} => rad_angle x)
  have lim : Near (𝓝 (h₀.state (s,y))) (h.state (t,x)) := by
    apply near_change ((ht n).near hy hs hx)
    exact hc.mono fun m => by rw [sub_add_cancel, m]
  exact lim.tendsto.fst_nhds.eventually (isOpen_Ioo.mem_nhds (hb s y))

variable [SiteCore]

structure Preliminary (φ : Farm) (r : ℝ) (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) :
    Prop extends WeakShell φ r s c s₀ where
  seed : Header φ r s₀
  ma : Ev (Damping.Ma (1.01 / φ.θ.S) s.g)
  ward : W14 s.g s₀.g

/-- Ready for fixed-period transfer, up to the E edge test. -/
structure Prepared (high : Prop) (φ : Farm) (r : ℝ) (s : Hy Shell)
    (c ci ce : Hy Corr) (s₀ : Shell) : Prop extends Preliminary φ r s c s₀ where
  pair_i : ChamberPair s₀.P (φ.θ.G + 5) disk s.fi ci s₀.fi
  pair_e : ChamberPair s₀.P (φ.θ.G + 5) (band r) s.e ce s₀.e
  inside : Ev (∀ z ∈ Cyl.inside,
    ci.fwd z = c.fwd (ofI z) ∧ ci.bwd z = c.bwd (ofI z))
  higher : high → StrongShell φ uf (@s) s₀ ∧ Ev (ci = Corr.unit)

variable {φ : Farm} {r : ℝ} {s₀ : Shell}

lemma porch_transfer {ι : Type} {l : Filter ι} {s : ι → Shell}
    (hs : Header φ r s₀) (hp : ∀ᶠ i in l, (s i).p = s₀.p)
    (hc : ∀ᶠ i in l, Coated φ (s i))
    (ht : TendsCOn 0 l (fun i => (s i).g) s₀.g X)
    (ht' : TendsCOn 0 l (fun i => (s i).f) s₀.f X) :
    ∀ᶠ i in l, Porch φ (s i) := by
  have hb := hs.base.stable_echo hs.p_pos ht
    ((hp.and hc).mono fun _ h => by rw [← h.1]; exact h.2.echo)
  have hb' := hs.base_f.stable_echo hs.p_pos ht'
    ((hp.and hc).mono fun _ h => by rw [← h.1]; exact h.2.echo_f)
  filter_upwards [hp, hc, hb, hb'] with i hp hc hb hb'
  exact ⟨hc, hs.farm, hp.symm ▸ hs.p_pos, hb, hb'⟩

variable {high : Prop} {s : Hy Shell} {c ci ce : Hy Corr}

namespace Preliminary

variable (H : Preliminary φ r s c s₀)
include H

lemma porch : Ev (Porch φ s) :=
  porch_transfer H.seed H.same H.coated H.tends H.tends_f

lemma stable_echo : Ev (Base s.g ∧ Echo s₀.p s.g) := by
  filter_upwards [H.porch, H.same] with i hs e
  rw [← e]; exact ⟨hs.base, hs.echo⟩

lemma stable_echo_f : Ev (Base s.f ∧ Echo s₀.p s.f) := by
  filter_upwards [H.porch, H.same] with i hs e
  rw [← e]; exact ⟨hs.base_f, hs.echo_f⟩

lemma period_i : Ev (Bichar.shift s₀.P s.i = s.i) :=
  H.stable_echo.mono fun h => funext (h.2.back .i)

lemma period_fi : Ev (Bichar.shift s₀.P s.fi = s.fi) :=
  H.stable_echo_f.mono fun h => funext (h.2.back .i)

lemma period_e : Ev (Bichar.shift s₀.P s.e = s.e) :=
  H.stable_echo.mono fun h => funext (h.2.back .e)

lemma gate : Ev (Sector.Gate r s.f) :=
  H.porch.mono fun h => h.base_f.gate h.live_f H.seed.porch_range

end Preliminary

lemma band_edge (hs : Header φ r s₀) : shell rim stop ⊆ band r :=
  fun _ hz => ⟨lt_of_lt_of_le (by norm_num [rim]) hz.1,
    hz.2.trans (le_trans (by norm_num [stop]) hs.r_lo)⟩

namespace Prepared

variable (H : Prepared high φ r s c ci ce s₀)
include H

lemma weak_fi : Weak uf (fun _ => s.fi) (@ci) s₀.fi disk :=
  let ⟨_, hU, w⟩ := H.pair_i.weakly
  w.mono open_disk hU

lemma cycle : ICycle s ci s₀ Sector.R where
  lo := by norm_num [Sector.R]
  hi := le_rfl
  multiple := H.same_P.mono fun e => ⟨1, by simp [e]⟩
  periodic := by
    filter_upwards [H.pair_i.periodic, H.same_P] with i h e
    rwa [e]
  regular := H.pair_i.regular.mono fun h _ hz =>
    (h _ (sub_disk hz)).of_le (by norm_cast; omega)
  seam := H.pair_i.seam sub_disk H.period_fi

lemma edge : EdgeRepeat s.e s₀.P ce s₀.e s₀.P rim stop φ.θ.G where
  seed := H.seed.porch.edge
  periods := ev_const.mpr ⟨1, by simp⟩
  setup := by
    filter_upwards [H.porch, H.same_P] with i hs e
    exact e ▸ hs.edge
  corr_period := H.pair_e.periodic
  corr_high := H.pair_e.regular.mono fun h _ hz =>
    (h _ (band_edge H.seed hz)).of_le (by norm_cast; omega)
  weak := H.pair_e.seam (band_edge H.seed) H.period_e

lemma weak_e : Weak uf (fun _ => s.e) (@ce) s₀.e {z | rad (sp z) ∈ Ioo 0.112 r} :=
  let ⟨_, hU, w⟩ := H.pair_e.weakly
  w.mono (isOpen_Ioo.preimage r_cont) (fun _ hz => hU ⟨hz.1, hz.2.le⟩)

variable [HeaderWorld]

lemma wards [Ward.API] : Ev (Wards s.g) := by
  have hs := H.seed
  have hj : 50 ≤ (φ.j : ℕ∞ω) := by
    exact_mod_cast (show 50 ≤ φ.j by upar at hs.farm.turf.tower)
  obtain ⟨K, hK, hsub, ε, he, w⟩ := hs.wards.stable hs.base.good
    (fun _ hx => (hs.isCd.contDiffAt hx).of_le hj) hs.p_pos
  have h₀ := (H.tends.mono (hsub.trans wardRegion_subset)).tendstoUniformlyOn hK
  filter_upwards [H.porch, H.stable_echo, (Metric.tendstoUniformlyOn_iff.mp h₀ ε he),
    (H.ward K hK hsub).tendsto.eventually (ge_mem_nhds he)] with i ht hb hn hw
  apply w _ ht.base.good (fun _ hx => ht.cd₂.contDiffAt (isOpen_X.mem_nhds hx)) hb.2 _ hw
  intro x hx
  rw [← dist_eq_norm_sub, dist_comm]
  exact (hn x hx).le

lemma flash [Signal.FlashAPI] : Ev (Signal.HasFlash s.e 0.137 0.183) := by
  obtain ⟨d, hd, f⟩ := H.seed.flash
  exact (f.periodic H.seed.edgeSetup.setup hd H.seed.porch.P_pos
    ((H.edge.setup.mono fun h => h.setup).and H.period_e)
    ((H.chamber_e.mono (subset_univ _)).tendstoLocallyUniformlyOn)).mono fun _ h => ⟨d, hd, h⟩

lemma release [Signal.FlashAPI] : Ev (Signal.HasRelease s.i) := by
  obtain ⟨d, hd, f⟩ := H.seed.release
  have hr : rim ∈ Icc 0.112 0.14 := ⟨by norm_num [rim], by norm_num [rim]⟩
  exact (f.periodic (H.seed.porch.setup_i hr) hd H.seed.porch.P_pos
    ((H.porch.mono fun h => h.setup_i hr).and H.period_i)
    ((H.chamber_i.mono (subset_univ _)).tendstoLocallyUniformlyOn)).mono fun _ h => ⟨d, hd, h⟩

def GoodE (φ : Farm) (s : Hy Shell) (s₀ : Shell) : Prop :=
  Ev (EGood s.e s₀.P rim stop φ.crease φ.θ.G φ.K φ.locus)

lemma automatic [EdgeTransfer] :
    Ev (φ.pinned = false → φ.zone.Automatic s.e s₀.P) := by
  by_cases hp : φ.pinned = false
  · have seed := H.seed.world.unpinned hp
    obtain ⟨hs, ht⟩ := H.edge.repeating.strict seed.strict
    have ho := (H.seed.world.stable hp).transfer H.edge ht seed.strict hs seed.objective
    have hb := bounds_tracked (hs.mono fun h => h.canonical) H.edge.seed.pos ht.ordinary
      seed.bounds
    filter_upwards [hs, hb, ho] with i hs hb ho
    exact fun _ => ⟨hs, hb, ho⟩
  · exact .of_forall fun {_} hp' => (hp hp').elim

lemma world [Signal.FlashAPI] [Ward.API] [Damping.TransferAPI] [EdgeTransfer]
    (he : GoodE φ s s₀) : Ev (GlobalFront φ r s) := by
  obtain ⟨_, hU, w⟩ := H.pair_e.weakly
  have hK : IsCompact {x : V 3 | rad x ∈ Icc 0.115 r} :=
    (isCompact_rad_le r).of_isClosed_subset (isClosed_Icc.preimage continuous_rad)
      (fun _ hx => hx.2)
  have hf := H.seed.freq_e.ev_lite hK H.seed.porch.P_pos H.period_e w.toLite
    (fun _ hz => hU ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2⟩)
  unfold GoodE at he
  obtain ⟨D, hD, room⟩ := H.seed.room
  have rooms := room.periodic H.seed.porch.P_pos H.period_e w (fun _ hx =>
    hU ⟨lt_of_lt_of_le (by norm_num) hx.1,
      hx.2.trans (le_trans (by norm_num) H.seed.r_lo)⟩)
  filter_upwards [H.ma, hf, H.wards, H.flash, rooms, H.release, H.same_P, he, H.automatic]
    with i h f g t room l e p hu
  exact ⟨h, f, g, t, ⟨D, hD, room⟩, l, e.symm ▸ p, e.symm ▸ hu, H.seed.world.stable⟩

end Prepared

/-! ## I front -/

namespace Prepared
open Geometry.Sheet

variable [HeaderFace] (H : Prepared high φ r s c ci ce s₀)
include H

lemma model : FixedModel φ.θ.G high s.fi ci s₀.fi s₀.sheet disk s₀.P where
  valid := H.seed.valid_I
  periodic := H.seed.periodic_I
  inside t x _ := sub_disk (H.seed.arena_f.setting.pt_mem t x)
  metric_period := H.period_fi
  corr_period := H.pair_i.periodic
  weak := H.weak_fi
  regular y hy := by
    filter_upwards [tendsto_snd.eventually (open_disk.eventually_mem hy),
      tendsto_fst.eventually H.porch, tendsto_fst.eventually H.pair_i.regular] with z hz h hr
    exact ⟨(h.cd_fi.of_le (le_trans (by norm_cast; omega) h.farm.porch_high)).contDiffAt,
      (hr _ hz).of_le (by norm_cast; omega)⟩
  higher hh :=
    ⟨((H.higher hh).1.chamber_fi.mono (subset_univ _)).of_le
      (le_trans (by norm_cast; omega) H.seed.farm.porch_high), (H.higher hh).2⟩

variable {h : Hy Sheet}

section
variable (out : FixedOutput φ.θ.G high s.fi ci h s₀.sheet s₀.P)
include out

lemma window : TracksWindow s.fi ci h 0 s₀.fi s₀.sheet disk :=
  H.model.tracksWindow out

omit [HeaderFace] in
lemma repeats : Ev (Repeat s.fi ci h s₀.P) :=
  out.periodic.and H.pair_i.periodic

lemma arenaWindow : ArenaWindow Sector.R h s.fi ci 0 s₀.sheet s₀.fi :=
  ⟨⟨⟨_, sub_disk, (H.window out).toWindow⟩, out.tracks⟩, _, _, H.seed.arena_f⟩

lemma location : Ev (ILocation h) := by
  refine ILocation.transfer (out.valid.mono fun hv => hv.canonical) fun τ => ?_
  obtain ⟨a, -, m⟩ := exists_move_fixed H.seed.porch.P_pos 0 τ
  exact ⟨_, out.ordinary.move m (out.periodic.mono fun p => p.sheet), H.seed.iLocation.shift a⟩

lemma setting : Ev (h.Setting s.fi s₀.P 0 Sector.R) := by
  filter_upwards [H.location out, out.valid, out.periodic, H.porch, H.same_P] with i hl hv hp hs e
  rw [← e] at hp ⊢
  exact hl.setting_f hv hp hs ⟨by norm_num [Sector.R], by norm_num [Sector.R]⟩

lemma trap [RayAPI] [Sheet.GentleTransferAPI] [Sheet.BasinAPI] :
    Ev (h.Only s.fi (shell 0 Sector.R)) := by
  refine transfer_only ci (.inl rfl) ((H.setting out).mono fun h => ⟨_, h⟩) fun τ => ?_
  obtain ⟨a, -, m⟩ := exists_move_fixed H.seed.porch.P_pos 0 τ
  have w := (H.window out).move m (H.repeats out)
  have ha := H.seed.arena_f.arena_shift a
  refine ⟨_, _, _, ⟨⟨_, porch_shift_shell sub_disk a, w.toWindow⟩, w.tracks⟩, ha.setting,
    fun i hi => ?_, ha.only⟩
  exact (H.seed.strict_I.shift H.seed.valid_I.raw a) i (hi.trans (by omega))

variable [RayAPI] [PoleAPI]

lemma poles :
    ∃ (src sink : Hy (ℝ → V 3)) (κ : Hy ℝ) (b : Hy (V 2)) (k : Hy ℝ),
      Ev (h.Pole s.fi s₀.P φ.θ.a src sink κ b k) ∧
      Near (𝓝 s₀.κ) κ ∧ Near (𝓝 (s₀.rates φ.θ.a).b) b ∧ Near (𝓝 s₀.k) k := by
  have w := H.window out
  obtain ⟨src, sink, f₁, f₂, n⟩ := w.fixed_NS H.seed.periodic_I (H.repeats out)
    (by norm_num) H.seed.ns_f
  have p : Ev (Function.Periodic src s₀.P ∧ Function.Periodic sink s₀.P) := by
    filter_upwards [n, out.valid, out.periodic] with i hn hv hp
    exact hn.periodic hv hp (by norm_num)
  exact ⟨_, _, H.seed.front.pole_f.transfer out.valid out.periodic p.left p.right n w.toWindow
    out.tracks out.ordinary f₁ f₂⟩

end

variable [Sector.API]

lemma fronts (out : FixedOutput φ.θ.G high s.fi ci h s₀.sheet s₀.P)
    {src sink : Hy (ℝ → V 3)} {κ k : Hy ℝ} {b : Hy (V 2)}
    (pole : Ev (h.Pole s.fi s₀.P φ.θ.a src sink κ b k))
    (stat : Ev (|κ⁻¹ + 1/2 - φ.θ.Splan| < (φ.θ.S : ℝ)⁻¹))
    (ar : Ev (h.Arena s.fi s₀.P Sector.R κ)) :
    Ev (IFront φ r s h src sink κ b k) := by
  have hs := H.seed
  have f := hs.front
  have sec := hs.farm.sector
  have loc := H.location out
  have ar' : Ev (∃ ξ, h.Arena s.fi s₀.P Sector.R ξ ∧ ci.shift s₀.P = ci) :=
    (ar.and H.pair_i.periodic).mono fun hv => ⟨_, hv⟩
  have w := H.arenaWindow out
  have wide := Sector.transfer_wide_fixed sec.small hs.p_pos H.stable_echo hs.base
    f.wide H.tends
  have round := Sector.transfer_round_fixed sec.small hs.p_pos H.stable_echo hs.base
    f.round (tendsCOn_met H.tends)
  have round_f := Sector.transfer_round_fixed sec.small hs.p_pos H.stable_echo_f hs.base_f
    f.round_f (tendsCOn_met H.tends_f)
  have sectors := Sector.transfer_I_fixed sec.width sec ar' w f.wide_f f.sectors
  have hm : Sector.Match r s.f c s₀.f := ⟨hs.porch_gate_f, H.weak_f⟩
  have cone := Sector.transfer_cone_fixed sec.small sec.cont sec.compact hs.p_pos
    (H.gate.and H.stable_echo_f.right) hm f.cone
  have pin := Sector.transfer_pin_fixed sec.small sec.compact hs.p_pos
    (by
      filter_upwards [loc, H.gate, H.stable_echo_f, H.inside] with i hl hg hb he
      exact ⟨hg, hb.1, fun t x => le_trans (by norm_num) (hl.band t x).1.le,
        fun x hx _ => (he x hx).1, hb.2⟩)
    ar' hm hs.base_f w f.pin_f
  filter_upwards [wide, round, round_f, sectors, cone, pin, ar, loc, out.reg, H.same_P, pole, stat]
    with i wide round round_f sectors cone pin ar loc reg e pole stat
  rw [← e] at ar pole
  exact ⟨ar.setting, ar.only, loc.band, reg, pole, stat, wide, sectors.1, round, round_f,
    sectors.2, cone, pin⟩

lemma extend [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI]
    [HeaderIntro] (world : Ev (GlobalFront φ r s)) :
    Ev (Header φ r s) ∧ Near (𝓝 s₀.κ) s.κ ∧ Near (𝓝 s₀.k) s.k ∧
      Near (𝓝 (s₀.rates φ.θ.a).b) (s.rates φ.θ.a).b ∧
      (high → Tracks φ.θ.G s.sheet 0 s₀.sheet) := by
  have hs := H.seed
  obtain ⟨h, out, -⟩ := H.model.strict (by upar at hs.farm.turf.tower)
    (by norm_num) hs.strict_I
  obtain ⟨src, sink, κ, b, k, pole, nκ, nb, nk⟩ := H.poles out
  have stat : Ev (|κ⁻¹ + 1/2 - φ.θ.Splan| < (φ.θ.S : ℝ)⁻¹) :=
    (((nκ.tendsto.inv₀ hs.κ_pos.ne').add_const (1/2)).sub_const _).abs.eventually
      (gt_mem_nhds hs.front.planned)
  have ar : Ev (h.Arena s.fi s₀.P Sector.R κ) := by
    filter_upwards [H.setting out, H.trap out, pole, stat] with i st only p t
    exact ⟨st, p.laws.gentle hs.farm.porch_common (hs.farm.porch_κ t), only⟩
  have front := H.fronts out pole stat ar
  have hd : Ev (Header φ r s) := by
    filter_upwards [H.porch, world, front] with i porch w f
    exact .of_front hs.farm hs.r_lo hs.r_hi porch.p_pos porch.toCoated porch.base porch.base_f w f
  have id : Ev (s.sheet = h ∧ s.κ = κ ∧ (s.rates φ.θ.a).b = b ∧ s.k = k) := by
    filter_upwards [hd, front] with i hg f
    obtain ⟨e, -, -, n⟩ := hg.identify f
    exact ⟨e, n⟩
  exact ⟨hd, near_change nκ (id.mono fun e => e.2.1.symm),
    near_change nk (id.mono fun e => e.2.2.2.symm),
    near_change nb (id.mono fun e => e.2.2.1.symm),
    fun hh => retrack (out.higher hh) (id.mono fun e => e.1.symm)⟩

lemma spread {δ : ℝ} (hd : Ev (Header φ r s)) (ht : ITracks s ci s₀ Sector.R)
    (hδ : 0 ≤ δ) (hs : Sector.Spread φ.rho φ.ok s₀.sheet s₀.fi δ) :
    Ev (Sector.Spread φ.rho φ.ok s.sheet s.fi δ) := by
  have ar : Ev (∃ ξ, s.sheet.Arena s.fi s₀.P Sector.R ξ ∧ ci.shift s₀.P = ci) := by
    filter_upwards [hd, H.same_P, H.pair_i.periodic] with i hg e hc
    exact ⟨_, e ▸ hg.arena_f, hc⟩
  have f := H.seed.front
  exact (Sector.transfer_spread_fixed H.seed.farm.sector.width
    H.seed.farm.sector hδ ar ht.zero.toArenaWindow
    f.wide_f f.sectors hs).right.right

end Prepared

/-! ## Strong convergence along marked orbits -/

namespace Prepared
open Geometry.Sheet

variable [HeaderFace] (H : Prepared high φ r s c ci ce s₀)
include H

lemma orbitFlow (x : V 3) (t : ℝ)
    {m : ℕ∞ω} (hm : m = 0 ∨ m = φ.θ.G ∧ high) :
    TendsCAt m uf (fun _ => inputs (ray s.fi)) (inputs (ray s₀.fi))
      (0, s₀.sheet.phase 0 x, t) := by
  have hv := H.seed.valid_I
  have ht : Through s₀.fi disk 0 (s₀.sheet.phase 0 x) t := by
    refine ⟨hv.lives .., fun t _ => ?_⟩
    change tx _ (pRay _ _ _ _).1 ∈ disk
    rw [hv.invariant]
    exact sub_disk (H.seed.arena_f.setting.pt_mem _ _)
  rcases hm with rfl | ⟨rfl, hh⟩
  · exact H.weak_fi.flow _ ht
  exact (ht.lives.tends ((show 1 ≤ (5 : ℕ∞ω) by decide).trans H.seed.farm.porch_five)
    (by simp)
    (fun _ _ => ((H.higher hh).1.chamber_fi _ trivial).of_le
      (le_trans (by norm_cast; omega) H.seed.farm.porch_high))
    (fun _ hu => H.weak_fi.eventually_regular _ (ht.mem _ hu))).1

lemma orbits {m : ℕ∞ω} (hm : m = 0 ∨ m = φ.θ.G ∧ high)
    (hd : Ev (Header φ r s)) (ht : ITracks s ci s₀ Sector.R)
    (tr : Tracks m s.sheet 0 s₀.sheet) :
    TendsCOn m uf (fun _ => s.src) s₀.src univ ∧
    TendsCOn m uf (fun _ => s.sink) s₀.sink univ ∧
    TendsCOn m uf (fun _ => s.red) s₀.red univ := by
  have phase (t : ℝ) {x : V 3} (hx : rad x = 1) :
      TendsCAt m uf (fun _ => Function.uncurry s.sheet.phase)
        (Function.uncurry s₀.sheet.phase) (t, x) := by
    simpa only [add_zero] using! tr.phase t hx
  have orbit (q : Shell → ℝ → V 3)
      (ho : ∀ {s}, Header φ r s → s.sheet.Orbit s.fi (q s))
      (f : Follows (q s) 0 (q s₀)) :
      TendsCOn m uf (fun _ => q s) (q s₀) univ := by
    intro t _
    have z : TendsCAt m uf (fun _ (_ : ℝ) => 0) (fun _ => (0 : ℝ)) t := tendsCAt_fixed
    have e := (z.prodMk (tendsCAt_const f.center.tendsto)).andThen
      (phase 0 ((ho H.seed).rad 0))
    have flow := (z.prodMk (e.prodMk tendsCAt_id)).andThen (H.orbitFlow _ _ hm)
    refine (flow.fst.post (contDiffAt_angle ?_)).congr ?_ ?_
    · have v := H.seed.valid_I
      apply rad_pos_iff.mp
      change 0 < rad (pRay _ _ (s₀.sheet.phase 0 _) _).1
      rw [v.invariant, v.rad_phase]
      exact v.pos _ _
    · filter_upwards [tendsto_fst.eventually hd] with y hy
      exact (ho hy).step 0 y.2
    · exact Eventually.of_forall fun y => (ho H.seed).step 0 y
  have src := orbit Shell.src (fun h => h.ns_f.sourcePole.orbit) ht.zero.src
  refine ⟨src, orbit Shell.sink (fun h => h.ns_f.sinkPole.orbit) ht.zero.sink, fun t ht => ?_⟩
  exact (tendsCAt_id.prodMk (src t ht)).andThen
    (phase t (H.seed.ns_f.sourcePole.orbit.rad t))

lemma rates [Frame.ReadingAPI] (hh : high) (hd : Ev (Header φ r s))
    (ht : ITracks s ci s₀ Sector.R) :
    Near (𝓝 (s₀.rates φ.θ.a)) (s.rates φ.θ.a) := by
  -- Use a constant plot, now for the actual metric.
  have hs := H.seed
  have hP : Near (𝓝 s₀.P) s.P :=
    near_change (show Near (𝓝 s₀.P) s₀.P from tendsto_const_nhds)
      (H.same_P.mono fun e => e.symm)
  have family : Frame.Follow φ.θ.a 2 uf (fun _ _ => s.P) (fun _ _ => s.i)
      (fun _ _ => s.red 0) (fun _ => s₀.P) (fun _ => s₀.i) (fun _ => s₀.red 0) (0 : ℝ) := {
    periodic := Eventually.of_forall fun _ => congrFun hs.porch.period_i
    eventually_periodic := (tendsto_fst.eventually hd).mono fun _ h => congrFun h.porch.period_i
    tends_period := tendsCAt_const hP.tendsto
    present := hs.frame_red
    fixed := Eventually.of_forall fun _ => hs.frame_red.toFixed
    eventually_fixed := (tendsto_fst.eventually hd).mono fun _ h => h.frame_red.toFixed
    continuous := continuousAt_const
    tendsto := ht.zero.red.center.tendsto.comp tendsto_fst
    plot t _ := plotAt_of_symm
      (tendsCAt_id.snd.andThen
        (((H.higher hh).1.chamber_i _ trivial).of_le hs.farm.porch_two))
      le_rfl (hs.lives_red 0 t).finish.1.sliced
      (Eventually.of_forall fun _ => back_symm ..)
      (Eventually.of_forall fun _ => back_symm ..)
  }
  exact ((family.facts le_rfl).tends_read (k := 0) le_rfl).uf_near (y := 0) tendsto_const_nhds

omit [HeaderFace] in
lemma weak_i : Weak uf (fun _ => s.i) (@ci) s₀.i {z | rad (sp z) ∈ Ioo φ.rho 0.14} := by
  have he {s : Shell} (h : Porch φ s) : EqOn s.fi s.i {z | rad (sp z) ∈ Ioo φ.rho 0.14} :=
    fun _ hz => (Shell.notMem_dirty.mp (Shell.notMem_of_clean h.clean hz.1.le)).symm.eq_of_nhds
  exact weak_congrOn
    (H.weak_fi.mono (isOpen_Ioo.preimage r_cont) (fun _ hz => hz.2))
    (he H.seed.porch) (H.porch.mono he)

lemma transfer [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI]
    [HeaderIntro] [HeaderWorld] [Sector.API] [ICycleAPI] [Frame.ReadingAPI]
    [Signal.FlashAPI] [Ward.API] [Damping.TransferAPI] [EdgeTransfer]
    (he : GoodE φ s s₀) :
    HeaderLimit φ r s c ci ce s₀ ∧
    (high → FaceConvergence φ uf (@s) s₀) := by
  obtain ⟨hd, nκ, nk, nb, tr⟩ := H.extend (H.world he)
  have ht := H.cycle.transfer H.seed (hd.mono fun h => ⟨_, _, h⟩)
  refine ⟨⟨H.toWeakShell, H.seed, hd, H.weak_fi, H.weak_i, H.weak_e, H.inside, ht,
     (H.orbits (.inl rfl) hd ht ht.zero.ordinary).2.2, nκ, nk, nb, H.edge, H.spread hd ht⟩,
     fun hh => ?_⟩
  obtain ⟨src, sink, red⟩ := H.orbits (.inr ⟨rfl, hh⟩) hd ht (tr hh)
  refine ⟨?_, src, sink, red, H.rates hh hd ht, nκ, nk⟩
  simpa only [Tracks, Sheet.shift_zero] using tr hh

end Prepared

/-! ## Preparing a strong transfer -/

def outer := {z : V 4 | 0.112 < rad (sp z)}

omit [SiteCore] in
lemma open_outer : IsOpen outer := isOpen_lt continuous_const r_cont

section

variable {ι : Type} {l : Filter ι} {u : ι → Shell}
  (hs : Header φ r s₀) (ht : StrongShell φ l u s₀)
include hs ht

lemma strong_edge : EdgeLimit l (fun i => (u i).e) s₀.e s₀.P rim stop φ.θ.G := by
  have hp := porch_transfer hs ht.same ht.coated
    (ht.tends.of_le bot_le) (ht.tends_f.of_le bot_le)
  refine ⟨hs.porch.edge, (hp.and ht.same_P).mono (fun _ h => h.2 ▸ h.1.edge),
    outer, open_outer, fun _ hz => (band_edge hs hz).1,
    (ht.chamber_e.of_le hs.farm.porch_high).mono (subset_univ _),
    fun _ hz => hs.base.sliced_e (le_of_lt hz),
    hp.mono fun _ h _ hz => h.base.sliced_e (le_of_lt hz)⟩

lemma strong_good [HeaderWorld] [EdgeTransfer] :
    ∀ᶠ i in l, EGood (u i).e s₀.P rim stop φ.crease φ.θ.G φ.K φ.locus := by
  obtain ⟨_, _, hle, ht⟩ := ht.coarsen.exists
  exact ((strong_edge hs ht).stability.good hs.farm.pinZone hs.egood).filter_mono hle

end

lemma prepare_strong [HeaderWorld] [Damping.TransferAPI] (hs : Header φ r s₀)
    (ht : StrongShell φ uf (@s) s₀) :
    Prepared True φ r s Corr.unit Corr.unit Corr.unit s₀ := by
  have weak : WeakShell φ r s Corr.unit s₀ := by
    have h := ht.tends_f.of_le hs.farm.porch_two
    refine ⟨ht.same, ht.coated, ht.tends.of_le bot_le, ht.tends_f.of_le bot_le,
      ev_const.mpr ⟨fun _ => rfl, fun _ => rfl⟩,
      ev_const.mpr (fun _ _ => Corr.regular_unit ..), X, Sector.stage_subset,
      (plus_of_tends (baseLimit_met hs.base_f.good h) (tendsCOn_met h)).toWeak⟩
  have echo : Ev (Echo s₀.p s.g) := by
    filter_upwards [weak.same, weak.coated] with i hp hc
    rw [← hp]; exact hc.echo
  have ma := hs.ma.ev hs.p_pos hs.echo echo (ht.tends.of_le hs.farm.porch_two)
  have ward := W14.of_tends ((ht.tends.mono wardRegion_subset).of_le
    (le_trans (by decide) hs.farm.porch_two))
  refine ⟨⟨weak, hs, ma, ward⟩, ?_, ?_, ev_const.mpr (fun _ _ => ⟨rfl, rfl⟩),
    fun _ => ⟨ht, ev_const.mpr rfl⟩⟩
  · have h := (ht.chamber_fi.of_le hs.farm.porch_two).mono (subset_univ disk)
    have b := baseLimit_of_symm open_disk h (fun _ hz => hs.base_f.sliced_i (le_of_lt hz))
      (fun _ _ => Eventually.of_forall fun _ => back_symm ..)
    exact ⟨ev_const.mpr rfl, ev_const.mpr (fun _ _ => Corr.regular_unit ..),
      disk, subset_rfl, (plus_of_tends b h).toWeak⟩
  · have h := (ht.chamber_e.of_le hs.farm.porch_two).mono (subset_univ outer)
    have b := baseLimit_of_symm open_outer h (fun _ hz => hs.base.sliced_e (le_of_lt hz))
      (fun _ _ => Eventually.of_forall fun _ => back_symm ..)
    exact ⟨ev_const.mpr rfl, ev_const.mpr (fun _ _ => Corr.regular_unit ..),
      outer, fun _ hz => hz.1, (plus_of_tends b h).toWeak⟩

/-! ## Preparing a weak transfer -/

lemma Porch.eq_outer {s : Shell} (h : Porch φ s) {U} (hu : U ⊆ outer) :
    EqOn (ge s.f) s.e U := by
  intro z hz
  have clean : switch z ∉ s.dirty := by
    apply Shell.notMem_of_clean h.clean
    rw [sp_switch]
    exact h.farm.rho_lt.le.trans (le_trans (by norm_num) (le_of_lt (hu hz)))
  have e : s.g (ofE z) = s.f (ofE z) := (Shell.eq_off clean).eq_of_nhds
  change pull (EAlg.mat (s.f (ofE z))) _ = pull (EAlg.mat (s.g (ofE z))) _
  rw [e]

namespace Preliminary
open SmoothBranching.Extensions

variable (H : Preliminary φ r s c s₀)
include H

lemma cut_bound : radiusAt (1 / 2) ≤ r :=
  radiusAt_half.le.trans (le_trans (by norm_num) H.seed.r_lo)

lemma stage_i {z : V 4} (hz : rad (sp z) ≤ 0.14) : ofI z ∈ Sector.stage r :=
  ⟨ofI_ne z, (lat_ofI_le H.cut_bound).mpr
    (hz.trans (le_trans (by norm_num) H.seed.r_lo))⟩

lemma period_corr (ch : Ch) :
    Ev ((backCorr ch s₀.f s.f c).shift s₀.P = backCorr ch s₀.f s.f c) := by
  filter_upwards [H.corr_echo, H.stable_echo_f] with i hc he
  exact backCorr_period ch H.seed.echo_f he.2 hc.1 hc.2

variable [ChangeAPI]

lemma regular_corr (ch : Ch) (U : Set (V 4)) (hu : MapsTo (place ch) U (Sector.stage r))
    (hf : ∀ {s}, Porch φ s → U ⊆ face ch s.f) :
    Ev (∀ z ∈ U, (backCorr ch s₀.f s.f c).Regular (φ.θ.G + 5 : ℕ) z) := by
  filter_upwards [H.porch, H.corr_regular] with i hs hc z hz
  have h := H.seed.porch
  exact regular_backCorr (WithTop.coe_le_coe.mpr le_top) h.live_f hs.live_f
    (h.cd_f.of_le h.farm.porch_high) (hs.cd_f.of_le hs.farm.porch_high)
    (hf h hz) (hf hs hz) (hc _ (hu hz))

lemma pull_back (ch : Ch) {U W : Set (V 4)} (ho : IsOpen U) (hf : U ⊆ face ch s₀.f)
    (hm : MapsTo (place ch) U W) (w : Weak uf (fun _ => met s.f) (@c) (met s₀.f) W) :
    Weak uf (fun _ => back ch s.f) (fun _ => backCorr ch s₀.f s.f c)
      (back ch s₀.f) U :=
  have hr : ∀ z ∈ U, (atlas ch).Ready (met s₀.f) z :=
    fun z hz => H.seed.porch.live_f.ready z (hf hz)
  w.changeWeak (C := atlas ch) (Ci := fun _ => atlas ch) ho hm hr
    (fun _ hz => (hr _ hz).fixed) (baseLimit_self w.op w.regular)
    (fun z hz => ((w.regular z hz).cd.of_le (by decide)).tendsCAt)

lemma pair_i : ChamberPair s₀.P (φ.θ.G + 5) disk s.fi (iCorr s c s₀) s₀.fi := by
  obtain ⟨_, hW, w⟩ := H.weak_f
  have hf {s : Shell} (h : Porch φ s) : disk ⊆ face .i s.f :=
    fun _ hz => h.base_f.face_i (le_of_lt hz)
  have hm : MapsTo (place .i) disk (Sector.stage r) :=
    fun _ hz => H.stage_i (le_of_lt hz)
  exact ⟨H.period_corr _, H.regular_corr _ _ hm hf, disk, subset_rfl,
    H.pull_back _ open_disk (hf H.seed.porch) (hm.mono le_rfl hW) w⟩

lemma pair_e : ChamberPair s₀.P (φ.θ.G + 5) (band r) s.e (eCorr s c s₀) s₀.e := by
  obtain ⟨W, hW, w⟩ := H.weak_f
  have hm : MapsTo (place .e) (band r) (Sector.stage r) :=
    fun _ hz => ⟨ofE_ne _, (lat_ofE_le H.cut_bound).mpr hz.2⟩
  let U := outer ∩ ofE ⁻¹' W
  have hu : U ⊆ outer := inter_subset_left
  have ho : IsOpen U := open_outer.inter (w.op.preimage contDiff_ofE.continuous)
  refine ⟨H.period_corr _, H.regular_corr _ _ hm (fun h _ hz => h.base_f.face_e hz.1.le),
    U, fun _ hz => ⟨hz.1, hW (hm hz)⟩, ?_⟩
  exact weak_congrOn (H.pull_back .e ho (fun _ hz => H.seed.base_f.face_e (le_of_lt (hu hz)))
    (fun _ hz => hz.2) w) (H.seed.porch.eq_outer hu) (H.porch.mono fun h => h.eq_outer hu)

lemma prepared : Prepared False φ r s c (iCorr s c s₀) (eCorr s c s₀) s₀ where
  toPreliminary := H
  pair_i := H.pair_i
  pair_e := H.pair_e
  inside := by
    filter_upwards [H.porch, H.corr_regular] with i h hc z hz
    exact inside_corr H.seed.porch.live_f h.live_f hz
      (hc _ (H.stage_i (inside_14 hz))).fiber
  higher := False.elim

lemma pin_plus [HeaderWorld] {e₀ : Phase}
    (tan : Pin.Tangency s₀.e s₀.P φ.K e₀) (hp : PinPlusX s c s₀ e₀) :
    PinPlus s.e (eCorr s c s₀) s₀.e s₀.P e₀ := by
  obtain ⟨W, hW, w⟩ := hp
  let U := outer ∩ ofE ⁻¹' W
  have hu : U ⊆ outer := inter_subset_left
  have ho : IsOpen U := open_outer.inter (w.op.preimage contDiff_ofE.continuous)
  have hr : ∀ z ∈ U, (atlas .e).Ready (met s₀.f) z :=
    fun z hz => H.seed.porch.live_f.ready z (H.seed.base_f.face_e (le_of_lt (hu hz)))
  have w' := w.changePlus (C := atlas .e) (Ci := fun _ => atlas .e) ho
    (fun _ hz => hz.2) hr (fun _ hz => (hr _ hz).fixed) (baseLimit_self w.op w.regular)
    (fun z hz => ((w.regular z hz).cd.of_le (by decide)).tendsCAt)
  have p : Plus uf (fun _ => s.e) (fun _ => eCorr s c s₀) s₀.e U :=
    plus_congrOn w' (H.seed.porch.eq_outer hu) (H.porch.mono fun h => h.eq_outer hu)
  intro n
  refine ⟨U, fun t => ⟨(tan.stays t).lives, fun u _ => ?_⟩,
    p.congr (shift_metric H.period_e n) (shift_corr H.pair_e.periodic n)⟩
  exact ⟨(band_edge H.seed (H.seed.farm.pinZone.sub (tan.stays u).finish)).1, hW u⟩

end Preliminary

/-! ## Transfer theorems -/

open Geometry.Sheet

variable [HeaderFace] [HeaderIntro] [HeaderWorld] [ICycleAPI] [Frame.ReadingAPI]
  [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI] [Sector.API]
  [Signal.FlashAPI] [Ward.API] [Damping.TransferAPI] [EdgeTransfer]

lemma strong_uf (hs : Header φ r s₀) (ht : StrongShell φ uf (@s) s₀) :
    HeaderLimit φ r s Corr.unit Corr.unit Corr.unit s₀ ∧
    FaceConvergence φ uf (@s) s₀ :=
  let ⟨h, f⟩ := (prepare_strong hs ht).transfer (strong_good hs ht)
  ⟨h, f trivial⟩

public theorem makeHeaderStrong : HeaderStrong where
  edgeLimit := strong_edge
  strong hs ht :=
    eventually_iff_near.mpr fun _ hi => (strong_uf hs (ht.reindex hi.tendsto)).1.header
  faceConvergence {ι l _ φ r u s₀} hs ht := by
    have f (i : Hy ι) (hi : Near l i) : FaceConvergence φ uf (fun _ => u i) s₀ :=
      (strong_uf hs (ht.reindex hi.tendsto)).2
    have seed : FaceConvergence φ uf (fun _ => s₀) s₀ :=
      (strong_uf hs hs.coated.strong_const).2
    exact {
      sheet x hx := .of_near (seed.sheet x hx).contDiffAt fun i hi => (f i hi).sheet x hx
      src x hx := .of_near (seed.src x hx).contDiffAt fun i hi => (f i hi).src x hx
      sink x hx := .of_near (seed.sink x hx).contDiffAt fun i hi => (f i hi).sink x hx
      red x hx := .of_near (seed.red x hx).contDiffAt fun i hi => (f i hi).red x hx
      rates := tendsto_iff_near.mpr fun i hi => (f i hi).rates
      κ := tendsto_iff_near.mpr fun i hi => (f i hi).κ
      k := tendsto_iff_near.mpr fun i hi => (f i hi).k
    }

public theorem makeHeaderWeak [ChangeAPI] : HeaderWeak where
  weakLimit {φ r s s₀ c e₀} hs tan ht hp ma ward := by
    have H := Preliminary.mk ht hs ma ward
    have pp (h : φ.pinned = true) := H.pin_plus (tan h) (hp h)
    have good : Prepared.GoodE φ s s₀ := by
      cases h : φ.pinned
      · unfold Prepared.GoodE
        rw [(hs.farm.unpinned h).1]
        exact .of_forall (fun {_} => EGood_empty)
      · exact H.prepared.edge.repeating.good hs.farm.pinZone hs.egood (tan h) (pp h)
    exact ⟨(H.prepared.transfer good).1, pp⟩
  strongLimit hs ht := (strong_uf hs ht).1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Cal.makeHeaderStrong SmoothBranching.Cal.makeHeaderWeak

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cal
