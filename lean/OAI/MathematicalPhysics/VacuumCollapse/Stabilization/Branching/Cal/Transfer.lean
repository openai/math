module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Intro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.PoleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.ReadingAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Damping.TransferAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Damping
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSPathCourseBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ChangeFace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSBlocksChartBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Weak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

open scoped Names

open_stabilization_methods

/-!
# Transfer of the header

Proofs of `HeaderStrong` and `HeaderWeak`. Unified fixed-period transfer,
optionally with high comparisons (`high`). See `Weak` for background. Both
correction conventions (identity and chamber corrections derived from a
physical one) are needed. Weak comparisons in physical coordinates are on
the fake. Here we localize to chamber I and keep the fake.

Proof map:

* Given weak comparisons (`Prepared`), use strict graph transfer on the fake.
  Recapture `Only`; transfer also the precise rates at the poles, giving
  gentleness of the new graph. Use sector transfer. If we know that we have
  a header, this identifies all I readings; here we can also simply appeal
  to `ICycleAPI` for various tracking clauses. Promote to high-order convergence
  if requested (also for the poles and the red ray by finite-slab comparisons).
* Pair such a comparison with a mirrored one to secure also full track tests
  in both directions. Include the damping and killing tests so we can now
  conclude we do have a header.
* Discharge hypotheses. In weak comparison pass corrections through charts;
  for strong comparison use smooth convergence in charts. Revert from NSA
  wherever requested.
-/

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching
open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Ultra Branching.Cyl SmoothBranching.Cyl SmoothBranching.World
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

end

/-! ## Before transfer -/

def disk := {z : V 4 | rad (sp z) < 0.14}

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

variable [SiteCore]

structure Preliminary (φ : Farm) (r : ℝ) (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) :
    Prop extends WeakShell φ s c s₀ where
  seed : Header φ r s₀

structure Prepared (high : Prop) (φ : Farm) (r : ℝ) (s : Hy Shell)
    (c ci : Hy Corr) (s₀ : Shell) : Prop extends Preliminary φ r s c s₀ where
  pair_i : ChamberPair s₀.P (φ.θ.G + 5) disk s.fi ci s₀.fi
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

variable {high : Prop} {s : Hy Shell} {c ci : Hy Corr}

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

lemma period_fi : Ev (Bichar.shift s₀.P s.fi = s.fi) :=
  H.stable_echo_f.mono fun h => funext (h.2.back .i)

end Preliminary

namespace Prepared

variable (H : Prepared high φ r s c ci s₀)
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

end Prepared

/-! ## I front -/

namespace Prepared

open SmoothBranching.Geometry.Sheet

variable [HeaderFace] (H : Prepared high φ r s c ci s₀)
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
    Ev (IFront φ s h src sink κ b k) := by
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
  have sectors := Sector.transfer_I_fixed hs.farm.velocity sec ar' w f.wide_f f.sectors
  filter_upwards [wide, round, round_f, sectors, ar, loc, out.reg, H.same_P, pole, stat]
    with i wide round round_f sectors ar loc reg e pole stat
  rw [← e] at ar pole
  exact ⟨ar.setting, ar.only, loc.band, reg, pole, stat, wide, sectors.1, round, round_f,
    sectors.2⟩

lemma extend [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI]
    [HeaderIntro] :
    Ev (∃ h src sink κ b k, IFront φ s h src sink κ b k) ∧
    (Ev (Header φ r s) → Near (𝓝 s₀.κ) s.κ ∧ Near (𝓝 s₀.k) s.k ∧
      Near (𝓝 (s₀.rates φ.θ.a).b) (s.rates φ.θ.a).b ∧
      (high → Tracks φ.θ.G s.sheet 0 s₀.sheet)) := by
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
  refine ⟨front.mono (fun f => ⟨_,_,_,_,_,_, f⟩), fun hd => ?_⟩
  have id : Ev (s.sheet = h ∧ s.κ = κ ∧ (s.rates φ.θ.a).b = b ∧ s.k = k) := by
    filter_upwards [hd, front] with i hg f
    obtain ⟨e, -, -, n⟩ := hg.identify f
    exact ⟨e, n⟩
  exact ⟨near_change nκ (id.mono fun e => e.2.1.symm),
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
  exact (Sector.transfer_spread_fixed H.seed.farm.velocity H.seed.farm.sector hδ ar
    ht.zero.toArenaWindow f.wide_f f.sectors hs).right.right

end Prepared

/-! ## Strong convergence along marked orbits -/

namespace Prepared

open SmoothBranching.Geometry.Sheet

variable [HeaderFace] (H : Prepared high φ r s c ci s₀)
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
    fun _ hz => ((Shell.notMem_dirty (hz.2.le.trans (by norm_num))).mp
      (Shell.notMem_of_clean h.clean hz.1.le)).symm.eq_of_nhds
  exact weak_congrOn
    (H.weak_fi.mono (isOpen_Ioo.preimage r_cont) (fun _ hz => hz.2))
    (he H.seed.porch) (H.porch.mono he)

lemma transfer [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI]
    [HeaderIntro] [Sector.API] [ICycleAPI] [Frame.ReadingAPI]
    (hd : Ev (Header φ r s)) :
    HeaderLimit φ r s c ci s₀ ∧
    (high → FaceConvergence φ uf (@s) s₀) := by
  obtain ⟨nκ, nk, nb, tr⟩ := H.extend.2 hd
  have ht := H.cycle.transfer H.seed (hd.mono fun h => ⟨_, _, h⟩)
  refine ⟨⟨H.toWeakShell, H.seed, hd, H.weak_fi, H.weak_i, H.inside, ht,
     (H.orbits (.inl rfl) hd ht ht.zero.ordinary).2.2, nκ, nk, nb, H.spread hd ht⟩,
     fun hh => ?_⟩
  obtain ⟨src, sink, red⟩ := H.orbits (.inr ⟨rfl, hh⟩) hd ht (tr hh)
  refine ⟨?_, src, sink, red, H.rates hh hd ht, nκ, nk⟩
  simpa only [Tracks, Sheet.shift_zero] using tr hh

end Prepared

/-! ## Preparing a strong transfer -/

lemma prepare_strong (hs : Header φ r s₀)
    (ht : StrongShell φ uf (@s) s₀) :
    Prepared True φ r s Corr.unit Corr.unit s₀ := by
  have weak : WeakShell φ s Corr.unit s₀ := by
    have h := ht.tends_f.of_le hs.farm.porch_two
    refine ⟨ht.same, ht.coated, ht.tends.of_le bot_le, ht.tends_f.of_le bot_le,
      ev_const.mpr ⟨fun _ => rfl, fun _ => rfl⟩,
      ev_const.mpr (fun _ _ => Corr.regular_unit ..),
      (plus_of_tends (baseLimit_met hs.base_f.good h) (tendsCOn_met h)).toWeak⟩
  refine ⟨⟨weak, hs⟩, ?_, ev_const.mpr (fun _ _ => ⟨rfl, rfl⟩),
    fun _ => ⟨ht, ev_const.mpr rfl⟩⟩
  have h := (ht.chamber_fi.of_le hs.farm.porch_two).mono (subset_univ disk)
  have b := baseLimit_of_symm open_disk h (fun _ hz => hs.base_f.sliced_i (le_of_lt hz))
    (fun _ _ => Eventually.of_forall fun _ => back_symm ..)
  exact ⟨ev_const.mpr rfl, ev_const.mpr (fun _ _ => Corr.regular_unit ..),
    disk, subset_rfl, (plus_of_tends b h).toWeak⟩

/-! ## Preparing a weak transfer -/

namespace Preliminary
open SmoothBranching.Extensions

variable (H : Preliminary φ r s c s₀)
include H

lemma period_corr (ch : Ch) :
    Ev ((backCorr ch s₀.f s.f c).shift s₀.P = backCorr ch s₀.f s.f c) := by
  filter_upwards [H.corr_echo, H.stable_echo_f] with i hc he
  exact backCorr_period ch H.seed.echo_f he.2 hc.1 hc.2

variable [ChangeAPI]

lemma regular_corr (ch : Ch) (U : Set (V 4)) (hu : MapsTo (place ch) U X)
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
  have hf {s : Shell} (h : Porch φ s) : disk ⊆ face .i s.f :=
    fun _ hz => h.base_f.face_i (le_of_lt hz)
  have hm : MapsTo (place .i) disk X :=
    fun _ _ => ofI_ne _
  exact ⟨H.period_corr _, H.regular_corr _ _ hm hf, disk, subset_rfl,
    H.pull_back _ open_disk (hf H.seed.porch) hm H.weak_f⟩

lemma prepared : Prepared False φ r s c (iCorr s c s₀) s₀ where
  toPreliminary := H
  pair_i := H.pair_i
  inside := by
    filter_upwards [H.porch, H.corr_regular] with i h hc z hz
    exact inside_corr H.seed.porch.live_f h.live_f hz
      (hc _ (ofI_ne _)).fiber
  higher := False.elim

open SmoothBranching.PRS SmoothBranching.PRS.ChangeFace

omit H [SiteCore] [ChangeAPI] in
lemma corr_echo_iff {p : ℕ} {c : Corr} : CorrEcho p c ↔ Echo p c.fwd ∧ Echo p c.bwd := by
  rw [CorrEcho, exp_shift]
  exact ⟨fun e => ⟨fun x => congrArg (fun d => d.fwd x) e, fun x => congrArg (fun d => d.bwd x) e⟩,
    fun ⟨a,b⟩ => Corr.ext (funext a) (funext b)⟩

lemma mirrored [HeaderWorld] : Preliminary φ r s.rev (turned true s₀.f s.f c) s₀.rev where
  same := H.same
  seed := H.seed.rev
  coated := H.coated.mono Coated.rev
  tends := tendsCOn_face (by decide) H.tends true
  tends_f := tendsCOn_face (by decide) H.tends_f true
  corr_echo := (H.corr_echo.and H.stable_echo_f).mono fun h =>
    corr_echo_iff.mp (turned_echo _ H.seed.echo_f h.2.2 (corr_echo_iff.mpr h.1))
  corr_regular := by
    filter_upwards [H.porch, H.corr_regular] with i h hc x hx
    have h₀ := H.seed.porch
    refine (ready true h.live_f x hx).backCorr_regular (ready true h₀.live_f x hx)
      ?_ (hc _ ((turn_mem (b := true)).mpr hx))
    filter_upwards [isOpen_X.eventually_mem hx] with y hy
    have hm := (turn_mem (b := true)).mpr hy
    exact ⟨(contDiffAt_turn true hy).of_le (WithTop.coe_le_coe.mpr le_top), contDiffAt_const,
      contDiffAt_met ((h.isCd_f.contDiffAt hm).of_le h.farm.porch_high),
      contDiffAt_met ((h₀.isCd_f.contDiffAt hm).of_le h₀.farm.porch_high)⟩
  weak_f := by
    have w := H.weak_f
    have hr := ready true H.seed.porch.live_f
    have h := w.changeWeak (Ci := fun _ => turnMap true) isOpen_X
      (fun _ hx => (turn_mem (b := true)).mpr hx) hr (fun _ hx => (hr _ hx).fixed)
      (baseLimit_self w.op w.regular)
      (fun _ hx => ((w.regular _ hx).cd.of_le (by decide)).tendsCAt)
    rw [turnMetric _ H.seed.isCd_f.at_zero] at h
    exact h.congr (H.porch.mono fun hs => turnMetric _ hs.isCd_f.at_zero) .rfl

end Preliminary

/-! ## Paired transfer -/

namespace Prepared
open SmoothBranching.Ultra.Extensions

variable {d di : Hy Corr} (H : Prepared high φ r s c ci s₀)
include H

lemma prism [HeaderWorld] [Coord.RobustAPI] [Coord.KillingAPI]
    (hw : W14 s.g s₀.g) : Ev (PrismWard s.g) := by
  have hs := H.seed
  have hj : 50 ≤ (φ.j : ℕ∞ω) := by
    exact_mod_cast (show 50 ≤ φ.j by upar at hs.farm.turf.tower)
  have hp := hs.prism.transfer hs.base.good (hs.isCd.of_le hj) hs.p_pos H.tends hw
  filter_upwards [hp, H.porch, H.stable_echo] with i p h e
  exact p h.base.good (h.isCd.of_le h.farm.porch_two) e.2

lemma seam_match (k : Hy ℤ) :
    Weak uf (fun _ => Bichar.shift (Cyl.shift (k * s₀.p)) s.fi)
      (fun _ => ci.shift (Cyl.shift (k * s₀.p))) s₀.fi disk := by
  simp only [Cyl.shift_mul]
  exact H.weak_fi.congr (shift_metric H.period_fi k) (shift_corr H.pair_i.periodic k)

lemma corr_match :
    Ev (ci.shift s.P = ci ∧ ∀ z ∈ disk, ci.Regular 4 z) :=
  H.cycle.periodic.and (H.pair_i.regular.mono fun h _ hz =>
    (h _ hz).of_le (by norm_cast; omega))

variable [HeaderWorld] (K : Prepared high φ r s.rev d di s₀.rev)
include K

lemma paired_match :
    ∃ j, PRS.Flight.Match (φ.θ.S / 2) s₀.p s.p s.f s₀.f j := by
  refine ⟨fun b => if b then di else ci, H.seed.course.toBasic, ?_,
    H.same.mono (fun e => by rw [e]), ?_, ?_⟩
  · filter_upwards [H.porch, K.porch] with i h k
    have hi : 5 ≤ (φ.j : ℕ∞ω) :=
      le_trans (by norm_cast; omega) h.farm.porch_high
    refine ⟨h.p_pos, h.echo_f, h.isCd_f.of_le hi, ?_⟩
    rintro (_|_)
    · exact h.base_f
    · exact k.base_f
  · rintro (_|_)
    · exact H.corr_match
    · exact K.corr_match
  · rintro (_|_) k
    · exact H.seam_match k
    · exact K.seam_match k

open SmoothBranching.Geometry.Sheet

variable [RayAPI] [BasinAPI] [GentleTransferAPI] [Sheet.TransferAPI]
  [ChangeAPI] [LabelAPI] [LensAPI] [HeaderFace] [PoleAPI] [Sector.API] [HeaderIntro]

lemma side (ma : Ev (Damping.Ma (1.0001 / φ.θ.S) s.g)) : Ev (HostSide φ s) := by
  obtain ⟨_, hm⟩ := H.paired_match K
  have ht : Ev (∀ x, rad x ≤ φ.rho → PRS.Flight.Track s.f false x) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, hx₀, hn⟩ := (isCompact_rad_le φ.rho).exists_near hx
    exact hm.track_from PRS.Flight.bridge (H.seed.track _ hx₀) hn
  filter_upwards [ma, H.porch, H.extend.1, ht] with i ma hp hf ht
  exact ⟨hp.base, hp.base_f, ma, hf, ht⟩

lemma paired [Coord.RobustAPI] [Coord.KillingAPI] [Gear.ZephyrAPI] [PRS.Eye.ReverseAPI]
    (ma : Ev (Damping.Ma (1.0001 / φ.θ.S) s.g)) (ward : W14 s.g s₀.g) :
    Ev (Header φ r s) := by
  have rev : Ev (HostSide φ s.rev) := by
    refine K.side (d := c) (di := ci) (by simpa) ?_
    filter_upwards [ma, H.porch, K.porch] with i ma h k
    exact ma.rev k.base h.cd₂ h.p_pos h.echo
  filter_upwards [H.porch, H.prism ward, H.side K ma, rev] with i h p side opp
  exact .of_front h.farm H.seed.r_lo H.seed.r_hi h.p_pos h.toCoated p side opp

end Prepared

/-! ## Transfer theorems -/

open SmoothBranching.Geometry.Sheet

variable [HeaderFace] [HeaderIntro] [HeaderWorld] [ICycleAPI] [Frame.ReadingAPI]
  [RayAPI] [BasinAPI] [GentleTransferAPI] [PoleAPI] [Sheet.TransferAPI] [Sector.API]
  [ChangeAPI] [LensAPI] [LabelAPI] [Coord.RobustAPI] [Coord.KillingAPI]
  [Gear.ZephyrAPI] [PRS.Eye.ReverseAPI] [Damping.TransferAPI]

lemma strong_uf (hs : Header φ r s₀) (ht : StrongShell φ uf (@s) s₀) :
    HeaderLimit φ r s Corr.unit Corr.unit s₀ ∧
    FaceConvergence φ uf (@s) s₀ := by
  have H := prepare_strong hs ht
  have ma := hs.world.ma.ev hs.p_pos hs.echo H.stable_echo.right
    (ht.tends.of_le hs.farm.porch_two)
  have ward := W14.of_tends ((ht.tends.mono wardRegion_subset).of_le
    (le_trans (by decide) hs.farm.porch_two))
  obtain ⟨h, f⟩ := H.transfer (H.paired (prepare_strong hs.rev ht.rev) ma ward)
  exact ⟨h, f trivial⟩

public theorem makeHeaderStrong : HeaderStrong where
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

public theorem makeHeaderWeak : HeaderWeak where
  weakLimit hs ht ma ward := by
    have H := Preliminary.mk ht hs
    exact (H.prepared.transfer (H.prepared.paired H.mirrored.prepared ma ward)).1
  rev h := by
    have K := (Preliminary.mk h.toWeakShell h.seed).mirrored
    exact ⟨_, _, (K.prepared.transfer (h.header.mono fun hs => hs.rev)).1⟩
  strongLimit hs ht := (strong_uf hs ht).1

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.makeHeaderStrong Stabilization.Branching.Cal.makeHeaderWeak

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
