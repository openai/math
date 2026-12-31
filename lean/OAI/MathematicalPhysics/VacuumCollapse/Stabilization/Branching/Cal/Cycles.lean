module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Porch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Weak
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonShift

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal

/-!
# I tracking, including unbounded repetitions

Proof of `ICycleAPI` (see `Weak`). We transfer the strict lifted graph,
using its model slices as the locators for the transfer theorem. We then
identify that graph with the one in the headers by their uniqueness test
on the **fake** chamber. This trick allows unbounded repetitions *after*
building headers to be treated with no high rate or label comparison.
-/

set_option autoImplicit false
noncomputable section

open scoped SmoothBranching.Ultra.UPar
open SmoothBranching

open Set Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.Ultra
open SmoothBranching.Geometry.Sheet
open scoped Topology ContDiff Matrix.Norms.Elementwise

/-! ## Periodic I arena, location tracking -/

@[expose] public section
open SmoothBranching.Extensions

lemma porch_shift_shell {U : Set (V 4)} {R : ℝ} (h : shell 0 R ⊆ U) (a : ℝ) :
    shell 0 R ⊆ shiftRegion a U := by
  intro z hz
  apply h
  change rad (sp (z + tx a 0)) ∈ Icc 0 R
  rw [sp_add, sp_tx, add_zero]
  exact hz

structure ILocation (h : Sheet) : Prop where
  band : IBand h
  facing : ∀ t x, 0 < h.facing t x

lemma ILocation.shift {h : Sheet} (hl : ILocation h) (a : ℝ) :
    ILocation (h.shift a) :=
  ⟨fun t x => hl.band (t + a) x, fun t x => hl.facing (t + a) x⟩

lemma ILocation.transfer {h : Hy Sheet} (hc : Ev h.Canonical)
    (ht : ∀ τ : Hy ℝ, ∃ h₀, Tracks 0 h τ h₀ ∧ ILocation h₀) : Ev (ILocation h) := by
  suffices Ev (∀ t x, h.r t x ∈ Ioo 0.0995 0.104 ∧ 0 < h.facing t x) from
    this.mono fun H => ⟨fun t x => (H t x).1, fun t x => (H t x).2⟩
  refine ev_forall.mpr fun τ => ev_forall.mpr fun x => ?_
  obtain ⟨h₀, track, loc⟩ := ht τ
  obtain ⟨y, hy, hx⟩ := near_of_isCompact (x := angle x) (isCompact_rad_eq 1)
    (Ev.of_forall fun {_} => rad_angle x)
  have lim : Near (𝓝 (h₀.state (0, y))) (h.state (τ, x)) := by
    apply near_change (track.near hy (show Near (𝓝 (0 : ℝ)) 0 from tendsto_const_nhds) hx)
    exact hc.mono fun m => by rw [zero_add, m]
  have face : Near (𝓝 (h₀.facing 0 y)) (h.facing τ x) := by
    unfold Sheet.facing
    rw [angle_eq hy]
    exact lim.tendsto.snd_nhds.dotProduct hx.tendsto
  exact (lim.tendsto.fst_nhds.eventually (isOpen_Ioo.mem_nhds (loc.band 0 y))).and
    (face.tendsto.eventually (lt_mem_nhds (loc.facing 0 y)))

lemma retrack {k : ℕ∞ω} {h h' : Hy Sheet} {τ : Hy ℝ} {h₀ : Sheet}
    (ht : Tracks k h τ h₀) (he : Ev (h = h')) : Tracks k h' τ h₀ := by
  intro x hx
  exact (ht x hx).uf_congr fun y _ => he.mono fun e =>
    congrArg (fun a => (Sheet.shift a τ).state y) e

variable [SiteCore] {φ : Farm} {r : ℝ} {s : Shell}

lemma ILocation.setting_f {h : Sheet} (hl : ILocation h)
    (hv : h.Valid s.fi) (hp : h.Periodic s.fi s.P) (hs : Porch φ s)
    {R : ℝ} (hR : R ∈ Icc 0.112 0.14) :
    h.Setting s.fi s.P 0 R :=
  ⟨hv, hp, hl.facing, hl.band.porch_inside hR.1, hs.setup_fi hR,
    fun _ _ => (hs.cd_fi.of_le hs.farm.porch_three).contDiffAt⟩

namespace Header

variable [HeaderFace] (hs : Header φ r s)
include hs

lemma iLocation : ILocation s.sheet := ⟨hs.front.band, hs.setting.facing⟩
lemma valid_I : s.sheet.Valid s.fi := hs.front.setting_f.valid
lemma periodic_I : s.sheet.Periodic s.fi s.P := hs.front.setting_f.periodic
lemma strict_I : s.sheet.Strict s.fi (-1) (φ.θ.G + 3) :=
  fun i hi => hs.strict_f i (hi.trans (by upar at hs.farm.turf.tower))

lemma arena_R {R : ℝ} (lo : 0.112 ≤ R) (hi : R ≤ Sector.R) :
    s.sheet.Arena s.fi s.P R s.κ :=
  ⟨hs.iLocation.setting_f hs.valid_I hs.periodic_I hs.porch
      ⟨lo, hi.trans (by norm_num [Sector.R])⟩,
    hs.gentle_f, hs.front.only_f.mono fun _ hz => ⟨hz.1, hz.2.trans hi⟩⟩

end Header
end

/-- Choose a nearby period seam. -/
public lemma near_seam {P : ℝ} (hp : 0 < P) (τ : Hy ℝ) :
    ∃ (n : Hy ℤ) (a : ℝ), Near (𝓝 a) (τ - n * P) := by
  have he : Ev (∃ n : ℤ, τ - n * P ∈ Icc 0 P) := Ev.of_forall fun {_} => by
    obtain ⟨n, hn⟩ := (existsUnique_sub_zsmul_mem_Ico hp τ 0).exists
    rw [zero_add, zsmul_eq_mul] at hn
    exact ⟨n, Ico_subset_Icc_self hn⟩
  obtain ⟨n, hn⟩ := ev_exists.mp he
  obtain ⟨a, -, ha⟩ := near_of_isCompact isCompact_Icc hn
  exact ⟨n, a, ha⟩

/-! ## Producing and tracking the sheet -/

variable [SiteCore]

structure CycleCase (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) (R : ℝ) (φ : Farm) (r : ℝ) :
    Prop extends ICycle s c s₀ R where
  seed : Header φ r s₀
  target : Ev (∃ φ' r', Header φ' r' s)

namespace CycleCase

variable {s : Hy Shell} {c : Hy Corr} {s₀ : Shell} {R : ℝ} {φ : Farm} {r : ℝ}
  (H : CycleCase s c s₀ R φ r)

variable [HeaderFace]
include H

lemma arena : s₀.sheet.Arena s₀.fi s₀.P R s₀.κ := H.seed.arena_R H.lo H.hi

lemma strict : s₀.sheet.Strict s₀.fi (-1) (2 + 3) :=
  fun i hi => H.seed.strict_f i (hi.trans (by upar at H.seed.farm.turf.tower))

lemma locate (n : Hy ℤ) : Locates s₀.sheet (n * s₀.P) s₀.sheet := by
  apply H.seed.valid_I.locates.change
  apply Ev.of_forall
  intro _
  simpa only [zero_add, zsmul_eq_mul] using
    ((Sheet.shift_periodic H.seed.periodic_I.sheet).zsmul n 0).symm

lemma repeats : Ev (Repeat s.fi c s₀.sheet s.P) := by
  filter_upwards [H.target, H.multiple, H.periodic] with i ht hm hp
  obtain ⟨_, _, hs⟩ := ht
  obtain ⟨n, e⟩ := hm
  refine ⟨⟨hs.porch.P_pos, hs.porch.period_fi, ?_⟩, hp⟩
  simpa only [zero_add, nsmul_eq_mul, e, Sheet.shift_zero] using
    (Sheet.shift_periodic H.seed.periodic_I.sheet).nsmul n 0

/-- First model only in the interior, where we have regularity. -/
lemma model (n : Hy ℤ) :
    Model 2 False s.fi c s₀.sheet (n * s₀.P) s₀.fi s₀.sheet {z | rad (sp z) < R} := by
  have ho : IsOpen {z : V 4 | rad (sp z) < R} :=
    isOpen_lt (continuous_rad.comp continuous_sp) continuous_const
  obtain ⟨U, hU, hw⟩ := H.seam n
  have hv := H.seed.valid_I
  refine ⟨⟨hv, ?_, hw.mono ho (fun _ hz => hU ⟨rad_nonneg _, le_of_lt hz⟩)⟩,
    ⟨_, H.seed.periodic_I⟩, H.locate n, ?_, False.elim⟩
  · intro t x _
    change rad _ < R
    rw [sp_pt, hv.rad_phase]
    exact (H.arena.setting.inside t x).2
  intro y hy
  filter_upwards [tendsto_fst.eventually H.target, tendsto_fst.eventually H.regular,
    tendsto_snd.eventually (ho.eventually_mem hy)] with z ht hr hz
  let : UIdx := z.1
  obtain ⟨φ', _, hs⟩ := ht
  have cd : ContDiff ℝ (↑(2 + 3 : ℕ)) s.fi :=
    hs.porch.cd_fi.of_le (le_trans (by norm_cast; omega) hs.farm.porch_high)
  refine ⟨(cd.comp (f := (· + tx (n * s₀.P) 0)) (contDiff_id.add contDiff_const)).contDiffAt,
    ((hr _ ?_).of_shift).of_le (by decide)⟩
  refine ⟨rad_nonneg _, ?_⟩
  rw [sp_add, sp_tx, add_zero]
  exact le_of_lt hz

variable [RayAPI]

/-- The sheet tracks the seed after recentering on any seam. -/
structure TracksSheet (s : Hy Shell) (c : Hy Corr) (s₀ : Shell) : Prop where
  tracks (n : Hy ℤ) : Tracks 1 (s.sheet.corrected c) (n * s₀.P) s₀.sheet
  wedge : ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ Ev (Wedge s.fi c s.sheet (-1) 1 T ε)

lemma sheet [Sheet.TransferAPI] : TracksSheet s c s₀ := by
  -- Transfer from the strict seed model.
  have hv := H.seed.valid_I
  obtain ⟨h, out, -, T, ε, hT, hε, hw⟩ :=
    Sheet.TransferAPI.strict False (le_refl 2) (σ := -1) (by norm_num) H.repeats
      (by
        intro τ
        obtain ⟨n, a, ha⟩ := near_seam H.seed.porch.P_pos τ
        have m := (H.model n).shift ha
        simp only [sub_add_cancel] at m
        exact ⟨_, _, _, m, H.strict.shift hv.raw a⟩)
  -- Locate and identify the transferred sheet.
  have hl : Ev (ILocation h) := by
    refine ILocation.transfer (out.valid.mono fun hh => hh.canonical) fun τ => ?_
    obtain ⟨n, a, ha⟩ := near_seam H.seed.porch.P_pos τ
    have t := (out.ordinary hv.canonical (H.locate n)).shift ha
    simp only [sub_add_cancel] at t
    exact ⟨_, t, H.seed.iLocation.shift a⟩
  have he : Ev (h = s.sheet) := by
    filter_upwards [H.target, out.valid, hl] with i ht hh hl
    obtain ⟨_, _, hs⟩ := ht
    exact hs.sheet_unique_f _ hh hl.band
  refine ⟨fun n => retrack (out.tracks hv.canonical (H.locate n)) ?_, T, ε, hT, hε, ?_⟩
  · exact he.mono fun e => by rw [e]
  · filter_upwards [hw, he] with i hw he
    exact he ▸ hw

variable [Sheet.TransferAPI]

lemma window (n : Hy ℤ) : ∃ U, shell 0 R ⊆ U ∧
    TracksWindow s.fi c s.sheet (n * s₀.P) s₀.fi s₀.sheet U := by
  obtain ⟨U, hU, hw⟩ := H.seam n
  refine ⟨U, hU, ⟨H.seed.valid_I, fun t x _ => hU (H.arena.setting.pt_mem t x), hw⟩,
    ?_, H.sheet.tracks n⟩
  filter_upwards [H.target]
  rintro i ⟨_, _, hs⟩
  exact hs.valid_I.raw

lemma rolls [Sheet.BasinAPI] : Rolls R s.sheet s.fi c where
  target := by
    filter_upwards [H.target, H.periodic]
    rintro i ⟨_, _, hs⟩ hp
    exact ⟨_, _, hs.arena_R H.lo H.hi, hp⟩
  freeze τ := by
    obtain ⟨n, a, ha⟩ := near_seam H.seed.porch.P_pos τ
    obtain ⟨_, hU, w⟩ := H.window n
    have v := w.shift ha
    simp only [sub_add_cancel] at v
    exact ⟨_, _, ⟨⟨_, porch_shift_shell hU a, v.toWindow⟩, v.tracks⟩, _, _, H.arena.arena_shift a⟩

/-! ## Poles at all seams -/

lemma family {src sink : Hy (ℝ → V 3)}
    (hf : ∀ n : Hy ℤ, Follows src (n * s₀.P) s₀.src ∧ Follows sink (n * s₀.P) s₀.sink) :
    NSFamily s.fi s.sheet 1 src sink := by
  refine ⟨by norm_num, fun τ => ?_⟩
  obtain ⟨n, a, ha⟩ := near_seam H.seed.porch.P_pos τ
  obtain ⟨_, -, w⟩ := H.window n
  have v := w.shift ha
  have s := (hf n).1.shift ha
  have k := (hf n).2.shift ha
  simp only [sub_add_cancel] at v s k
  exact ⟨_, _, _, _, v.stepTracks, H.seed.ns_f.shift H.seed.valid_I.raw a, s, k⟩

lemma poles : ∀ n : Hy ℤ,
    Follows s.src (n * s₀.P) s₀.src ∧ Follows s.sink (n * s₀.P) s₀.sink := by
  -- Use the actual seed paths as locators.
  have hf : ∀ n : Hy ℤ,
      Follows s₀.src (n * s₀.P) s₀.src ∧ Follows s₀.sink (n * s₀.P) s₀.sink := by
    intro n
    have f {q : ℝ → V 3} (ho : s₀.sheet.Orbit s₀.fi q) (hp : Function.Periodic q s₀.P) :
        Follows q (n * s₀.P) q := by
      intro t₀ t ht
      have h : Near (𝓝 (q t₀)) (q t) :=
        (ho.cd H.seed.valid_I.raw).continuous.continuousAt.tendsto.comp ht.tendsto
      exact near_change h (Ev.of_forall fun {_} => by
        simpa only [zsmul_eq_mul] using (hp.zsmul n t).symm)
    exact ⟨f H.seed.ns_f.sourcePole.orbit H.seed.periodic_src,
      f H.seed.ns_f.sinkPole.orbit H.seed.periodic_sink⟩
  obtain ⟨src, sink, cs, ck, ns⟩ := (H.family hf).transfer
  have he : Ev (src = s.src ∧ sink = s.sink) := by
    filter_upwards [H.target, ns]
    rintro i ⟨_, _, hs⟩ hn
    exact hs.ns_f.unique hs.valid_I hs.periodic_I (by norm_num) hn
  intro n
  constructor
  · exact fun t₀ t ht => near_change (cs.follows (hf n).1 t₀ t ht)
      (he.mono fun e => congrFun e.1 _)
  · exact fun t₀ t ht => near_change (ck.follows (hf n).2 t₀ t ht)
      (he.mono fun e => congrFun e.2 _)

lemma tracks [Sheet.BasinAPI] : ITracks s c s₀ R where
  cycle := H.toICycle
  rolls := H.rolls
  wedge := H.sheet.wedge
  seam n := by
    obtain ⟨_, hU, w⟩ := H.window n
    obtain ⟨sf, kf⟩ := H.poles n
    have t := w.ordinary
    refine ⟨⟨⟨⟨_, hU, w.toWindow⟩, w.tracks⟩, _, _, H.arena⟩, t, sf, kf, ?_⟩
    intro a x hx
    exact (t.phase a (H.seed.ns_f.sourcePole.orbit.rad a)).uf_near
      (y := (x, s.src (x + n * s₀.P))) (hx.tendsto.prodMk_nhds (sf a x hx).tendsto)
  forward ht := (H.family H.poles).unlimited (by simpa only [one_mul])
  backward ht := (H.family H.poles).neg.unlimited (by
    simp only [neg_one_mul]
    exact tendsto_neg_atBot_atTop.comp ht.tendsto)

end CycleCase

public theorem makeICycleAPI [HeaderFace] [RayAPI] [Sheet.TransferAPI] [Sheet.BasinAPI] :
    ICycleAPI where
  transfer hcy hseed ht := CycleCase.tracks ⟨hcy, hseed, ht⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Cal.makeICycleAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal
