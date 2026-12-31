module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.SeamStatement
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Using
public import OAI.Analysis.AsymptoticField.Stress.Raw.Proof.Short
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.State
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Gauge
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.PotentialTheory.BiotSavart
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.BufferedCylinder.Seam

open Analysis.AsymptoticField Asymptotic.Wind Raw.Proof
open Set Metric Filter Function Matrix
open scoped Topology FastCol Matrix.Norms.Elementwise

variable [Scale] [Params]

public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.FG.unshift
    [FarApart]
    {f : Frame} {s : Straight} (h : Dynamics.FG f s) {x} (hx : x ∈ f.tube.space) :
    f.shiftX x - inj2 (f.C (f.shiftX x)) = x := by
  rw [h.C_flat (h.shift_mem hx) hx (by simp [Frame.shiftX])]
  exact add_sub_cancel_right ..

/-- Longitudinal stretch makes physical vorticity small. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Frame.Good.small_vort
    [FarApart] [PhysicalAPI]
    {f : Frame} {s : Straight} (h : f.Good s)
    (wide : ∀ x ∈ f.tube.space, dn 1e-20 ≤ f.stage.stretch (f.phase, x))
    (y) : ‖f.raw.ω y‖ ≤ dn (-4e-21) := by
  by_cases e : f.raw.ω y = 0
  · rw [e, norm_zero]
    tfast
  obtain ⟨x, hx, rfl⟩ := (bounds h).support (show f.raw y ≠ 0 from fun p => e (congrArg Prod.fst p))
  have xm := f.tube.marked_subset hx
  have w : Real.sqrt (dn 1e-20) ≤ f.width x := Real.sqrt_le_sqrt (wide _ xm)
  refine ((bounds h).norm_ω xm).trans ?_
  trop [Dynamics.levels h.state.ready xm, w]

/-- One reading of a successful cylinder trajectory. -/
public structure Take where
  T : Tube
  s : Straight
  M : Motif
  width : ℝ
  d : Dial
  X : 𝓡 → State
  δ : 𝓡
  good : M.Good T width
  ok : d.OK
  tracks : Tracks T s (M.drive d) dates X
  phase : δ ∈ phases

namespace Take

variable (p : Take)

@[expose] public section

abbrev play := p.M.play p.δ
abbrev μ := p.d.clock
def f (t : 𝓡) : Frame := ⟨p.T, (p.M.drive p.d).stage t, p.X t, p.δ⟩
def r (t : 𝓡) : Raw := (p.f t).raw

/-- Actual physical velocity. -/
def vel (t : 𝓡) := (p.r t).vel (p.play.prog t) p.μ

/-- Material velocity relative to frame. -/
def rel (t : 𝓡) (x : AsymptoticVector3) := p.μ • (p.f t).u x

end

variable {t : 𝓡} {x : AsymptoticVector3}

public theorem play_good : p.play.Good aperture scoreErr p.width warpWidth univ :=
  p.good.arena.good p.phase

public theorem geometry (t : 𝓡) (x : AsymptoticVector3) :
    PullBound (p.play.f t) x (dn 1.1) (dn 1.6) :=
  (p.good.arena.scene (mem_univ t)).pull p.phase x

theorem drive : (p.M.drive p.d).Good p.T dates :=
  p.good.good_drive p.ok dates

public theorem frame (ht : t ∈ dates) : (p.f t).Good p.s :=
  ⟨p.tracks.state ht, p.drive.good ht, p.phase⟩

public theorem region (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    dates ×ˢ p.T.space ∈ 𝓝 (t, x) :=
  (dates_open.prod p.T.isOpen_space).mem_nhds ⟨ht, hx⟩

section
variable [PhysicalAPI]

public theorem estimates (ht : t ∈ dates) : (p.f t).Bounds :=
  bounds (p.frame ht)

public theorem confined : Raw.Confined dates p.r := by
  intro t ht x hx
  obtain ⟨y, hy, rfl⟩ := (p.estimates ht).support hx
  simpa using (p.estimates ht).norm_S (Tube.marked_subset hy)

end

/-! ## Spacetime regularity -/

def field (t : 𝓡) (x : AsymptoticVector3) := p.X t (p.δ, x)

section
variable [DriveAPI] [HarmCol]

theorem reg_field : RegularOn (uncurry p.field) (dates ×ˢ p.T.space) :=
  (reg_tracks short_dates p.drive p.tracks (p.good.fluent _)).comp
    (RegularOn.id.fst.prod ((RegularOn.const p.δ).prod RegularOn.id.snd))
    (fun _ h => ⟨h.1, p.phase, h.2⟩)

theorem family : Frame.Family p.T p.f dates where
  radius _ := rfl
  good ht := ⟨_, p.frame ht⟩
  state := p.reg_field
  pos := p.play_good.regular_f.onSet

public theorem reg_label :
    RegularOn (uncurry (fun t => (p.f t).label)) (dates ×ˢ p.T.space) :=
  RegularOn.id.snd.add p.reg_field.fst.snd

public theorem reg_C : RegularOn (uncurry (fun t => (p.f t).C)) (dates ×ˢ p.T.space) :=
  p.reg_field.fst.fst

variable [PhysicalAPI]

public theorem reg_r : RegularOn (uncurry p.r) (dates ×ˢ univ) :=
  (reg_family dates_open p.family).2

public theorem reg_S : RegularOn (uncurry (fun t => (p.f t).S)) (dates ×ˢ p.T.space) :=
  (reg_family dates_open p.family).1

theorem exterior (ht : t ∈ dates) (hx : x ∉ (p.f t).S '' p.T.space) :
    ∀ᶠ z : Pair in 𝓝 (t, x), p.r z.1 z.2 = 0 := by
  obtain ⟨a, b, _, nh, h⟩ := exists_Icc_mem_subset_of_mem_nhds (dates_open.mem_nhds ht)
  let K := (fun z : Pair => (z.1, (p.f z.1).S z.2)) '' (Icc a b ×ˢ p.T.support)
  have k : KSet K := (kSet_Icc.prod p.T.kSet_support).image
    (NearlyInternalOn.id.fst.prod (p.reg_S.ni.mono (prod_mono h p.T.support_subset)))
  have n : (t, x) ∉ K := by
    rintro ⟨⟨s, y⟩, hy, eq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact hx ⟨_, p.T.support_subset hy.2, rfl⟩
  filter_upwards [continuousAt_fst.eventually (eventually_mem_set.mpr nh),
    k.isClosed.isOpen_compl.eventually_mem n] with ⟨s, y⟩ hs hy
  by_contra e
  obtain ⟨z, hz, eq⟩ := (p.estimates (h hs)).support e
  exact hy ⟨(s, z), ⟨hs, hz.1⟩, Prod.ext rfl eq⟩

variable [NearlyInternal.ColKernelTheory]

public theorem reg_vel : RegularOn (uncurry p.vel) (dates ×ˢ univ) :=
  Raw.velocity_regularOn dates_open p.reg_r p.confined
    p.play_good.regular_prog.onSet (.const _)

theorem reg_b : RegularOn (uncurry (fun t => (p.r t).b)) (dates ×ˢ univ) :=
  Raw.regularOn_b dates_open p.reg_r p.confined

end

/-! ## The rate in the frame -/

open Material

theorem proj {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (ht : t ∈ dates) (hx : x ∈ p.T.space) (L : Voxel →L[𝓡] E) :
    HasDerivAt (fun s => L (p.field s x)) (p.μ • L ((p.f t).rhs x)) t := by
  have h : HasDerivAt (fun s => p.field s x) (p.μ • (p.f t).rhs x) t :=
    (p.tracks.deriv (x := (p.δ, x)) ht ⟨p.phase, hx⟩).hasDerivAt (dates_open.mem_nhds ht)
  rw [← map_smul]
  exact L.hasFDerivAt.comp_hasDerivAt t h

def stress (t : 𝓡) := p.M.stress p.d t

theorem rel_vort (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    vort t (p.rel t) (fun s => (p.f s).w)
      (fun y => (p.μ * p.stress t) • (p.f t).force y) x := by
  unfold vort rel
  simp_rw [map_smul, LinearMap.smul_apply, mul_smul, ← smul_add]
  rw [ccurl_smul_post]
  exact dirDerivWithin_of_hasDerivAt (p.proj ht hx Voxel.vort)

section
variable [DriveAPI] [HarmCol]

/-- Material transport of labels. -/
public theorem rate_label (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    rate t (p.rel t) (fun s => (p.f s).label) x = 0 := by
  rw [rate_eq (p.reg_label.regAt (p.region ht hx)), rel, dirDerivWithin_smul_dir,
    ← eq_neg_iff_add_eq_zero, ← smul_neg]
  exact dirDerivWithin_of_hasDerivAt ((p.proj ht hx Voxel.disp).const_add x)

theorem rel_weight (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    rate t (p.rel t) (fun s => (p.f s).a) x = 0 := by
  have ha : RegularAt (uncurry (fun s => (p.f s).a)) (t, x) :=
    p.reg_field.snd.snd.snd.regAt (p.region ht hx)
  rw [rate_eq ha, rel, dirDerivWithin_smul_dir, ← eq_neg_iff_add_eq_zero, ← smul_neg]
  exact dirDerivWithin_of_hasDerivAt (p.proj ht hx Voxel.weight)

variable [PhysicalAPI]

theorem rel_moves (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    moves t (p.rel t) (fun s => (p.f s).m) x := by
  have d : dirDerivWithin univ 1 (fun s => (p.f s).m x) t =
      p.μ • ccurl univ (fun y => (p.f t).u y ⨯₃ (p.f t).m y) x :=
    dirDerivWithin_of_hasDerivAt (p.proj ht hx Voxel.tangent)
  have hm : RegularAt (uncurry (fun s => (p.f s).m)) (t, x) :=
    p.reg_field.snd.snd.fst.regAt (p.region ht hx)
  have hu := (p.estimates ht).reg_u.regAt (p.T.isOpen_space.mem_nhds hx)
  have div := Dynamics.FG.m_div (p.frame ht) hx
  unfold moves rel
  rw [rate_eq hm, d, curl_cross hu (slice hm), (p.estimates ht).div_u hx, div,
    dirDerivWithin_smul_post, dirDerivWithin_smul_dir]
  simp [smul_sub]

/-! ## Through the chart -/

variable [FarApart]

/-- Along the horizontal-layer correction, follow control exactly. -/
theorem moving (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    rate t (fun _ => -(p.μ • inj2 ((p.f t).drift x))) (fun s => (p.f s).S) x =
    p.play.prog t ((p.f t).S x) := by
  let y := (p.f t).shiftX x
  have hy : y ∈ p.T.space := (p.estimates ht).bij_shiftX.mapsTo hx
  let q (s : 𝓡) := y - inj2 ((p.f s).C x)
  have eq : q t = x := add_sub_cancel_right ..
  have hd : HasDerivAt q (-(p.μ • inj2 ((p.f t).drift x))) t :=
    (p.proj ht hx (inj2.comp Voxel.shift)).const_sub y
  have hm : q t ∈ p.T.space := by rwa [eq]
  have h := hasDerivWithinAt_univ.mp
    ((p.reg_S.regAt (p.region ht hm)).onPath hd.hasDerivWithinAt)
  rw [eq] at h
  apply h.unique
  refine ((p.play_good.atAll t).ode
    ((Tube.norm_le_one hy).trans p.play_good.workspace)).congr_of_eventuallyEq ?_
  filter_upwards [dates_open.eventually_mem ht] with s hs
  apply congrArg (p.play.f s)
  obtain ⟨z, hz, e⟩ := (p.estimates hs).bij_shiftX.surjOn hy
  have fg : Dynamics.FG (p.f s) p.s := p.frame hs
  have a : q s = z := by
    unfold q
    rw [← fg.C_flat hy hx (by simp [y, Frame.shiftX]), ← e, fg.unshift hz]
  exact a.symm ▸ e

/-- Frame kinematics. -/
public theorem rate_S (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    rate t (p.rel t) (fun s => (p.f s).S) x = p.vel t ((p.f t).S x) := by
  have h := p.moving ht hx
  rw [rate_eq (p.reg_S.regAt (p.region ht hx))] at h ⊢
  have j : dirDerivWithin univ ((p.f t).U x) (p.f t).S x = (p.r t).b ((p.f t).S x) := by
    have hu : IsUnit ((p.f t).J x).det := by rw [(p.estimates ht).det hx]; exact isUnit_one
    rw [← jacobianWithin_mulVec, ← Frame.J, Frame.U, mulVec_inv _ hu]
    rfl
  rw [rel, Frame.u, smul_sub, sub_eq_neg_add,
    dirDerivWithin_add_dir, ← add_assoc, h, dirDerivWithin_smul_dir, j]
  rfl

variable [NearlyInternal.ColKernelTheory]

theorem change (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    Change t (p.rel t) (p.vel t) (fun s => (p.f s).S) x where
  base := (RegularAt.const _).smul ((p.estimates ht).reg_u.regAt (p.T.isOpen_space.mem_nhds hx))
  space := (p.reg_vel.holdLeft ht).atPoint
  chart := p.reg_S.regAt (p.region ht hx)
  drives := (p.T.isOpen_space.eventually_mem hx).mono fun _ hy => p.rate_S ht hy

/-- Laws in physical coordinates, inside the moving cylinder. -/
theorem chart_law (ht : t ∈ dates) (hx : x ∈ p.T.space) :
    Raw.Local (p.play.prog t) p.μ (p.stress t) t p.r ((p.f t).S x) := by
  have b := p.estimates ht
  refine Raw.Local.push (P := fun s => (p.f s).S)
    (p.change ht hx) b.window (spot p.reg_r dates_open ht _)
    ((b.det hx).trans_ne one_ne_zero)
    (p.rel_vort ht hx) (p.rel_moves ht hx) (p.rel_weight ht hx)
    (p.reg_field.snd.snd.fst.regAt (p.region ht hx)) ?_ ?_
  · refine eventually_of_mem (p.region ht hx) fun ⟨s, y⟩ h => ?_
    have bs := p.estimates h.1
    simp only [r, Raw.a, Raw.W, Raw.ω, bs.raw_S h.2, Frame.payload]
    rw [← Frame.J, mulVec_mulVec, adjugate_mul, bs.det h.2, one_smul, one_mulVec]
    exact ⟨rfl, rfl, trivial⟩
  · refine (p.T.isOpen_space.eventually_mem hx).mono fun y hy => ?_
    rw [b.force_eq hy, mulVec_smul]
    rfl

theorem shader (t : 𝓡) (ht : t ∈ dates) : Raw.Shader (p.play.prog t) p.μ (p.stress t) t p.r := by
  refine Raw.shader_of_local (spot p.reg_r dates_open ht) fun x => ?_
  by_cases hx : x ∈ (p.f t).S '' p.T.space
  · obtain ⟨y, hy, rfl⟩ := hx
    exact p.chart_law ht hy
  · exact .off (p.exterior ht hx)

/-- Physical solution. -/
public theorem picture :
    Raw.Picture dates p.play.prog (fun _ => p.μ) (p.M.stress p.d) (dn 500) p.r :=
  ⟨p.reg_r, fun _ ht => (p.estimates ht).window, p.shader⟩

end

/-! ## Plots and jet windows -/

variable {z d : 𝓡}

variable [HarmCol]

theorem date (ht : t ∈ dates) (hd : ‖d‖ ≤ p.width) (hz : ‖z‖ < 1) :
    t + z * d ∈ dates :=
  (p.good.fluent p.d).mem ht (by trop [hd, hz, p.good.width_pos])

variable [DriveAPI]

theorem plot (ht : t ∈ dates) (hd : ‖d‖ ≤ p.width) :
    Frame.Plot p.T (fun z => p.f (t + z * d)) where
  radius _ := rfl
  good hz := ⟨_, p.frame (p.date ht hd hz)⟩
  state {x} hx := by
    change Disc (fun z => p.X (t + z * d) (p.δ, x))
    exact plot_time short_dates p.drive p.tracks (p.good.fluent p.d) ht hd (p.δ, x) ⟨p.phase, hx⟩
  pos {x} hx := ((p.good.fluent p.d).stage ht hd).pos (x := (p.δ, x)) ⟨p.phase, hx⟩

variable [PhysicalAPI]

/-- Far-field temporal jet with no loss of radius. -/
public theorem far_jet [NearlyInternal.ColKernelTheory] (ht : t ∈ dates) (hx : 1 < ‖x‖) :
    JetBound (closedBall 0 p.width) (fun s => (p.r s).b x) t (dn (-1.73)) := by
  refine DiscMap.cjet ?_ ⟨closedBall_mem_nhds _ p.good.width_pos,
    fun _ _ hs hd _ hz => p.date hs (by simpa using hd) hz⟩
    (p.reg_b.holdRight (mem_univ x)).ni ht
  intro s hs d hd
  have h : ‖d‖ ≤ p.width := by simpa using hd
  refine (plot_far (p.plot hs h) hx).bdisc (fun z hz => ?_)
  have b := p.estimates (p.date hs h hz)
  refine (le_max_left ..).trans (b.exterior ?_)
  rintro ⟨y, hy, rfl⟩
  exact hx.not_ge (b.norm_S hy)

/-- For an interior read at fixed physical point, narrow the time disc
(as required for analytic inversion). Combine with spatial jets. -/
public theorem jet [FarApart] (ht : t ∈ dates) (x) :
    JetBound (closedBall 0 (p.width * dn (-600))) (uncurry p.r) (t, x) (dn 500) := by
  obtain ⟨a, ha⟩ := exists_norm_col_eq p.good.width_pos
  let b := dscale (-600)
  have hb : ‖b‖ = dn (-600) := by tfast
  have small : dn (-600) ≤ 1 := by tfast
  have fit z (hz : ‖z‖ < 1) : t + z * (b * a) ∈ dates :=
    p.date ht (by trop [hb, ha, small]) hz
  have d y : Disc (fun z => p.r (t + z * (b * a)) y) := by
    simpa only [r, mul_assoc] using plot_raw_small (p.plot ht ha.le) (d := b) (by tfast) y
  refine (Disc.joint_jetNorm dates_open isOpen_univ p.reg_r fit (fun y _ => d y) (mem_univ x)
    (fun z hz => (p.estimates (fit z hz)).window.jetNorm x)).mono_set ?_
  have fee : dn (-600) ≤ (dn 500)⁻¹ := by tfast
  intro v hv
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hv
  exact ⟨show ‖v.1‖ ≤ _ from by trop [hv.1, hb, ha],
    mem_closedBall_zero_iff.mpr (by trop [hv.2, p.good.width_le, fee])⟩

end Take

/-! ## API -/

variable {T : Tube} {w : ℝ} {s : Straight} {M : Motif} {d : Dial}

variable [DynamicAPI] [DriveAPI]

@[expose] public def canon (h : M.Good T w) (hd : d.OK) (hs : s.Good T)
    {δ} (hδ : δ ∈ phases) : Take :=
  ⟨T, s, M, w, d, M.run d T s, δ, h, hd, h.tracks hd hs, hδ⟩

/-- Take of the canonical physical output (`Motif.raw`) at zero phase.
Use `Take.picture`, `Take.jet`, etc. -/
@[expose] public def _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Motif.Good.output
    (h : M.Good T w) (hd : d.OK) (hs : s.Good T) : Take :=
  canon h hd hs zero_phase

/-- For Disc dependence, use with `plot_far`, `plot_raw_small`. -/
public theorem _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.plot_frame
    {d : 𝓡 → Dial} {T : 𝓡 → Tube} {s : 𝓡 → Straight}
    (e : ∀ z, ‖z‖ < 1 → (T z).R = (T 0).R)
    (g : ∀ z, ‖z‖ < 1 → M.Good (T z) w)
    (hd : ∀ z, ‖z‖ < 1 → (d z).OK)
    (hs : ∀ z, ‖z‖ < 1 → (s z).Good (T z))
    (dp : Dial.Plot d) (sp : Straight.Plot s)
    {t} (ht : t ∈ dates) :
    Frame.Plot (T 0) (fun z => M.frame (d z) (T z) (s z) t) where
  radius hz := e _ hz
  good hz := ⟨_, ((g _ hz).output (hd _ hz) (hs _ hz)).frame ht⟩
  state {x} hx := plot_run e g hd hs dp sp t ht (0, x) ⟨zero_phase, hx⟩
  pos {x} _ := Disc.const ((M.play 0).f t x)

end HarmonicTransfer.BufferedCylinder.Seam

end

end OAI.MathematicalPhysics.NavierStokes
