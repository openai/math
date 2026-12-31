module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.WrIn
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.CarouselAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Repeats
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board

open scoped Names

open_stabilization_methods

/-!
# Working with exterior waves and their tails

Ordinary identities:
* smoothness, echo and support of the played field;
* germ vanishing off the lanes;
* subtracting and reattaching the tail, and computing the equation
  error in aligned coordinates.

Also recording how family-level estimates persist on freezing parameters.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Exterior

open Filter Set SmoothBranching.Ultra
open scoped Topology ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open Branching.Wedge SmoothBranching.Wedge Branching.EAlg SmoothBranching.EAlg Branching.Stab.Laser.Next SmoothBranching.Stab.Laser.Next Branching.WJ SmoothBranching.WJ

variable {θ : Turf} {B : Board θ}

/-! ## Smoothness and echo -/

section
variable {l : Lilt θ} {w dw : Wave} {x : Sp} {K : ℝ} {z : ℂ}

namespace Flash

variable (h : B.Flash l w) (hx : x ∈ B.now l)
include h hx

lemma cd_angle : ContDiffAt ℝ ∞ (WJ.angle w.φ K) x :=
  contDiffAt_id.prodMk (contDiffAt_const.mul (h.φ x hx))

lemma cd_fast : ContDiffAt ℝ ∞ (w.fast K) x :=
  contDiffAt_const.smul ((h.amp x hx _).comp x (h.cd_angle hx))

lemma cd_dfast (hd : B.Flash l dw) : ContDiffAt ℝ ∞ (w.dfast dw K) x :=
  ((contDiffAt_const (c := K⁻¹)).smul ((hd.amp x hx _).comp x (h.cd_angle hx))).add <|
    (hd.φ x hx).smul
      (.comp (g := dTheta w.amp) x
        (((h.amp x hx _).fderiv_right le_rfl).clm_apply contDiffAt_const) (h.cd_angle hx))

end Flash

namespace WaveEcho

variable (h : B.WaveEcho l 1 (fun _ => w))
include h

lemma angle_add (x) (hx : x ∈ B.now l) :
    WJ.angle w.φ K (x + tx B.P 0) = WJ.angle w.φ K x + (tx B.P 0, 0) := by
  rw [WJ.angle, repeats_one_diag.mp h.φ x hx, WJ.angle, Prod.mk_add_mk, add_zero]

omit h in
lemma angle_maps : MapsTo (WJ.angle w.φ K) (B.now l) (padded (B.now l)) :=
  fun _ hx => hx

lemma echo_fast : Repeats 1 (tx B.P 0) (B.now l) (fun _ => w.fast K) :=
  (h.amp.comp angle_maps h.angle_add).const_smul _

lemma echo_dfast {d : Duo Wave} (hd : B.WaveEcho l z d) (ho : IsOpen (B.now l)) :
    Repeats z (tx B.P 0) (B.now l) (fun i => w.dfast (d i) K) := by
  refine ((hd.amp.comp angle_maps h.angle_add).const_smul _).add (hd.φ.smul_right ?_)
  intro x hx
  rw [h.angle_add x hx, dTheta,
    fderiv_periodicOn (ho.preimage continuous_fst) (repeats_one_diag.mp h.amp) _ hx]
  rfl

end WaveEcho
end

/-- Ordinary conditions on an exterior packet taken at one parameter. -/
structure Showtime (B : Board θ) (r : Parade θ) : Prop where
  scroll : B.ScrollProper r.toScroll
  gleam : B.Gleam r.l r.plus
  echo : B.PlusEcho r.l 1 (fun _ => r.plus)

structure ShowtimePair (B : Board θ) (l : Lilt θ) (z : ℂ) (d : Duo (Parade θ)) : Prop where
  scroll : B.ScrollPair l z (fun i => (d i).toScroll)
  gleam (i) : B.Gleam l (d i).plus
  echo : B.PlusEcho l z (fun i => (d i).plus)

namespace Showtime

variable {r : Parade θ} {K : ℝ} {z : ℂ} {d : Duo (Parade θ)} {x : Sp}
variable (h : B.Showtime r)
include h

lemma cd_u (hx : x ∈ B.now r.l) : ContDiffAt ℝ ∞ (r.u K) x :=
  ((h.scroll.lilt.lit.g x hx).add (h.scroll.flash.cd_fast hx)).add (h.gleam.wing x hx)

lemma echo_u : Repeats 1 (tx B.P 0) (B.now r.l) (fun _ => r.u K) :=
  (h.scroll.lilt.echo.g.add h.scroll.wave_echo.echo_fast).add h.echo.wing

lemma cd_cusp (hx : x ∈ B.now r.l) : ContDiffAt ℝ ∞ r.cusp x :=
  (h.scroll.lilt.lit.cusp x hx).add (h.gleam.cusp x hx)

lemma echo_cusp : Repeats 1 (tx B.P 0) univ (fun _ => r.cusp) :=
  h.scroll.lilt.echo.cusp.add h.echo.cusp

lemma high_cusp (x : Sp) (hx : x ∈ B.top) : r.cusp (Frame.chart r.l.frame x) = 0 := by
  rw [Parade.cusp, Pi.add_apply, h.scroll.lilt.lit.high _ hx, zero_add, h.gleam.high _ hx]

variable (g : B.ShowtimePair r.l z d)
include g

lemma cd_du (hx : x ∈ B.now r.l) (i : Bool) : ContDiffAt ℝ ∞ (r.du (d i) K) x :=
  (((g.scroll.lilt.lit i).g x hx).add
    (h.scroll.flash.cd_dfast hx (g.scroll.flash i))).add ((g.gleam i).wing x hx)

lemma echo_du (hb : B.Axle) : Repeats z (tx B.P 0) (B.now r.l) (fun i => r.du (d i) K) :=
  (g.scroll.lilt.echo.g.add (h.scroll.wave_echo.echo_dfast g.scroll.wave_echo
    (hb.isOpen_now h.scroll.lilt.fit))).add g.echo.wing

end Showtime

namespace ShowtimePair

variable {l : Lilt θ} {z : ℂ} {d : Duo (Parade θ)} {x : Sp}
variable (g : B.ShowtimePair l z d)
include g

lemma cd_cusp (hx : x ∈ B.now l) (i : Bool) : ContDiffAt ℝ ∞ (d i).cusp x :=
  ((g.scroll.lilt.lit i).cusp x hx).add ((g.gleam i).cusp x hx)

lemma echo_cusp : Repeats z (tx B.P 0) univ (fun i => (d i).cusp) :=
  g.scroll.lilt.echo.cusp.add g.echo.cusp

lemma high_cusp (x : Sp) (hx : x ∈ B.top) (i : Bool) : (d i).cusp (Frame.chart l.frame x) = 0 := by
  rw [Parade.cusp, Pi.add_apply, (g.scroll.lilt.lit i).high _ hx, zero_add, (g.gleam i).high _ hx]

end ShowtimePair

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

section
variable {φ : Scalar} {U : Set P} {r : Hy (P → Parade θ)}
  {z : Hy ℂ} {d : Hy (P → Duo (Parade θ))}

lemma Trim.showtime (h : B.Trim U r) (g : B.Roll φ U (fun p => (r p).toScroll)) :
    Ev (∀ p ∈ U, B.Showtime (r p)) := by
  filter_upwards [g.proper, h.gleam, h.echo] with _ hp hg he p hp'
  exact ⟨hp p hp', hg p hp', he p hp'⟩

lemma TrimPair.showtime (h : B.TrimPair z U r d)
    (g : B.RollPair z U (fun p => (r p).toScroll) (fun p i => (d p i).toScroll)) :
    Ev (∀ p ∈ U, B.ShowtimePair (r p).l z (d p)) := by
  filter_upwards [g.proper, h.gleam, h.echo] with _ hp hg he p hp'
  exact ⟨hp p hp', hg p hp', he p hp'⟩

end

/-! ## Vanishing off the lanes -/

namespace Axle

variable {x : Sp} {c s : ℝ}
variable (h : B.Axle)
include h

lemma off_rays (hx : x ∈ B.E) (hr : x ∉ B.rays s)
    (hs : c < s) (hc : c < 16) : ∀ᶠ y in 𝓝 x, y ∈ B.E ∧ y ∉ B.rays c := by
  have g := h.fleet_core
  apply (h.isOpen_E.eventually_mem hx).and
  by_cases hl : x ∈ B.fleet.lanes
  · have hv : c < B.fleet.size (B.fleet.label x) :=
      hs.trans_le (le_of_not_gt fun hr' => hr ⟨hx, hl, hr'⟩)
    have hw := B.fleet.cd_size.contDiffAt.comp x (g.smooth.label hl (.inl hx.1))
    exact (hw.continuousAt.eventually (le_mem_nhds hv)).mono fun _ hy hn =>
      (not_lt_of_ge hy) hn.2.2
  · have hw := g.off_ext (g.subset (subset_closure hx.1)) (g.finite hx.1) hx.2 hl hc
    exact hw.mono fun _ hy hn => (hy hn.2.1).not_ge hn.2.2.le

variable {l : Lilt θ} (hf : B.Fitted l) {w dw : Wave} (hw : B.Shine c l w)
variable (hx : x ∈ B.E) (hr : x ∉ B.rays s) (hc : c < 16) (hs : c < s)
include hf hw hx hr hc hs

lemma amp_off : ∀ᶠ y in 𝓝 (l.Y x), ∀ t, w.amp (y, t) = 0 := by
  apply (hf.Z_cd.continuous.continuousAt.eventually
    (by rw [hf.left]; exact h.off_rays hx hr hs hc)).mono
  intro y hy t
  simpa only [hf.right _] using hw _ hy.1 hy.2 t

lemma fast_off (K : ℝ) : w.fast K =ᶠ[𝓝 (l.Y x)] 0 :=
  (h.amp_off hf hw hx hr hc hs).mono fun y hy => by
    rw [Wave.fast, Pi.smul_apply, Function.comp_apply, WJ.angle, hy, smul_zero, Pi.zero_apply]

lemma dfast_off (hd : B.Shine c l dw) (K : ℝ) : w.dfast dw K =ᶠ[𝓝 (l.Y x)] 0 := by
  filter_upwards [eventually_eventually_nhds.mpr (h.amp_off hf hw hx hr hc hs),
    h.amp_off hf hd hx hr hc hs] with y hy hy'
  have hv (t : ℝ) : w.amp =ᶠ[𝓝 (y, t)] 0 :=
    (continuousAt_fst.eventually hy).mono fun _ hy => hy _
  simp [Wave.dfast, WJ.angle, hy', dTheta, (hv _).fderiv_eq]

end Axle

/-! ## Sector collars -/

namespace Axle

variable (h : B.Axle) {l : Lilt θ} {x : Sp}
include h

lemma X_sector (hx : x ∈ B.S.domain) : B.X x ∈ B.E := h.sector_sub ⟨_, hx, rfl⟩

lemma lower_flat (hx : x ∈ B.S.lower) : B.X x ∈ B.flat := by
  refine ⟨h.X_sector (h.sector_valid.lower_subset hx), ?_⟩
  rw [h.mem_band, h.unX_X]
  exact fun hn => hn.2 hx

lemma sectorAt_sub : B.sectorAt l ⊆ B.now l :=
  image_mono h.sector_sub

lemma sectorAt_eq (hf : B.Fitted l) :
    B.sectorAt l = Frame.chart l.frame '' B.S.domain := by
  rw [sectorAt, sector, ← image_comp]
  exact image_congr (fun _ => h.Y_sector hf)

lemma chart_sectorAt (hf : B.Fitted l) (hx : x ∈ B.S.domain) :
    Frame.chart l.frame x ∈ B.sectorAt l := by
  rw [← h.Y_sector hf hx]
  exact ⟨_, ⟨_, hx, rfl⟩, rfl⟩

lemma isOpen_sectorAt (hf : B.Fitted l) : IsOpen (B.sectorAt l) := by
  rw [sectorAt, show l.Y '' B.sector = l.Z ⁻¹' B.sector from Set.ext fun _ =>
    ⟨by rintro ⟨_, hx, rfl⟩; rwa [mem_preimage, hf.left], fun hx => ⟨_, hx, hf.right _⟩⟩]
  exact h.isOpen_sector.preimage hf.Z_cd.continuous

lemma eventually_at_Y_X (hf : B.Fitted l) {M : Sp → Prop}
    (hm : ∀ᶠ y in 𝓝 x, M (l.Y (B.X y))) :
    ∀ᶠ y in 𝓝 (l.Y (B.X x)), M y := by
  apply ((h.unX_cd.comp hf.Z_cd).continuous.continuousAt.eventually
    (by rw [Function.comp_apply, hf.left, h.unX_X]; exact hm)).mono
  intro y hy
  rwa [Function.comp_apply, h.X_unX, hf.right] at hy

lemma top_eventually (ht : x ∈ B.top) (hx : x ∈ B.S.domain) : ∀ᶠ y in 𝓝 x, y ∈ B.top := by
  filter_upwards [h.sector_valid.isOpen_domain.eventually_mem hx,
    (isOpen_lt ((h.sector_valid.continuous_ρ.comp continuous_sp).mul continuous_const)
      (continuous_apply 1)).eventually_mem ht.2] with _ hy ht using ⟨h.sector_box hy.2, ht⟩

/-- Regions free of oscillations. -/
def _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board.collar (B : Board θ) :=
  B.S.lower ∪ (B.top ∩ B.S.domain)

lemma collar_sub : B.collar ⊆ B.S.domain :=
  union_subset h.sector_valid.lower_subset inter_subset_right

lemma collar_open : IsOpen B.collar := by
  refine h.sector_valid.isOpen_lower.union (isOpen_iff_mem_nhds.mpr fun x hx => ?_)
  exact (h.top_eventually hx.1 hx.2).and (h.sector_valid.isOpen_domain.eventually_mem hx.2)

lemma collar_E (hx : x ∈ B.collar) : B.X x ∈ B.E := h.X_sector (h.collar_sub hx)

lemma collar_off (hx : x ∈ B.collar) (s : ℝ) : B.X x ∉ B.rays s := by
  intro hn
  rcases hx with hx|hx
  · exact h.low hx hn.2.1
  · exact h.high hx.1 hn.2.1

lemma wing_collar (hf : B.Fitted l) (hx : x ∈ B.collar)
    {c : Plus} (hc : B.Gleam l c) : c.wing =ᶠ[𝓝 (l.Y (B.X x))] 0 := by
  apply h.eventually_at_Y_X hf
  filter_upwards [h.collar_open.eventually_mem hx] with y hy
  rcases hy with hy|hy
  · exact hc.wing_flat _ (h.lower_flat hy)
  · exact hc.wing_high _ hy.1 (h.X_sector hy.2)

lemma high_germ (hf : B.Fitted l) (ht : x ∈ B.top) (hx : x ∈ B.S.domain)
    {c : TenField} (hc : ∀ y ∈ B.top, c (Frame.chart l.frame y) = 0) :
    c =ᶠ[𝓝 (l.Y (B.X x))] 0 := by
  apply h.eventually_at_Y_X hf
  filter_upwards [h.top_eventually ht hx] with y hy
  rw [h.Y_box hf hy.1]
  exact hc y hy

end Axle

namespace Showtime

variable {r : Parade θ} {z : ℂ} {d : Duo (Parade θ)} {x : Sp}
variable (h : B.Showtime r) (hb : B.Axle) (hw : B.Shine 2 r.l r.w)
include h hb

lemma cusp_top (ht : x ∈ B.top) (hx : x ∈ B.S.domain) :
    r.cusp =ᶠ[𝓝 (r.l.Y (B.X x))] r.l.cusp :=
  (hb.high_germ h.scroll.lilt.fit ht hx h.high_cusp).trans
    (hb.high_germ h.scroll.lilt.fit ht hx h.scroll.lilt.lit.high).symm

include hw

lemma u_collar (hx : x ∈ B.collar) (K : ℝ) :
    r.u K =ᶠ[𝓝 (r.l.Y (B.X x))] r.l.g := by
  have f := h.scroll.lilt.fit
  filter_upwards [hb.fast_off f hw (hb.collar_E hx) (hb.collar_off hx 3)
      (by norm_num) (by norm_num) K, hb.wing_collar f hx h.gleam] with y hy hy'
  simp [Parade.u, hy, hy']

lemma long_top (ht : x ∈ B.top) (hx : x ∈ B.S.domain) (K : ℝ) :
    B.long r K x = B.short r.l x := by
  simp [long, short, tail, (h.cusp_top hb ht hx).self_of_nhds,
    (h.u_collar hb hw (.inr ⟨ht, hx⟩) K).self_of_nhds]

variable (g : B.ShowtimePair r.l z d)
include g
variable {i : Bool} (hd : B.Shine 2 r.l (d i).w)
include hd

lemma du_collar (hx : x ∈ B.collar) (K : ℝ) :
    r.du (d i) K =ᶠ[𝓝 (r.l.Y (B.X x))] (d i).l.g := by
  have f := h.scroll.lilt.fit
  filter_upwards [hb.dfast_off f hw (hb.collar_E hx) (hb.collar_off hx 3)
      (by norm_num) (by norm_num) hd K, hb.wing_collar f hx (g.gleam i)] with y hy hy'
  simp [Parade.du, hy, hy']

lemma dlong_top (ht : x ∈ B.top) (hx : x ∈ B.S.domain) (K : ℝ) :
    B.dlong r (d i) K x = B.dshort r.l (d i).l x := by
  have hc : x ∈ B.collar := .inr ⟨ht, hx⟩
  have he : (d i).cusp (r.l.Y (B.X x)) = (d i).l.cusp (r.l.Y (B.X x)) := by
    rw [hb.Y_sector h.scroll.lilt.fit hx, g.high_cusp x ht, (g.scroll.lilt.lit i).high x ht]
  simp [dlong, dshort, dTail, Lilt.follow, along, he,
    (h.u_collar hb hw hc K).fderiv_eq, (h.cusp_top hb ht hx).fderiv_eq,
    (h.du_collar hb hw g hd hc K).self_of_nhds]

end Showtime

/-! ## Removing the tail -/

namespace Axle

variable (h : B.Axle)
include h
variable {l dl : Lilt θ} {p dp : RunList} {u c du dc : TenField}
  {x : Sp} {m dm : EnvFn}

lemma packet_sector (hf : B.Fitted l) (hx : x ∈ B.S.domain) (p : RunList) :
    l.Y (B.X x) = (B.packet l p).chart x :=
  h.Y_sector hf hx

lemma pvar_sector (hv : B.FitVar l dl) (hx : x ∈ B.S.domain) (dp : RunList) :
    dl.ξ (B.X x) = (B.pvar dl dp).move x := by
  rw [h.dξ_box hv (h.sector_box hx.2), Frame.chart, sp_tx]
  rfl

variable [Cusp.Engine]

lemma wave_tail (hf : B.Fitted l) (hc : B.capsule.cusp (B.packet l p) = c)
    (u : TenField) :
    EqOn (B.capsule.wave (B.packet l p) (B.tail l u c)) u (B.sectorAt l) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [h.packet_sector hf hx p, Capsule.wave_chart _ _ (hf.ok _), hc, B.packet_stem]
  simp only [tail, Function.comp_apply, Pi.add_apply, Pi.sub_apply, h.packet_sector hf hx p]
  abel

lemma dwave_tail (hf : B.LiltProper l) (hv : B.FitVar l dl)
    (hc : B.capsule.dcusp (B.packet l p) (B.pvar dl dp) = dc)
    (hcu : ∀ x ∈ B.now l, ContDiffAt ℝ ∞ c x)
    (hu : ∀ x ∈ B.now l, ContDiffAt ℝ ∞ u x) (du : TenField) :
    EqOn (B.capsule.dwave (B.packet l p) (B.pvar dl dp)
      (B.tail l u c) (B.dTail l dl u c du dc)) du (B.sectorAt l) := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  let g := B.packet l p
  let v := B.pvar dl dp
  have he : B.tail l u c =ᶠ[𝓝 x] (u - c - l.under) ∘ g.chart := by
    filter_upwards [h.sector_valid.isOpen_domain.eventually_mem hx] with y hy
    simp only [tail, Function.comp_apply, Pi.sub_apply, h.packet_sector hf.fit hy p]
    rfl
  have hw : g.walk v (B.tail l u c) x = g.walk v ((u - c - l.under) ∘ g.chart) x :=
    congrArg (fun L : Sp →L[ℝ] Ten ℝ => L (g.vel v x)) he.fderiv_eq
  have hy : g.chart x ∈ B.now l := h.sectorAt_sub (h.chart_sectorAt hf.fit hx)
  have hu' := (hu _ hy).differentiableAt (by simp)
  have hc' := (hcu _ hy).differentiableAt (by simp)
  have hd := hf.lit.under.differentiable (by simp) (g.chart x)
  have hj : DifferentiableAt ℝ g.i.frame (x 0) := hf.fit.frame_cd.differentiable (by simp) _
  rw [Capsule.Packet.walk_comp_chart _ hj hf.fit.ok ((hu'.sub hc').sub hd),
    fderiv_sub (hu'.sub hc') hd, fderiv_sub hu' hc'] at hw
  rw [h.packet_sector hf.fit hx p, Capsule.dwave_chart _ _ _ _ (hf.fit.ok _), hc,
    B.pvar_stem, Pi.sub_apply, hw]
  simp only [dTail, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Lilt.follow, along,
    h.packet_sector hf.fit hx p, h.pvar_sector hv hx dp, sub_apply]
  abel

variable {k dk : TenField}
variable (hf : B.Fitted l) (hm : EqOn m B.τ.tip.env (B.sectorAt l))
variable (hu : EqOn (B.capsule.wave (B.packet l p) k) u (B.sectorAt l))
include hf hm hu

lemma raw_wave :
    EqOn ((B.packet l p).raw (B.capsule.wave (B.packet l p) k)) (ress m u)
      (B.sectorAt l) := by
  intro y hy
  have hn := (h.isOpen_sectorAt hf).mem_nhds hy
  rw [Capsule.Packet.raw, ress, j2_congr (hu.eventuallyEq_of_mem hn), hm hy]
  rfl

lemma F_wave :
    EqOn (B.capsule.F (B.packet l p) k) ((ress m u ∘ l.Y) ∘ B.X) B.S.domain := by
  intro x hx
  simp only [Function.comp_apply, h.packet_sector hf hx p]
  exact h.raw_wave hf hm hu (h.chart_sectorAt hf hx)

lemma dF_wave (hv : B.FitVar l dl)
    (hdm : EqOn dm 0 (B.sectorAt l))
    (hdu : EqOn (B.capsule.dwave (B.packet l p) (B.pvar dl dp) k dk) du (B.sectorAt l))
    (q : TenField) :
    EqOn (B.capsule.dF (B.packet l p) (B.pvar dl dp) k dk - q ∘ l.Y ∘ B.X)
      (l.follow dl (ress m u) (dRess m dm u du - q) ∘ B.X) B.S.domain := by
  intro x hx
  have hy : (B.packet l p).chart x ∈ B.sectorAt l := h.chart_sectorAt hf hx
  have hn := (h.isOpen_sectorAt hf).mem_nhds hy
  simp only [Function.comp_apply, Pi.sub_apply, Capsule.dF, Capsule.Packet.dresid,
    ((h.raw_wave hf hm hu).eventuallyEq_of_mem hn).fderiv_eq, Lilt.follow, along,
    h.packet_sector hf hx p, h.pvar_sector hv hx dp, Capsule.Packet.draw, dRess,
    j2_congr (hu.eventuallyEq_of_mem hn), j2_congr (hdu.eventuallyEq_of_mem hn),
    hm hy, hdm hy]
  exact (sub_add_eq_add_sub ..).symm

end Axle

namespace Showtime

variable [Cusp.Engine]
variable {r : Parade θ} {m dm : EnvFn} {z : ℂ} {d : Duo (Parade θ)}
variable (h : B.Showtime r) (hb : B.Axle)
include h hb
variable (hc : B.capsule.cusp (B.full r) = r.cusp)
variable (hm : EqOn m B.τ.tip.env (B.sectorAt r.l))

include hc in
lemma wave_long (K : ℝ) :
    EqOn (B.capsule.wave (B.full r) (B.long r K)) (r.u K) (B.sectorAt r.l) :=
  hb.wave_tail h.scroll.lilt.fit hc _

include hc hm in
lemma F_long (K : ℝ) :
    EqOn (B.capsule.F (B.full r) (B.long r K)) (r.error K m ∘ B.X) B.S.domain :=
  hb.F_wave h.scroll.lilt.fit hm (h.wave_long hb hc K)

variable (g : B.ShowtimePair r.l z d) {i : Bool}
variable (hd : B.capsule.dcusp (B.full r) (B.fullVar (d i)) = (d i).cusp)
include g hd

lemma dwave_long (K : ℝ) :
    EqOn (B.capsule.dwave (B.full r) (B.fullVar (d i)) (B.long r K) (B.dlong r (d i) K))
      (r.du (d i) K) (B.sectorAt r.l) :=
  hb.dwave_tail h.scroll.lilt (g.scroll.lilt.fit i) hd (fun _ => h.cd_cusp) (fun _ => h.cd_u) _

include hc hm in
lemma dF_long (hdm : EqOn dm 0 (B.sectorAt r.l)) (K : ℝ) (q : TenField) :
    EqOn (B.capsule.dF (B.full r) (B.fullVar (d i)) (B.long r K) (B.dlong r (d i) K)
      - q ∘ r.l.Y ∘ B.X) (r.derror (d i) K m dm q ∘ B.X) B.S.domain :=
  hb.dF_wave h.scroll.lilt.fit hm (h.wave_long hb hc K)
    (g.scroll.lilt.fit i) hdm (h.dwave_long hb g hd K) _

end Showtime

/-! ## Smoothness and echo of aligned tails -/

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]

namespace Axle

variable (h : B.Axle)
include h
variable {l dl : Lilt θ} {d : Duo (Lilt θ)} {z : ℂ}
variable {u c du dc : TenField} {x : Sp}

lemma cd_follow (hf : B.Fitted l) (hv : B.FitVar l dl)
    {f df : Sp → R} (h₁ : ContDiffAt ℝ ∞ f (l.Y x)) (h₂ : ContDiffAt ℝ ∞ df (l.Y x)) :
    ContDiffAt ℝ ∞ (l.follow dl f df) x :=
  (h₂.comp x (h.Y_cd hf).contDiffAt).add (((h₁.fderiv_right le_rfl).comp x
    (h.Y_cd hf).contDiffAt).clm_apply (h.dξ_cd hv).contDiffAt)

lemma cd_tail (hf : B.LiltProper l)
    (hu : ContDiffAt ℝ ∞ u (l.Y (B.X x))) (hc : ContDiffAt ℝ ∞ c (l.Y (B.X x))) :
    ContDiffAt ℝ ∞ (B.tail l u c) x :=
  let hy := (h.Y_cd hf.fit).contDiffAt (x := B.X x)
  (((hu.comp _ hy).sub (hc.comp _ hy)).sub
    (hf.lit.under.contDiffAt.comp _ hy)).comp _ h.X_cd.contDiffAt

lemma cd_dTail (hf : B.LiltProper l) (hv : B.FitVar l dl) (ht : B.Lit l dl)
    (hu : ContDiffAt ℝ ∞ u (l.Y (B.X x))) (hc : ContDiffAt ℝ ∞ c (l.Y (B.X x)))
    (hdu : ContDiffAt ℝ ∞ du (l.Y (B.X x))) (hdc : ContDiffAt ℝ ∞ dc (l.Y (B.X x))) :
    ContDiffAt ℝ ∞ (B.dTail l dl u c du dc) x :=
  (((h.cd_follow hf.fit hv hu hdu).sub (h.cd_follow hf.fit hv hc hdc)).sub
    (h.cd_follow hf.fit hv hf.lit.under.contDiffAt ht.under.contDiffAt)).comp _ h.X_cd.contDiffAt

variable (hf : B.LiltProper l)
include hf
variable {f : Sp → R} {df : Duo (Sp → R)}
local notation:max "repeats" z:arg => Repeats z (tx B.P 0)

omit h in
lemma echo_pull (g : repeats z (B.now l) df) : repeats z B.E (fun i => df i ∘ l.Y) :=
  g.comp (fun _ hx => ⟨_, hx, rfl⟩) (fun y _ => hf.Y_add y)

lemma echo_follow (hv : B.LiltPair l z d)
    (h₁ : repeats 1 (B.now l) (fun _ => f)) (h₂ : repeats z (B.now l) df) :
    repeats z B.E (fun i => l.follow (d i) f (df i)) := by
  refine (echo_pull hf h₂).add ((hv.echo.ξ.mono (subset_univ _)).apply_clm ?_)
  intro y hy
  rw [hf.Y_add y]
  exact fderiv_periodicOn (h.isOpen_now hf.fit) (repeats_one_diag.mp h₁) _ ⟨_, hy, rfl⟩

omit hf in
lemma echo_X (g : repeats z B.E df) : repeats z (B.X ⁻¹' B.E) (fun i => df i ∘ B.X) :=
  g.comp (mapsTo_preimage ..) (fun y _ => h.X_add y)

lemma echo_tail (hu : repeats 1 (B.now l) (fun _ => u)) (hc : repeats 1 univ (fun _ => c)) :
    repeats 1 (B.X ⁻¹' B.E) (fun _ => B.tail l u c) :=
  h.echo_X (((echo_pull hf hu).sub (echo_pull hf (hc.mono (subset_univ _)))).sub
    (echo_pull hf (hf.echo.under.mono (subset_univ _))))

lemma echo_dTail (hv : B.LiltPair l z d) {du dc : Duo TenField}
    (hu : repeats 1 (B.now l) (fun _ => u)) (hc : repeats 1 univ (fun _ => c))
    (hdu : repeats z (B.now l) du) (hdc : repeats z univ dc) :
    repeats z (B.X ⁻¹' B.E) (fun i => B.dTail l (d i) u c (du i) (dc i)) :=
  h.echo_X (((h.echo_follow hf hv hu hdu).sub
    (h.echo_follow hf hv (hc.mono (subset_univ _)) (hdc.mono (subset_univ _)))).sub
    (h.echo_follow hf hv (hf.echo.under.mono (subset_univ _)) (hv.echo.under.mono (subset_univ _))))

lemma cd_short (hx : B.X x ∈ B.E) : ContDiffAt ℝ ∞ (B.short l) x :=
  h.cd_tail hf (hf.lit.g _ ⟨_, hx, rfl⟩) (hf.lit.cusp _ ⟨_, hx, rfl⟩)

lemma echo_short : repeats 1 (B.X ⁻¹' B.E) (fun _ => B.short l) :=
  h.echo_tail hf hf.echo.g hf.echo.cusp

lemma cd_dshort (hv : B.LiltPair l z d) (hx : B.X x ∈ B.E) (i : Bool) :
    ContDiffAt ℝ ∞ (B.dshort l (d i)) x :=
  let hy := hf.fit.Y_mem_now.mpr hx
  h.cd_dTail hf (hv.fit i) (hv.lit i) (hf.lit.g _ hy) (hf.lit.cusp _ hy)
    ((hv.lit i).g _ hy) ((hv.lit i).cusp _ hy)

lemma echo_dshort (hv : B.LiltPair l z d) : repeats z (B.X ⁻¹' B.E) (fun i => B.dshort l (d i)) :=
  h.echo_dTail hf hv hf.echo.g hf.echo.cusp hv.echo.g hv.echo.cusp

omit hf
variable {r : Parade θ} (hr : B.Showtime r) {K : ℝ}
include hr

lemma cd_long (hx : B.X x ∈ B.E) : ContDiffAt ℝ ∞ (B.long r K) x :=
  h.cd_tail hr.scroll.lilt (hr.cd_u ⟨_, hx, rfl⟩) (hr.cd_cusp ⟨_, hx, rfl⟩)

lemma echo_long : repeats 1 (B.X ⁻¹' B.E) (fun _ => B.long r K) :=
  h.echo_tail hr.scroll.lilt hr.echo_u hr.echo_cusp

variable {dr : Duo (Parade θ)} (hd : B.ShowtimePair r.l z dr)
include hd

lemma cd_dlong (hx : B.X x ∈ B.E) (i : Bool) : ContDiffAt ℝ ∞ (B.dlong r (dr i) K) x :=
  let hy := hr.scroll.lilt.fit.Y_mem_now.mpr hx
  h.cd_dTail hr.scroll.lilt (hd.scroll.lilt.fit i) (hd.scroll.lilt.lit i)
    (hr.cd_u hy) (hr.cd_cusp hy) (hr.cd_du hd hy i) (hd.cd_cusp hy i)

lemma echo_dlong : repeats z (B.X ⁻¹' B.E) (fun i => B.dlong r (dr i) K) :=
  h.echo_dTail hr.scroll.lilt hd.scroll.lilt hr.echo_u hr.echo_cusp (hr.echo_du hd h) hd.echo_cusp

end Axle

/-! ## Freezing the parameters -/

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable {U : Set P} {U' : Set Q} {p : Hy P}
variable {β : Budget} {a : Hy ℝ} {z : Hy ℂ} {c d : ℝ}

attribute [local irreducible] AllJetAt

lemma Times.freeze {f : Hy (P → ℝ → R)}
    (h : B.Times β a z U f) (hp : Ev (p ∈ U)) :
    B.Times β a z U' (fun _ => f p) :=
  fun q _ x => jet_const_family q (jet_slice (h p hp x))

lemma Notes.freeze {f : Hy (P → RunList)}
    (h : B.Notes β a z U f) (hp : Ev (p ∈ U)) :
    B.Notes β a z U' (fun _ => f p) :=
  fun q _ j x => jet_const_family q (jet_slice (h p hp j x))

variable {f g : Hy (P → Sp → R)} {L : Set Sp}

lemma All.freeze
    (h : B.All β a z U f) (hp : Ev (p ∈ U)) :
    B.All β a z U' (fun _ => f p) :=
  fun q _ x => jet_const_family q (jet_slice (h p hp x))

lemma On.freeze
    (h : B.On β a z U L f) (hp : Ev (p ∈ U)) :
    B.On β a z U' L (fun _ => f p) :=
  fun q _ x hx => jet_const_family q (jet_slice (h p hp x hx))

lemma Band.freeze
    (h : B.Band β a z U d f) (hp : Ev (p ∈ U)) :
    B.Band β a z U' d (fun _ => f p) :=
  fun q _ x hx => jet_const_family q (jet_slice (h p hp x hx))

lemma Sound.freeze
    (h : B.Sound β a z U d f) (hp : Ev (p ∈ U)) :
    B.Sound β a z U' d (fun _ => f p) :=
  ⟨h.flat.freeze hp, h.band.freeze hp⟩

lemma RaySound.freeze
    (h : B.RaySound β a z U c d f) (hp : Ev (p ∈ U)) :
    B.RaySound β a z U' c d (fun _ => f p) where
  flat := h.flat.freeze hp
  band q _ x hx hr := jet_const_family q (jet_slice (h.band p hp x hx hr))

lemma SoundA.freeze {f : Hy (P → Pad → R)}
    (h : B.SoundA β a z U d f) (hp : Ev (p ∈ U)) :
    B.SoundA β a z U' d (fun _ => f p) where
  flat q _ x hx t := jet_const_family q (jet_slice (h.flat p hp x hx t))
  band q _ x hx t := jet_const_family q (jet_slice (h.band p hp x hx t))

lemma SoftOn.freeze
    (h : B.SoftOn β a z U d f g) (hp : Ev (p ∈ U)) :
    B.SoftOn β a z U' d (fun _ => f p) (fun _ => g p) where
  flat := h.flat.freeze hp
  band := h.band.freeze hp
  lower := (h.lower.and hp).mono fun h _ _ => h.1 p h.2

lemma LiltGrade.freeze {f : Hy (P → Lilt θ)}
    (h : B.LiltGrade β a z U d f) (hp : Ev (p ∈ U)) :
    B.LiltGrade β a z U' d (fun _ => f p) where
  slots := h.slots.freeze hp
  pages := h.pages.freeze hp
  ξ := h.ξ.freeze hp
  ζ := h.ζ.freeze hp
  under := h.under.freeze hp
  g := h.g.freeze hp
  rem := h.rem.freeze hp

lemma Pale.freeze {f : Hy (P → Defect)}
    (h : B.Pale z U a f) (hp : Ev (p ∈ U)) :
    B.Pale z U' a (fun _ => f p) where
  del := h.del.freeze hp
  eik := h.eik.freeze hp
  angle := h.angle.freeze hp

variable {φ : Scalar} {m : Hy (P → EnvFn)}

lemma Roll.freeze {f : Hy (P → Scroll θ)}
    (h : B.Roll φ U f) (hp : Ev (p ∈ U)) :
    B.Roll φ U' (fun _ => f p) where
  lilt := h.lilt.freeze hp
  amp := h.amp.freeze hp
  phase := h.phase.freeze hp
  proper := (h.proper.and hp).mono fun h _ _ => h.1 p h.2
  valid := by
    obtain ⟨K, hK, hg, he⟩ := h.valid
    exact ⟨K, hK, hg, (he.and hp).mono fun h _ _ => h.1 p h.2⟩
  shine hs := ((h.shine hs).and hp).mono fun h _ _ => h.1 p h.2

lemma Press.freeze {f : Hy (P → Scroll θ)}
    (h : B.Press U f m) (hp : Ev (p ∈ U)) :
    B.Press U' (fun _ => f p) (fun _ => m p) where
  setting := h.setting.freeze hp
  pale := by
    obtain ⟨b, hb, hn, hh⟩ := h.pale
    exact ⟨b, hb, hn, hh.freeze hp⟩

lemma Trim.freeze {f : Hy (P → Parade θ)}
    (h : B.Trim U f) (hp : Ev (p ∈ U)) :
    B.Trim U' (fun _ => f p) where
  pages := h.pages.freeze hp
  gleam := (h.gleam.and hp).mono fun h _ _ => h.1 p h.2
  echo := (h.echo.and hp).mono fun h _ _ => h.1 p h.2
  wing := by
    obtain ⟨b, hb, hn, hh⟩ := h.wing
    exact ⟨b, hb, hn, hh.freeze hp⟩

lemma Accurate.freeze {f : Hy (P → Parade θ)}
    (h : B.Accurate U f m) (hp : Ev (p ∈ U)) :
    B.Accurate U' (fun _ => f p) (fun _ => m p) where
  echo := (h.echo.and hp).mono fun h _ _ => h.1 p h.2
  err := by
    obtain ⟨b, hb, hn, hh⟩ := h.err
    exact ⟨b, hb, hn, hh.freeze hp⟩

variable [Cusp.Engine]

lemma Medium.freeze {l : Hy (P → Lilt θ)}
    (h : B.Medium U l) (hp : Ev (p ∈ U)) (hu : ParamRegion .base U') :
    B.Medium U' (fun _ => l p) where
  proper := (h.proper.and hp).mono fun h _ _ => h.1 p h.2
  lilt := h.lilt.freeze hp
  valid := by
    obtain ⟨K, hK, hg, he⟩ := h.valid
    exact ⟨K, hK, hg, (he.and hp).mono fun h _ _ => h.1 p h.2⟩
  cusp := (h.cusp.and hp).mono fun h _ _ => h.1 p h.2
  ready := h.ready.freeze hp hu
  foot := (h.foot.and hp).mono fun h _ _ => h.1 p h.2

lemma Cut.freeze {r : Hy (P → Parade θ)} {e : Hy ℝ}
    (h : B.Cut U r e) (hp : Ev (p ∈ U)) (hu : ParamRegion B.ω.poly U') :
    B.Cut U' (fun _ => r p) e :=
  Capsule.Tack.freeze h hp hu

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Exterior.Board
