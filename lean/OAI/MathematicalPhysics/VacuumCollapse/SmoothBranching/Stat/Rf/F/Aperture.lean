module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Halo
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial

/-!
# Choosing a working aperture in the lower arguments

For an admissible canvas, all macroscopic quantities in this compiler
with their derivatives cost only the sharp budget. We set up uniform
charts making that automatic, simultaneously for the backdrop and
the frequency-dependent pixel. On the unit frequency sphere and
without lower arguments the parameters lie in compact sets at sharp
level. Open the charts uniformly at that level and cut off the lower
argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix PolyFamily

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD

open Filter Ultra CEFE.Wave

/-! ## Macroscopic preparation -/

section
variable {X : Type} [NormedAddCommGroup X]

lemma room (S : Set (X × Low)) {K : Hy (Set X)} (hk : Std 2 K)
    (ck : Ev (IsCompact K)) (hs : Ev (∀ x ∈ K, ∀ᶠ z in 𝓝 (x,0), z ∈ S)) :
    ∃ d : Hy ℝ, Std 2 d ∧ Ev (0 < d) ∧
      ∀ (x : Hy X), Ev (x ∈ K) → ∀ (l : Hy Low), Ev (‖l‖ ≤ d) →
        Halo 2 S (x,l) ∧ Ev ((x,l) ∈ S) := by
  obtain ⟨d,hd,h⟩ := (hk.map (fun k r => 0 < r ∧
    k ×ˢ Metric.closedBall 0 r ⊆ S)).ev_exists.mp (by
      filter_upwards [ck,hs] with _ ck hs
      have e : ∀ᶠ l in 𝓝 0, ∀ x ∈ K, (x,l) ∈ S :=
        ck.eventually_forall_of_forall_eventually fun x hx =>
          (continuousAt_snd.prodMk_nhds continuousAt_fst).eventually (hs x hx)
      obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp e
      exact ⟨r,hr,fun _ hz => h hz.2 _ hz.1⟩)
  refine ⟨d,hd,h.mono (fun a => a.1),fun x hx l hl => ?_⟩
  have mem : Ev ((x,l) ∈ K ×ˢ Metric.closedBall 0 d) :=
    hx.and (by simpa only [Metric.mem_closedBall,dist_zero_right] using hl)
  exact ⟨Halo.of_compact_subset (by ustd [hk,hd])
    (ck.mono fun c => c.prod (isCompact_closedBall ..)) (h.mono fun a => a.2) mem,
    (h.and mem).mono fun a => a.1.2 a.2⟩

end

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {x : Hy X}

lemma shift_cl (L : X →L[ℝ] Y) : ShiftJet sharp L x := by
  unfold ShiftJet
  simp only [← map_sub]
  exact AllJetAt.map _ ShiftJet.id

lemma shift_lin [FiniteDimensional ℝ X] {f : X → Y} (hf : Lin f) : ShiftJet sharp f x :=
  shift_cl hf.cl

lemma lin_tx : Lin (fun p : ℝ × V 3 => tx p.1 p.2) := by
  constructor <;> intros <;> funext i <;> cases i using Fin.cases <;> rfl

lemma plug {f : Hy (X → Y)} (hf : AllJetAt sharp 1 f x) {S : Set Y}
    (hy : Halo 2 S (f x))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (g : Y → Z)
    (dg : ∀ y ∈ S, ContDiffAt ℝ ∞ g y) :
    AllJetAt sharp 1 (fun u => g (f u)) x :=
  (ShiftJet.of_jet hf).post (hy.allJetAt dg)
end

lemma unit_ne {ξ : V 3} (h : eucl ξ = 1) : ξ ≠ 0 :=
  fun e => by simp [e,eucl] at h

lemma sphere_compact : IsCompact {ξ : V 3 | eucl ξ = 1} := by
  have hc : Continuous (eucl (n := 3)) :=
    (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).sqrt
  apply (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_eq hc continuous_const)
  exact fun ξ h => mem_closedBall_zero_iff.mpr ((norm_le_eucl ξ).trans_eq h)

namespace Canvas.Valid
variable {r : Response} {c : Hy Canvas} (h : Canvas.Valid r c)
include h

lemma base_regular : Ev (∀ z, (c.base z).Regular) := by
  obtain ⟨_,_,hk⟩ := h.regular
  exact hk.mono fun hk z => hk.2.1 _ (hk.2.2 z)

lemma base_macro : Macro c.slice :=
  ⟨h.per,fun _ => (shift_lin lin_tx).post (h.jet _)⟩

lemma base_halo (z : Hy (V 4)) : Halo 2 {b : Backdrop | b.Regular} (c.base z) := by
  obtain ⟨_,hk,hk'⟩ := h.regular
  exact Halo.of_compact_subset hk (hk'.mono fun a => a.1)
    (hk'.mono fun a _ hb => a.2.1 _ hb) (hk'.mono fun a => a.2.2 z)

lemma macro_of_base {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : Backdrop → X) (dg : ∀ b : Backdrop, b.Regular → ContDiffAt ℝ ∞ g b) :
    Macro (fun t x => g (c.slice t x)) :=
  ⟨h.per.mono (fun hp t x k => congrArg g (hp t x k)),
    fun z => plug (h.base_macro.jet z) (h.base_halo _) g dg⟩

lemma pixel_per : Ev (∀ t ξ, ξ ≠ 0 → TPer (fun x => c.pixel t (x,ξ))) := by
  filter_upwards [h.per,h.long.per] with _ hp hl t ξ hξ x k
  simp only [pixel,hp t x k]
  congr 2
  funext σ
  simp only [signedLong,hl ξ hξ x k,hl _ (neg_ne_zero.mpr hξ) x k]

lemma pixel_scale :
    Ev (∀ t x ξ, ξ ≠ 0 → ∀ s : ℝ, 0 < s →
      c.pixel t (x,s • ξ) = (c.pixel t (x,ξ)).scale s) := by
  filter_upwards [h.long.hom] with _ hl t x ξ hξ s hs
  simp only [pixel,Pixel.scale,Pixel.b,Pixel.ξ,Pixel.long]
  congr 2
  funext σ
  simp only [Pi.smul_apply,signedLong,← smul_neg,hl x ξ hξ s hs,
    hl x _ (neg_ne_zero.mpr hξ) s hs]
  split
  · rfl
  · rw [smul_neg]

lemma signed_jet (z : Hy (PS 3)) (hz : Ev (eucl z.2 = 1)) :
    AllJetAt sharp 1 (fun z σ => signedLong c.long σ z.1 z.2) z := by
  apply AllJetAt.pi
  rintro (_|_)
  · have hl : Lin (fun z : PS 3 => (z.1,-z.2)) := lin_fst.pair lin_snd.neg
    exact ((shift_lin hl).post (h.long.jet _ (by simpa only [eucl_neg] using hz))).neg
  · exact h.long.jet _ hz

lemma pixel_jet (z : Hy (ℝ × PS 3)) (hz : Ev (eucl z.2.2 = 1)) :
    AllJetAt sharp 1 (fun y => c.pixel y.1 y.2) z := by
  have hx : Halo 2 {ξ : V 3 | eucl ξ = 1} z.2.2 := .of_isCompact sphere_compact hz
  exact ((ShiftJet.id.fst.prodMk ShiftJet.id.snd.fst).post (h.base_macro.jet _)).prodMk
    ((ShiftJet.id.snd.snd.post (.id hx.bound)).prodMk (ShiftJet.id.snd.post (h.signed_jet _ hz)))

lemma pixel_compact :
    ∃ K : Hy (Set Pixel), Std 2 K ∧
      Ev (IsCompact K ∧ (∀ p ∈ K, p.Valid) ∧
        (∀ t z, eucl z.2 = 1 → c.pixel t z ∈ K)) := by
  obtain ⟨D,hD,_,hbound⟩ := sharp.uniform (fun z : PS 3 => eucl z.2 = 1)
    (fun z => ‖fun σ => signedLong c.long σ z.1 z.2‖) (fun _ => 1)
    fun z hz => (h.signed_jet z hz).val
  obtain ⟨E,hE,he⟩ := Budget.ok_level_iff.mp hD
  obtain ⟨K,hK,hk⟩ := h.regular
  refine ⟨fun p => p.b ∈ K ∧ eucl p.ξ = 1 ∧ p.long ∈ Metric.closedBall 0 E,
    by ustd [hK,hE], ?_⟩
  filter_upwards [hbound,he,hk] with _ hbound he hk
  refine ⟨hk.1.prod (sphere_compact.prod (isCompact_closedBall ..)),?_,?_⟩
  · rintro p ⟨hp,hξ,_⟩
    exact ⟨hk.2.1 _ hp,unit_ne hξ⟩
  · intro t z hz
    have := hbound z hz
    simp only [abs_one,mul_one,abs_of_nonneg (norm_nonneg _)] at this
    exact ⟨hk.2.2 _,hz,mem_closedBall_zero_iff.mpr (this.trans ((le_abs_self _).trans he))⟩

lemma hom_of_pixel {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℝ) (g : Pixel → X) (dg : ∀ p : Pixel, p.Valid → ContDiffAt ℝ ∞ g p)
    (hs : ∀ p : Pixel, ∀ a : ℝ, 0 < a → g (p.scale a) = a ^ m • g p) :
    HomGood m (fun t z => g (c.pixel t z)) where
  per := h.pixel_per.mono fun e t ξ hn x k => congrArg g (e t ξ hn x k)
  hom := h.pixel_scale.mono fun e t x ξ hn s hp => (congrArg g (e t x ξ hn s hp)).trans (hs _ s hp)
  jet z hz := by
    obtain ⟨K,hK,hk⟩ := h.pixel_compact
    exact plug (h.pixel_jet z hz)
      (Halo.of_compact_subset (s := {p : Pixel | p.Valid}) hK (hk.mono fun c => c.1)
        (hk.mono fun c _ hx => c.2.1 _ hx)
        ((hk.and hz).mono fun a => a.1.2.2 _ _ a.2)) g dg

lemma cd_pixel (k : ℕ) :
    Ev (∀ z : ℝ × PS 3, z.2.2 ≠ 0 → ContDiffAt ℝ k (fun w => c.pixel w.1 w.2) z) := by
  have dl : Lin Pixel.long := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have g := h.hom_of_pixel (-1) Pixel.long (fun _ _ => dl.cd contDiffAt_id)
    (fun p a ha => by rw [Real.rpow_neg_one]; rfl)
  filter_upwards [g.smooth k,h.base_macro.smooth k] with _ hl hb z hz
  exact (hb.contDiffAt.comp z (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk
    (contDiffAt_snd.snd.prodMk (hl z hz))

end Canvas.Valid

lemma Backdrop.Regular.room [MaxwellAPI] {b : Backdrop} (hb : b.Regular) :
    ∀ᶠ z : Backdrop × Low in 𝓝 (b,0), z.1.Safe z.2 := by
  have hh : ∀ᶠ z : Backdrop × Low in 𝓝 (b,0), ∀ t ∈ Set.Icc (0:ℝ) 1,
      TimeFrame (z.1.leanBy (t • z.2)).cof := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hd : ContDiffAt ℝ ∞ (fun z => (z.1.1.leanBy (z.2 • z.1.2)).cof)
        ((b,(0:Low)),t) :=
      lin_cof.cd (cd_leanBy contDiffAt_fst.fst (contDiffAt_snd.smul contDiffAt_fst.snd))
    exact hd.continuousAt.eventually (MaxwellAPI.open_timeFrame.mem_nhds (show
      TimeFrame (b.leanBy (t • 0)).cof by rw [smul_zero,leanBy_zero]; exact hb.frame))
  have hd : ContDiffAt ℝ ∞ (fun z => z.1.threshold) (b,(0:Low)) :=
    lin_threshold.cd contDiffAt_fst
  exact (hh.and (hd.continuousAt.eventually_const_lt hb.threshold)).mono fun _ e => ⟨e.1,e.2⟩

namespace Pixel
variable (p : Pixel) (r : Reply) (l : Low)

def fence := p.config r (p.b.leanBy l)

def frequency (σ : Bool) := (p.change (p.b.leanBy l)).φ σ

/-- Open working conditions for the spectral perturbation. -/
structure Safe : Prop where
  ok : p.Ok
  frame : TimeFrame (p.b.leanBy l).cof
  clear : (p.fence r l).Clear

lemma fence_zero : p.fence r 0 = p.config r p.b := by
  rw [fence,Backdrop.leanBy_zero]

lemma scale_frequency (σ) {s : ℝ} (hs : 0 < s) :
    (p.scale s).frequency l σ = s * p.frequency l σ :=
  (p.change (p.b.leanBy l)).scale_φ σ hs

variable {p r l}

lemma Safe.change (h : p.Safe r l) :
    (p.change (p.b.leanBy l)).Ok := ⟨h.frame,h.ok.ne⟩

lemma cd_lean :
    ContDiffAt ℝ ∞ (fun z => z.1.b.leanBy z.2) (p,l) :=
  Backdrop.cd_leanBy (lin_b.cd contDiffAt_fst) contDiffAt_snd

lemma Safe.cd_frequency (h : p.Safe r l) (σ) :
    ContDiffAt ℝ ∞ (fun z => z.1.frequency z.2 σ) (p,l) :=
  cd_φ (cd_change contDiffAt_fst cd_lean) h.change σ

variable [FeedbackAPI] [LiftAPI]

lemma scale_fence (hr : r.Law) (p : Pixel) {s : ℝ} (hs : 0 < s) (l) :
    (p.scale s).fence r l = p.fence r l :=
  p.scale_config hs hr _

lemma Safe.scale (h : p.Safe r l) (hr : r.Law) {s : ℝ} (hs : 0 < s) :
    (p.scale s).Safe r l :=
  ⟨h.ok.scale hs,h.frame,by rw [scale_fence hr p hs]; exact h.clear⟩

variable [MaxwellAPI]

lemma Valid.safe_zero (h : p.Valid) (hr : r.Law) : p.Safe r 0 :=
  ⟨h.ok,h.regular.safe.frame,by rw [fence_zero]; exact (h.base hr).clear⟩

lemma Safe.smooth (h : p.Safe r l) (hr : r.Law) :
    Fence.Config.Smooth (fun z => z.1.fence r z.2) (p,l) :=
  smooth_config contDiffAt_fst h.ok hr cd_lean h.frame

lemma Safe.room (h : p.Safe r l) (hr : r.Law) :
    ∀ᶠ z in 𝓝 (p,l), z.1.Safe r z.2 := by
  have c : ContDiffAt ℝ ∞ (fun z => z.1.m) (p,l) := lin_m.cd contDiffAt_fst
  have x : ContDiffAt ℝ ∞ (fun z => z.1.ξ) (p,l) := lin_ξ.cd contDiffAt_fst
  have b := Backdrop.lin_cof.cd (cd_lean (p := p) (l := l))
  filter_upwards [c.continuousAt.eventually (MaxwellAPI.open_timeFrame.mem_nhds h.ok.frame),
    x.continuousAt.eventually_ne h.ok.ne,
    b.continuousAt.eventually (MaxwellAPI.open_timeFrame.mem_nhds h.frame),
    (h.smooth hr).clear h.clear] with z hz hx hb hc
  exact ⟨⟨hz,hx⟩,hb,hc⟩

end Pixel

/-! ## Cutting off -/

def lowBump : ContDiffBump (0 : Low) := ⟨1/2,1,by norm_num,by norm_num⟩

def lowClamp (l : Low) := lowBump l • l

def tilt (d : ℝ) (a : layout.Low) :=
  d • lowClamp (d⁻¹ • coords.symm a)

lemma lowClamp_zero {l : Low} (hl : 1 ≤ ‖l‖) : lowClamp l = 0 := by
  rw [lowClamp,lowBump.zero_of_le_dist (by rw [dist_zero_right]; exact hl), zero_smul]

lemma lowClamp_bound (l : Low) : ‖lowClamp l‖ ≤ 1 := by
  rcases le_total 1 ‖l‖ with hl|hl
  · rw [lowClamp_zero hl,norm_zero]; exact zero_le_one
  rw [lowClamp,norm_smul,Real.norm_of_nonneg lowBump.nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) lowBump.le_one).trans hl

lemma tilt_bound {d} (hd : 0 < d) (a) : ‖tilt d a‖ ≤ d := by
  rw [tilt,norm_smul,Real.norm_of_nonneg hd.le]
  exact mul_le_of_le_one_right hd.le (lowClamp_bound _)

lemma tilt_coords {d} (hd : 0 < d) {l : Low} (hl : ‖l‖ ≤ d/2) :
    tilt d (coords l) = l := by
  have hb : lowBump (d⁻¹ • l) = 1 := by
    apply lowBump.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le)]
    exact (inv_mul_le_iff₀ hd).mpr (by change ‖l‖ ≤ d * (1/2); rw [← mul_div_assoc,mul_one]; exact hl)
  rw [tilt,coords.symm_apply_apply,lowClamp,hb,one_smul,smul_inv_smul₀ hd.ne']

lemma tilt_zero {d} (hd : 0 < d) : tilt d 0 = 0 := by
  simpa only [map_zero] using tilt_coords hd (l := 0) (by rw [norm_zero]; positivity)

lemma tilt_near {d} (hd : 0 < d) :
    ∀ᶠ l in 𝓝 (0 : Low), tilt d (coords l) = l :=
  mem_of_superset (Metric.closedBall_mem_nhds _ (half_pos hd)) fun _ hl =>
    tilt_coords hd (mem_closedBall_zero_iff.mp hl)

lemma lowClamp_jet (l : Hy Low) : AllJetAt sharp 1 lowClamp l := by
  by_cases h : Ev (‖l‖ ≤ 1)
  · exact .of_compact (isCompact_closedBall 0 1)
      (fun _ _ => lowBump.contDiffAt.smul contDiffAt_id)
      (h.mono fun hl => mem_closedBall_zero_iff.mpr hl)
  refine AllJetAt.zero.congr ?_
  filter_upwards [ev_not.mpr h] with _ hl
  exact (continuous_norm.continuousAt.eventually_const_lt (lt_of_not_ge hl)).mono
    fun _ hw => lowClamp_zero hw.le

lemma tilt_jet {d : Hy ℝ} (hd : Std 2 d) (a : Hy layout.Low) :
    AllJetAt sharp 1 (tilt d) a := by
  have hf : ShiftJet sharp (fun b : layout.Low => d⁻¹ • (coords.symm b : Low)) a :=
    (shift_cl coords.symm.toContinuousLinearMap).csmul (hd.map Inv.inv).level_bound
  unfold tilt
  simpa only [one_mul] using (hf.post (lowClamp_jet _)).const_smul hd.level_bound

/-! ## Uniform aperture -/

structure Aperture (r : Reply) (c : Hy Canvas) (d : Hy ℝ) : Prop where
  std : Std 2 d
  pos : Ev (0 < d)
  base (z : Hy (V 4)) (a : Hy layout.Low) :
    Halo 2 {u : Backdrop × Low | u.1.Safe u.2} (c.base z,tilt d a) ∧
      Ev ((c.base z).Safe (tilt d a))
  pixel (t : Hy ℝ) (z : Hy (PS 3)) (hz : Ev (eucl z.2 = 1)) (a : Hy layout.Low) :
    Halo 2 {u : Pixel × Low | u.1.Safe r u.2} (c.pixel t z,tilt d a) ∧
      Ev ((c.pixel t z).Safe r (tilt d a))

namespace Canvas.Valid
variable [FeedbackAPI] [LiftAPI] [MaxwellAPI] {r : Reply} {c : Hy Canvas}
  (h : Canvas.Valid r.resp c)
include h

lemma aperture (hr : r.Law) : ∃ d : Hy ℝ, Aperture r c d := by
  obtain ⟨_,hk,hk'⟩ := h.regular
  obtain ⟨_,hm,hm'⟩ := h.pixel_compact
  obtain ⟨d,sd,pd,bd⟩ := room {u : Backdrop × Low | u.1.Safe u.2} hk
    (hk'.mono fun a => a.1) (hk'.mono fun a x hx => (a.2.1 x hx).room)
  obtain ⟨e,se,pe,be⟩ := room {u : Pixel × Low | u.1.Safe r u.2} hm
    (hm'.mono fun a => a.1)
    (hm'.mono fun a x hx => ((a.2.1 x hx).safe_zero hr).room hr)
  have hp : Ev (0 < min d e) := (pd.and pe).mono fun a => lt_min a.1 a.2
  exact ⟨min d e, by ustd [sd,se], hp,
    fun z a => bd _ (hk'.mono fun b => b.2.2 z) _
      (hp.mono fun p => (tilt_bound p a).trans (min_le_left ..)),
    fun t z hz a => be _ ((hm'.and hz).mono fun b => b.1.2.2 t z b.2) _
      (hp.mono fun p => (tilt_bound p a).trans (min_le_right ..))⟩

end Canvas.Valid

namespace Aperture
variable {r : Reply} {c : Hy Canvas} {d : Hy ℝ} (ap : Aperture r c d)
include ap

lemma base_safe : Ev (∀ z a, (c.base z).Safe (tilt d a)) :=
  ev_forall.mpr fun z => ev_forall.mpr fun a => (ap.base z a).2

variable (h : Canvas.Valid r.resp c)
include h

lemma hom {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (m : ℝ) (g : Pixel → Low → X)
    (dg : ∀ p l, Pixel.Safe p r l → ContDiffAt ℝ ∞ (fun y => g y.1 y.2) (p,l))
    (hs : ∀ p : Pixel, ∀ l, ∀ a : ℝ, 0 < a → g (p.scale a) l = a ^ m • g p l) :
    HomGood₂ m (fun t a z => g (c.pixel t z) (tilt d a)) where
  per := h.pixel_per.mono fun e _ ξ hn x k => congrArg (g · _) (e _ ξ hn x k)
  hom := h.pixel_scale.mono fun e _ x ξ hn s hp =>
    (congrArg (g · _) (e _ x ξ hn s hp)).trans (hs _ _ s hp)
  jet _ hz := plug
    (((ShiftJet.id.fst.fst.prodMk ShiftJet.id.snd).post (h.pixel_jet _ hz)).prodMk
      (ShiftJet.id.fst.snd.post (tilt_jet ap.std _)))
    (ap.pixel _ _ hz _).1 (fun y => g y.1 y.2) (fun _ h => dg _ _ h)

lemma pixel_safe [FeedbackAPI] [LiftAPI] (hr : r.Law) :
    Ev (∀ t z, z.2 ≠ 0 → ∀ a, (c.pixel t z).Safe r (tilt d a)) := by
  have s : Ev (∀ t z, eucl z.2 = 1 → ∀ a, (c.pixel t z).Safe r (tilt d a)) := by
    simp only [ev_forall,ev_imp]
    exact fun t z hz a => (ap.pixel _ _ hz a).2
  filter_upwards [s,h.pixel_scale] with _ b p t
  rintro ⟨x,ξ⟩ hn a
  change ξ ≠ 0 at hn
  have hp := (norm_pos_iff.mpr hn).trans_le (norm_le_eucl ξ)
  have eu : eucl ((eucl ξ)⁻¹ • ξ) = 1 := by
    rw [eucl_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have h' := (b t (x,_) eu a).scale hr hp
  rwa [← p _ _ _ (unit_ne eu) _ hp, smul_inv_smul₀ hp.ne'] at h'

end Aperture

/-! ## Derivative of the backdrop -/

section
variable {X : Type} {f : V 4 → X}

lemma tx_pt (z : V 4) : tx (z 0) (tail z) = z := by
  funext i; cases i using Fin.cases <;> rfl

lemma tx_translate (t : ℝ) (x y : V 3) :
    tx t (x+y) = tx t x + tx 0 y := by
  funext i
  cases i using Fin.cases
  · exact (add_zero _).symm
  · rfl

lemma parts_per [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hp : ∀ t, TPer (fun x => f (tx t x))) (t) :
    TPer (fun x => parts f (tx t x)) := by
  intro x k
  have e : (fun z => f (z + tx 0 (grid k))) = f := by
    funext z
    rw [← tx_pt z,← tx_translate]
    exact hp _ _ k
  dsimp only
  rw [tx_translate]
  funext i
  rw [parts,pd,← fderiv_comp_add_right,e,parts,pd]

end

lemma lin_ofPartials : Lin ofPartials := (plin% ofPartials)

lemma lin_baseSplit : Lin (fun b : Backdrop => b.bg.toSplit) :=
  Lin.comp (plin% Raw.toSplit) Backdrop.lin_bg

def Canvas.dataD (c : Canvas) (t : ℝ) (x : V 3) := c.bgD (tx t x)

lemma Canvas.Valid.dataD {r : Response} {c : Hy Canvas} (h : Canvas.Valid r c) :
    Macro c.dataD where
  per := by
    filter_upwards [h.per] with _ hp t x k
    have hs : ∀ t, TPer (fun x => (c.bg (tx t x)).toSplit) :=
      fun t x k => congrArg (fun b => b.bg.toSplit) (hp t x k)
    exact congrArg ofPartials (parts_per (f := fun z => (c.bg z).toSplit) hs t x k)
  jet z := by
    have hh : AllJetAt sharp 1 (fun y => (c.bg y).toSplit) (tx z.1 z.2) :=
      (h.jet _).map lin_baseSplit.cl
    have hp : AllJetAt sharp 1 (parts (fun y => (c.bg y).toSplit)) (tx z.1 z.2) :=
      AllJetAt.pi fun _ => hh.pd _
    exact ((shift_lin lin_tx).post hp).map lin_ofPartials.cl

lemma Aperture.rows {r : Reply} {c : Hy Canvas} {d : Hy ℝ}
    (ap : Aperture r c d) (h : Canvas.Valid r.resp c)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Backdrop → SplitD → Low → Matrix κ ι ℂ)
    (dg : ∀ b D l, Backdrop.Safe b l → ContDiffAt ℝ ∞
      (fun y => g y.1.1 y.1.2 y.2) ((b,D),l))
    (rg : ∀ b D l, RealMatrix (g b D l)) :
    CoeffGood (X := layout) (fun t x a => g (c.slice t x) (c.dataD t x) (tilt d a)) where
  real := .of_forall fun _ _ _ => rg _ _ _
  per := by
    filter_upwards [h.per,h.dataD.per] with _ hp hd t x k
    dsimp only
    rw [hp t x k,hd t x k]
  jet z := by
    have j := h.dataD.jet z.1
    have ha := (ap.base (tx z.1.1 z.1.2) z.2).1.prod (Halo.univ_of_norm j.val)
    exact plug ((ShiftJet.id.fst.post ((h.base_macro.jet _).prodMk j)).prodMk
      (ShiftJet.id.snd.post (tilt_jet ap.std z.2)))
      (ha.map (f := fun p : (Backdrop × Low) × SplitD => ((p.1.1,p.2),p.1.2))
        (t := {p : (Backdrop × SplitD) × Low | Backdrop.Safe p.1.1 p.2})
        (fun _ _ => (continuousAt_fst.fst.prodMk_nhds continuousAt_snd).prodMk_nhds
          continuousAt_fst.snd)
        (fun _ h => h.1))
      (fun y => g y.1.1 y.1.2 y.2) (fun _ h => dg _ _ _ h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F
