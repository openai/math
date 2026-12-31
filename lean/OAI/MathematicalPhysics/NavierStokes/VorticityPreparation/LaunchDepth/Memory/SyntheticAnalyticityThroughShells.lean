module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Screen
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LaunchDepth.Memory.Bounds
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Analysis.AsymptoticField.Hyperfinite.SumAnalysis
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscParam

/-!
# Synthetic analyticity through shells

Use disc tests through the integrals, sums and limit. As the formulas
use **fixed offsets**, each pixel passes even a test at the full source
analyticity radius (assuming compatible coil length). We can also test
motion in synthetic geometry along a slide, keeping the observation
fixed.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Hyperfinite
open OAI.Analysis.AsymptoticField.PlanarIsometry
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LaunchDepth

open Set Analysis.AsymptoticField
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

namespace Memory

/-- The screen with the shell scene as renderer. -/
@[expose] public def screen (M : Memory) (stride : Hyper ℕ) (base : 𝓡) : Screen :=
  ⟨M.scene stride base⟩

open scoped Asymptotic.Hyper
open Asymptotic.Wind Filter

theorem mulVec_bdisc {F : 𝓡 → AsymptoticMatrix3} {y : 𝓡 → AsymptoticVector3} {A}
    (hF : BDisc F 1) (hy : BDisc y A) :
    BDisc (fun z => F z *ᵥ y z) A :=
  (hF.disc.mulVec hy.disc).bdisc fun _ hz => (norm_mulVec_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hF.norm_le hz)).trans (hy.norm_le hz))

theorem unit_smul {x : 𝓡 → AsymptoticVector3} {a : 𝓡} {A}
    (ha : ‖a‖ ≤ 1) (hx : BDisc x A) :
    BDisc (fun z => a • x z) A :=
  (hx.const_smul a).weaken (mul_le_of_le_one_left hx.nonneg ha)

theorem grid_disc {n : Hyper ℕ} (hn : n.Poly) (ne : n.colNat ≠ 0)
    {x : 𝓡 → 𝓡 → AsymptoticVector3} {A} (hd : ∀ s, BDisc (fun z => x z s) A)
    (hx : ∀ z, ‖z‖ < 1 → NearlyInternal (x z)) :
    BDisc (fun z => Lens.grid n (x z)) A := by
  refine ((BDisc.hyperSum hn.card_range (fun _ _ => hd _)
    (fun z hz => (hx z hz).after (Lens.ni_gridNodes hn))).const_smul _).weaken ?_
  rw [Hyper.card_range, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr ne)]

/-- Line test through a synthetic family. -/
structure Line (M : Memory) (stride : Hyper ℕ) (μ : Mask)
    (v : 𝓡 → Visit) (a : Hyper ℕ) (p d : AsymptoticVector3)
    (e : EvalParams) (f : Bool → AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  good : M.Good
  steps : M.Steps stride
  fit : M.s.fits a
  slide : Visit.Slide v a M.b.width
  len : ‖d‖ ≤ ‖M.s.len a‖⁻¹
  dir : ‖d‖ ≤ e.R⁻¹
  source : Scene.Source e f A

variable {M : Memory}

namespace Line

variable {stride μ v a p d e f A} (line : M.Line stride μ v a p d e f A)
include line

theorem ready {z} (hz : ‖z‖ < 1) :
    M.Ready stride μ (v z) e f A :=
  ⟨line.good, line.steps, by rw [line.slide.depth z hz]; exact line.fit,
    line.slide.ni z hz, line.source⟩

theorem hor_bdisc :
    BDisc (fun z : 𝓡 => hor (p + z • d) - hor (p + (0 : 𝓡) • d)) 1 := by
  have h := line.len.trans (inv_le_one_of_one_le₀ (M.s.norm_len_ge line.fit))
  simp only [zero_smul, add_zero, map_add, map_smul, add_sub_cancel_left]
  exact (BDisc.id.smul (.const _)).weaken (by rw [one_mul]; exact (norm_hor_le _).trans h)

theorem slide_at :
    Visit.Slide (fun z => (v z).atZ M.s ((p + z • d) 2)) a M.b.width := by
  apply line.slide.slide_atZ line.fit
  simp only [zero_smul, add_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, add_sub_cancel_left]
  refine (BDisc.id.smul (.const _)).weaken ?_
  rw [one_mul]
  exact (norm_le_pi_norm ..).trans line.len

theorem sample_bdisc (j sub0 src s h) :
    BDisc (fun z : 𝓡 => sample j sub0 (f src) (p + z • d) s h) A := by
  have hf (q : AsymptoticVector3) : BDisc (fun z : 𝓡 => f src (p + z • d + q)) A := by
    simpa only [add_right_comm p _ q] using (line.source.band src).bdisc (p + q) line.dir
  cases sub0
  · simp only [sample, Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact hf _
  · exact ((hf _).sub ((line.source.band src).bdisc p line.dir)).weaken (max_le le_rfl le_rfl)

section
variable {j : Lens} {bro} (hj : j.Fits M.P bro a)
include hj

theorem pixel_bdisc (obs src sub0) {τ} (ht : ‖τ‖ ≤ 1) (s h) :
    BDisc (fun z => M.pixel μ (v z) bro obs src sub0 j (f src)
      (p + z • d) τ s h) A := by
  have ni : NearlyInternal (Lens.gridPhase M.s a s) :=
    Lens.ni_gridPhase (.const _) (fun _ _ => line.fit) (.const _) NearlyInternalOn.id
  have kernel := line.good.kernel_plot line.fit line.slide_at μ bro obs src hj
    (φ := fun _ => Lens.gridPhase M.s a s) (fun _ _ => ni) ?_
    line.hor_bdisc (h := fun _ => h) ?_ ((BDisc.const τ).weaken ht)
  · refine (mulVec_bdisc kernel
      (line.sample_bdisc j sub0 src (s + j.subcell M.s a τ) h)).congr ?_
    intro z hz
    rw [pixel, line.slide.depth z hz]
  · exact fun _ _ _ => (BDisc.const _).weaken (by simp)
  · exact (BDisc.const _).weaken (by simp)

theorem fits_at {z} (hz : ‖z‖ < 1) : j.Fits M.P bro (v z).depth := by
  rwa [line.slide.depth z hz]

theorem ray_bdisc (obs src sub0) {τ} (ht : ‖τ‖ ≤ 1) (s) :
    BDisc (fun z => M.ray μ (v z) bro obs src sub0 j (f src)
      (p + z • d) τ s) A := by
  exact (BDisc.spaceIntegral zero_le_one (line.pixel_bdisc hj obs src sub0 ht s)
    (fun _ hz => ((line.ready hz).test src _).ni_pixel (line.fits_at hj hz) ..)
    (fun _ _ _ h => line.good.pixel_cut h)).weaken (by rw [one_pow, one_mul])

theorem cycle_bdisc (obs src sub0) {τ} (ht : ‖τ‖ ≤ 1) :
    BDisc (fun z => M.cycle μ (v z) bro obs src sub0 j (f src)
      (p + z • d) τ) A :=
  grid_disc (hj.fit line.fit) (M.s.len_pos (hj.fit line.fit)).ne'
    (line.ray_bdisc hj obs src sub0 ht)
    (fun _ hz => ((line.ready hz).test src _).ni_ray (line.fits_at hj hz) ..)

theorem shell_bdisc (obs src sub0) :
    BDisc (fun z => M.shell μ (v z) bro obs src sub0 j (f src) (p + z • d)) A := by
  have hg := line.good.profile
  refine unit_smul (hj.norm_factor hg line.fit).le
    ((BDisc.ci (fun _ ht => line.cycle_bdisc hj obs src sub0 (hg.norm_le_of_mem_span ht))
      (fun _ hz => (((line.ready hz).test src _).ni_cycle (line.fits_at hj hz) ..).mono
        (subset_univ _))).weaken ?_)
  rw [hg.norm_diam_span, one_mul]

end

theorem broad_disc (obs) :
    Disc (fun z => M.broad μ (v z) f obs (p + z • d)) := by
  refine Disc.sum Finset.univ fun src _ =>
    (line.shell_bdisc (Lens.broad_fits _ a) obs src false).disc.congr ?_
  intro z hz
  rw [line.slide.depth z hz]

theorem nonneg : 0 ≤ A := (line.source.band false).nonneg

theorem far_disc (obs) :
    Disc (fun z => M.far μ (v z) f obs (p + z • d)) := by
  have h : BDisc (fun z => a.range.sum (M.farSeq μ (v z) obs (f obs) (p + z • d))) A := by
    refine BDisc.hyperSum_small (card_sm line.fit) line.nonneg (fun _ hk =>
      unit_smul (norm_showLevel_le ..)
        (line.shell_bdisc (Lens.far_fits _ (far_le hk)) obs obs false)) ?_
    intro z hz
    rw [← line.slide.depth z hz]
    exact ((line.ready hz).test obs _).ni_farSeq obs
  refine h.disc.congr (fun z hz => ?_)
  rw [← line.slide.depth z hz]
  rfl

theorem near_disc (obs sub0 b) {n} (hn : M.s.fits n) :
    Disc (fun z => M.near μ (v z) f obs (p + z • d) sub0 b n) :=
  (BDisc.hyperSum_small (card_sm hn) line.nonneg
    (fun _ _ => line.shell_bdisc (nearLens_fits line.good _ _) obs obs sub0)
    (fun _ hz => ((line.ready hz).test obs _).ni_nearSeq obs sub0 b)).disc

theorem part_bdisc (n obs) :
    BDisc (fun z => M.part stride μ (v z) n f obs (p + z • d)) A := by
  refine Disc.bdisc ?_ (fun _ hz => (line.ready hz).part_bound n obs _)
  have base := (line.source.band obs).line p line.dir
  have hs := line.steps.fits
  exact (((base.add (line.broad_disc obs)).add (line.far_disc obs)).add
    (line.near_disc obs false 0 hs)).add
      (line.near_disc obs true stride (hs.natMul n))

theorem project_bdisc (obs) :
    BDisc (fun z => M.project stride μ (v z) f obs (p + z • d)) A := by
  refine BDisc.of_approx ?_
  intro ε he
  obtain ⟨n, hn⟩ := ((line.steps.rate e A).eventually (gt_mem_nhds he)).exists
  exact ⟨_, line.part_bdisc n obs, fun _ hz => ((line.ready hz).approx n obs _).trans hn.le⟩

end Line

/-! ## Scene and screen laws -/

variable {stride}

namespace Ready

theorem project_band {μ v e f A} (hf : M.Ready stride μ v e f A)
    (hl : ‖M.s.len v.depth‖ ≤ e.L) (obs) :
    Band e.R⁻¹ (M.project stride μ v f obs) A where
  pos := (hf.source.band obs).pos
  periodic := hf.good.project_periodic hf.fit (fun i => (hf.source.band i).periodic) stride μ obs
  ni := hf.project_ni obs
  line p {d} hd := by
    have lr : ‖M.s.len v.depth‖ ≤ e.R := hl.trans e.L_le_R
    have lp : 0 < ‖M.s.len v.depth‖ := zero_lt_one.trans_le (M.s.norm_len_ge hf.fit)
    have test : M.Line stride μ (fun _ => v) v.depth p d e f A :=
      ⟨hf.good, hf.steps, hf.fit, Visit.slide_const hf.ni hf.good.backdrop.pos.le,
        hd.trans (inv_anti₀ lp lr), hd, hf.source⟩
    exact (test.project_bdisc obs).disc
  bound := hf.project_bound obs

end Ready

namespace Good

variable (hM : M.Good) (hs : M.Steps stride)
include hM hs

public theorem scene_plot (base μ e) {a} (fit : M.s.fits a) {v}
    (hv : Visit.Slide v a M.b.width) :
    Scene.Plot e (fun z => M.scene stride base μ (v z)) where
  A b p := (hM.axis_plot fit hv base μ b p).1
  B b p := (hM.axis_plot fit hv base μ b p).2
  hinv := by
    change Disc (fun z => (M.h base (v z).depth)⁻¹)
    exact (Disc.const (M.h base a)⁻¹).congr (fun z hz => by rw [hv.depth z hz])
  gate := by
    change Disc (fun z => showLevel μ (v z).depth)
    exact (Disc.const (showLevel μ a)).congr (fun z hz => by rw [hv.depth z hz])
  P := by
    intro f A hf obs p
    have test : M.Line stride μ v a p 0 e f A :=
      ⟨hM, hs, fit, hv, by rw [norm_zero]; exact inv_nonneg.mpr (norm_nonneg _),
        by rw [norm_zero]; exact (hf.band obs).pos.le, hf⟩
    change Disc (fun z => M.project stride μ (v z) f obs p)
    simpa only [smul_zero, add_zero] using (test.project_bdisc obs).disc

variable {base : 𝓡} (pos : 0 < base) (hb : ‖base‖ = 1)
include pos hb

theorem scene_ok (μ) {v : Visit} (hn : NearlyInternal v.angle) (fit : M.s.fits v.depth)
    {e : EvalParams} (hl : ‖M.s.len v.depth‖ ≤ e.L) :
    (M.scene stride base μ v).OK e := by
  have ax := hM.axis_ok pos hb fit hl hn μ
  have ready {f A} (hf : Scene.Source e f A) : M.Ready stride μ v e f A :=
    ⟨hM, hs, fit, hn, hf⟩
  refine ⟨ax.bA, ax.bB, ax.h_pos, ax.h_le, ax.h_inv, ax.horiz, norm_showLevel_le ..,
    ?_, ?_, ?_⟩
  · intro f A hf obs
    exact ((ready hf).project_band hl obs).weaken
      (le_mul_of_one_le_left (ready hf).nonneg e.one_lt.le)
  · intro f g A B hf hg
    have := (ready hf).project_lin (ready hg) 1 1
    simp only [one_smul] at this
    exact this
  · intro a f A hf
    have := (ready hf).project_lin (ready hf) a 0
    simp only [zero_smul, add_zero] at this
    exact this

public theorem screen_ok {e : EvalParams} {cap} (fit : M.s.fits cap)
    (hl : ‖M.s.len cap‖ ≤ e.L) : (M.screen stride base).OK e cap where
  scene μ _ hv := hM.scene_ok hs pos hb μ hv.angle (fit.mono hv.depth.le)
    ((M.s.norm_len_mono fit hv.depth.le).trans hl)
  congr hv _ eqv := hM.scene_congr eqv (fit.mono hv.depth.le) stride base
  gate _ h := showLevel_hide h
  ni hm hv valid := hM.scene_ni hs hm hv (fun i hi => fit.mono (valid i hi).depth.le) base e
  plot := by
    intro μ v hv hd ht ha
    refine hM.scene_plot hs base μ e (fit.mono (hv 0 (by simp)).depth.le)
      ⟨hd, fun z hz => (hv z hz).angle, ha, ?_⟩
    exact ((BDisc.const 0).weaken (by rw [norm_zero]; exact hM.backdrop.pos.le)).congr
      (fun z hz => by rw [ht z hz, sub_self])

end Good
end Memory
end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
