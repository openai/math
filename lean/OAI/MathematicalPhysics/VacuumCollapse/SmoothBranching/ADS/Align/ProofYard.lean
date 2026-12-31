module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.ProofLimit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Ray.Display
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Bridge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyTransit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sky.Lab
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.PastLaunchAlignProofChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPolarMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphereCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PufferOK
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchAlignProofGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetPair
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Relating the yard to the launch backgrounds

We work in polar (Cartesian exponential) coordinates. First we
obtain results comparing the yard here to the laboratory. Next,
we combine this with the gauge from the fill of the arena to the
portrait, and the bridge from the portrait to the laboratory.
We check the marks, gauge scale, parity and difference estimate.
Finally we apply the offset-ray comparison.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false
noncomputable section
open SmoothBranching.Extensions
open scoped RealArith

section
namespace Unfold

open Ultra _root_.Filter Canvas Launch WGeo Wave
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Launch.Price

local notation "P" => polarToDisk

public lemma tube_source {L : ℝ} {p : V 4} (hp : p ∈ Canvas.tube L) : p ∈ (P).source :=
  mem_polarToDisk.mpr (hp.1.trans_lt (half_lt_self Real.pi_pos))

public lemma disk_bound {L : ℝ} {p : Hy (V 4)} (hp : Ev (p ∈ Canvas.tube L)) :
    AllJetAt .base 1 P p :=
  .of_compact (Gauge.Transport.tube_compact _) (fun _ hx =>
    contDiffAt_polarToDisk (tube_source hx)) hp

public lemma polar_jet [Gauge.API] {L : ℝ} {p : Hy (V 4)}
    (hp : Ev (p ∈ Canvas.tube L)) {g : Hy Rep} {A : Hy ℝ}
    (hg : AllJetAt .base A g (P p)) : AllJetAt .base A (Yard.polar g) p := by
  have hi : AllJetAt .base 1 (fun p => P p - p) p :=
    .of_compact (Gauge.Transport.tube_compact _)
      (fun _ hx => (contDiffAt_polarToDisk (tube_source hx)).sub contDiffAt_id) hp
  have hj := Gauge.API.jet_act (f := ⟨P, fun _ => 1⟩) hi (.const (by price [])) hg
  refine hj.congr (.of_forall (.of_forall fun _ => ?_))
  change _ = (1:ℝ) ^ 2 • _
  rw [one_pow, one_smul]; rfl

section

variable [Request] [Design] [Scene]

lemma yard_small [Sparse] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (V 4 → E)} {T : Hy ℝ} (h : Yard.Small f T) (p : Hy (V 4))
    (hd : Ev (ContDiffAt ℝ ∞ f p)) :
    AllJetAt .base (M ^ (0.45 : ℝ)) f p := by
  intro k
  refine ⟨hd.mono (fun h => h.of_le (WithTop.coe_le_coe.mpr le_top)), ?_⟩
  obtain ⟨s, hs⟩ := h.bound k
  have hb : Ev (0 ≤ jnorm k f p ∧ jnorm k f p ≤ √M * d ^ (-s)) := by
    filter_upwards [hs] with _ hs using ⟨jnorm_nonneg .., hs p⟩
  price [hb]

public lemma offset_tiny [Sparse] : m * Years.N ≺ m ^ (0.95 : ℝ) := by
  unfold Years.N Years.alpha
  price []

variable [Yard]

lemma psi_small [Sparse] [YardOK] (p : Hy (V 4)) :
    AllJetAt .base (M ^ (0.45 : ℝ)) (Yard.psi - id) p :=
  yard_small YardOK.small p
    (YardOK.gauge.mono fun h => h.smooth.contDiffAt.sub contDiffAt_id)

public lemma labLaunchAPI [Sparse] [YardOK] : LabLaunchAPI where
  small := by
    have hb : ‖Yard.psi offset - offset‖ ≲[Budget.base] M ^ (0.45 : ℝ) := (psi_small offset).val
    have he : Ev (|labLaunch - m * Years.N| ≤ ‖Yard.psi offset - offset‖) :=
      .of_forall (norm_le_pi_norm (Yard.psi offset - offset) 0)
    price [hb, he, offset_tiny]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Unfold.labLaunchAPI

@[expose] public def yardGauge [UIdx] : Gauge where
  map := (P).symm ∘ Yard.psi ∘ P
  scale := Yard.scale ∘ P

public lemma on_disk [UIdx] (p : V 4) :
    P (yardGauge.map p) = Yard.psi (P p) :=
  (P).right_inv (mem_polarToDisk_target _)

lemma source [UIdx] (p : V 4) :
    yardGauge.map p ∈ (P).source :=
  (P).map_target (mem_polarToDisk_target _)

variable {p : Hy (V 4)}

public lemma yardGauge_small [Sparse] [YardOK] [Gauge.API] (L : ℝ) :
    Gauge.Small .base (M ^ (0.45 : ℝ)) yardGauge (Canvas.tube L) := by
  refine Gauge.API.small_intro (by price []) ?_ (fun p hp => ?_) (fun p hp => ?_)
  · filter_upwards [YardOK.gauge] with _ h p hp
    have hx := tube_source hp
    refine ⟨hp.1, ?_, ?_⟩
    · filter_upwards [(P).open_source.mem_nhds hx] with q hq
      have hc := contDiffAt_polarToDisk (k := ∞) hq
      exact ⟨contDiff_polarToDisk_symm.contDiffAt.comp q (h.smooth.contDiffAt.comp q hc),
        h.smooth_scale.contDiffAt.comp q hc⟩
    rw [factor, factor, one_mul, one_mul, ← defZ_polarToDisk hx,
      ← defZ_polarToDisk (source p), on_disk]
    exact h.ratio _

  · have hd := disk_bound hp
    have herr := hd.comp_left (psi_small (P p))
    have hb : AllJetAt .base 1 (Yard.psi ∘ P) p :=
      (((herr.mono (by price [])).add hd)).congr
        (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
    intro k
    have hc := (PairAt.mk_same (hb k) (hd k) (herr k)).map_smooth
      contDiff_polarToDisk_symm
    refine hc.sub_jet.congr ?_
    filter_upwards [hp] with _ hp
    filter_upwards [(P).open_source.mem_nhds (tube_source hp)] with q hq
    rw [(P).left_inv hq]
    rfl
  · exact (disk_bound hp).comp_left (yard_small YardOK.small_scale _
      (YardOK.gauge.mono fun h => h.smooth_scale.contDiffAt.sub contDiffAt_const))

lemma compose [UIdx] (h : Yard.Gauge) {p : V 4} (hp : p ∈ (P).source) (g : Rep) :
    yardGauge.act (Yard.polar g) p = Yard.polar (Yard.act g) p := by
  have he : P ∘ yardGauge.map = Yard.psi ∘ P := funext on_disk
  have hc (p : V 4) (hp : p ∈ (P).source) :=
    (contDiffAt_polarToDisk (k := 1) hp).differentiableAt (by decide)
  have hy := h.smooth.differentiable (by decide) (P p)
  have hd : DifferentiableAt ℝ yardGauge.map p :=
    (contDiff_polarToDisk_symm (k := 1)).contDiffAt.differentiableAt (by decide)
      |>.comp p (hy.comp p (hc p hp))

  change Yard.scale (P p) ^ 2 • pull
    (pull (g (P (yardGauge.map p))) (jacmat P (yardGauge.map p))) (jacmat yardGauge.map p) =
    pull (Yard.scale (P p) ^ 2 • pull (g (Yard.psi (P p))) (jacmat Yard.psi (P p))) (jacmat P p)
  rw [smul_pull, ← pull_mul, ← pull_mul, ← jacmat_comp (hc _ (source p)) hd,
    he, jacmat_comp hy (hc p hp), on_disk]

omit [Yard] in
public lemma reach [Sparse] (L : ℝ) : Ev (L ≤ Yard.reach) := by
  unfold Yard.reach
  price []

lemma smooth_act [Puffer] [PufferOK] [YardOK] [Canvas.API] :
    Ev (ContDiff ℝ ∞ (Yard.act Yard.past)) := by
  filter_upwards [YardOK.gauge, PufferOK.gloss] with _ h hg
  have hc : ContDiff ℝ ∞ Yard.past :=
    (hg.smooth.comp Canvas.API.smooth_timeFlip).pull contDiff_const
  exact (h.smooth_scale.pow 2).smul ((hc.comp h.smooth).pull
    (contDiff_iff_contDiffAt.mpr fun _ => h.smooth.contDiffAt.jacmat (by decide)))

public lemma lab_diff [Sparse] [Puffer] [PufferOK] [YardOK] [YardGate] [Canvas.API] [Gauge.API]
    {L : ℝ} (hp : Ev (p ∈ Canvas.tube L)) :
    AllJetAt .base m (yardGauge.act (Yard.polar Yard.past) - Yard.polar Yard.g) p := by
  have hb : Ev (|(P p) 0| ≤ Yard.reach ∧ 0 ≤ defZ (P p)) := by
    filter_upwards [hp, reach L] with _ hp hr
    rw [polarToDisk_time, defZ_polarToDisk (tube_source hp)]
    refine ⟨hp.2.trans hr, Real.cos_nonneg_of_mem_Icc ⟨?_, hp.1⟩⟩
    rarith [rad_nonneg (sp p), Real.pi_pos]
  have hj : AllJetAt .base m (Yard.g - Yard.act Yard.past) (P p) := by
    intro k
    constructor
    · filter_upwards [YardOK.setup, smooth_act] with _ h hc
      exact (h.long.smooth.sub hc).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
    · refine .of_le (.of_forall (jnorm_nonneg ..)) ?_
      filter_upwards [hb, YardGate.tracks.negligible k 1] with _ hb hn
      simpa only [pow_one] using hn _ hb.1 hb.2
  refine (polar_jet hp hj).neg.congr ?_
  filter_upwards [hp, YardOK.gauge] with _ hp h
  filter_upwards [(P).open_source.mem_nhds (tube_source hp)] with q hq
  rw [Pi.sub_apply, compose h hq, Yard.polar, Yard.polar, Yard.polar, Pi.sub_apply, sub_pull,
    neg_sub]

end

/-! ## Wall marks and induced metrics -/

def project (q : V 4) : cyl := (q 0, sph.toSph (sp q))

lemma cd_project {q : V 4} (hq : rad (sp q) = π / 2) :
    CdAt (flat 4) cyl 1 project q := by
  have ht : CdAt (flat 4) line 1 (fun q => q 0) q :=
    (cdAt_iff_contDiffAt (flat 4) line).mpr (contDiff_apply ℝ ℝ 0).contDiffAt
  have hx : CdAt (flat 4) (flat 3) 1 sp q :=
    cdAt_flat_iff.mpr contDiff_sp.contDiffAt
  have hn := sph.cdAt_toSph (k := 1) (v := sp q)
    (rad_pos_iff.mp (hq.symm ▸ Real.pi_div_two_pos))
  have hs := hn.comp (M := flat 4) (N := flat 3) (f := sp) q hx
  exact ht.prodMk hs

lemma edge_project {q : V 4} (hq : rad (sp q) = π / 2) :
    edge 1 (project q) = q := by
  change tx (q 0 / 1) ((π / 2 / 1) • sph.incl (sph.toSph (sp q))) = _
  rw [sph.incl_toSph (v := sp q) (rad_pos_iff.mp (hq.symm ▸ Real.pi_div_two_pos)),
    div_one, div_one, ← hq, rad_smul_dir, tx_sp]

lemma along_wall {p : V 4} (hp : rad (sp p) = π / 2)
    {f : V 4 → V 4} {l : V 4 → cyl} {u : cyl → V 4}
    (hf : ContDiffAt ℝ 1 f p) (hl : CdAt (flat 4) cyl 1 l p)
    (hu : CdAt cyl (flat 4) 1 u (l p))
    (he : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → f q = u (l q))
    (g : Rep) {v w : V 4} (hv : sp p ⬝ᵥ sp v = 0) (hw : sp p ⬝ᵥ sp w = 0) :
    bil (Coord.pullback f g p) v w =
      bil (cyl.pullback (flat 4) u g (l p))
        (jac (flat 4) cyl l p *ᵥ v) (jac (flat 4) cyl l p *ᵥ w) := by
  have hh := cdAt_flat_iff.mp (hu.comp p hl)
  have hj (v : V 4) (hv : sp p ⬝ᵥ sp v = 0) := Chart.tangent_agree (a := 1) one_pos
    (by rwa [one_mul]) hf hh (by simpa only [one_mul, Function.comp_apply]) hv
  rw [Coord.pullback, Mfd.pullback, bil_pull, bil_pull, he.self_of_nhds hp,
    hj _ hv, hj _ hw, jacmat_eq_jac, jac_comp _ hu hl, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

section

variable [Request] [Design] [Scene] [Puffer] [Yard] [UIdx]

public lemma induces [Canvas.API] (hlab : Sky.Lab) {p : V 4} (hp : rad (sp p) = π / 2)
    (ht : |p 0| ≤ Yard.reach) {f : Gauge}
    (hf : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → f.Good q ∧
      mark 1 (f.map q) = Yard.mark (P q))
    (hs : f.scale p = Yard.scale (P p)) (g : Rep)
    (hn : Normalized g (f.map p))
    (v w : V 4) (hv : sp p ⬝ᵥ sp v = 0) (hw : sp p ⬝ᵥ sp w = 0) :
    bil (f.act g p) v w = bil (Yard.polar Yard.g p) v w := by
  let l := project ∘ f.map
  have hfp := (hf.self_of_nhds hp).1
  have hx := hfp.wall_iff.mp hp
  have hd := hfp.cd_map.of_le (by decide : (1:ℕ∞ω) ≤ ∞)
  have hl : CdAt (flat 4) cyl 1 l p := (cd_project hx).comp p (cdAt_flat_iff.mpr hd)
  have e₁ : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → f.map q = edge 1 (l q) :=
    hf.mono fun _ h hq => (edge_project ((h hq).1.wall_iff.mp hq)).symm
  have hsrc {q : V 4} (hq : rad (sp q) = π / 2) : q ∈ (P).source :=
    mem_polarToDisk.mpr (hq.trans_lt (half_lt_self Real.pi_pos))
  have e₂ : ∀ᶠ q in 𝓝 p, rad (sp q) = π / 2 → P q = Sky.unwind (l q) := by
    filter_upwards [hf, e₁] with q h he hq
    rw [← Canvas.API.mark_edge (a := 1) one_pos (l q), ← he hq, (h hq).2, hlab.left]
    rw [defZ_polarToDisk (hsrc hq), hq, Real.cos_pi_div_two]
  have hem := (Canvas.API.edge_metric one_pos g (l p) 1).mp
    (by rw [← e₁.self_of_nhds hp]; exact hn hx)
  have hc := (hlab.cd (l p)).of_le (by decide : (1:ℕ∞ω) ≤ ∞)
  have hum := hlab.metric _ (l p) (.of_forall fun y => ⟨hlab.face y, hlab.right y⟩) hc
    (by rwa [← e₂.self_of_nhds hp, polarToDisk_time])
  change _ = bil (Coord.pullback P Yard.g p) v w
  rw [Gauge.act, smul_bil, along_wall hp hd hl (Chart.edge_cd _ _) e₁ g hv hw,
    along_wall hp (contDiffAt_polarToDisk (hsrc hp)) hl hc e₂ Yard.g hv hw,
    hem, hum, ← e₂.self_of_nhds hp, smul_bil, smul_bil, hs, one_pow, div_one, one_mul]

end

/-! ## Equivariance under spatial inversion -/

lemma disk_flip (p : V 4) : P (Yard.flip p) = Yard.flip (P p) := by
  unfold Yard.flip
  rw [polarToDisk_formula, sp_tx, rad_neg, tx_zero, smul_neg, polarToDisk_formula, tx_zero, sp_tx]

public lemma flip_tube {p : V 4} {L : ℝ} (hp : p ∈ Canvas.tube L) :
    Yard.flip p ∈ Canvas.tube L :=
  ⟨by simpa only [Yard.flip, sp_tx, rad_neg] using hp.1, hp.2⟩

lemma flip_matrix (p : V 4) : Yard.flip p = -eta 4 *ᵥ p := by
  rw [Matrix.neg_mulVec]
  change tx _ _ = -timeFlip p
  rw [← tx_sp (timeFlip p), sp_timeFlip, timeFlip_coord, ← tx_neg, neg_neg]

lemma flip_deriv (p : V 4) :
    HasFDerivAt Yard.flip (matCL 4 4 (-eta 4)) p := by
  rw [funext flip_matrix]
  exact (matCL 4 4 (-eta 4)).hasFDerivAt

lemma flip_jac (p : V 4) : jacmat Yard.flip p = -eta 4 := by
  refine Matrix.ext_of_mulVec_single fun _ => ?_
  rw [jacmat_mulVec, (flip_deriv _).fderiv]
  rfl

lemma flip_inv (p : V 4) :
    (P).symm (Yard.flip p) = Yard.flip ((P).symm p) := by
  have hp := mem_polarToDisk_target p
  have hx : Yard.flip ((P).symm p) ∈ (P).source := by
    rw [mem_polarToDisk, Yard.flip, sp_tx, rad_neg]
    exact mem_polarToDisk.mp ((P).map_target hp)
  exact (P).injOn ((P).map_target (mem_polarToDisk_target _)) hx
    (by rw [(P).right_inv (mem_polarToDisk_target _), disk_flip, (P).right_inv hp])

@[expose] public def FlipAt (f : Gauge) (p : V 4) : Prop :=
  f.map (Yard.flip p) = Yard.flip (f.map p) ∧ f.scale (Yard.flip p) = f.scale p

lemma flip_square {L : ℝ} (hL : 0 < L) {f : Gauge}
    (hf : ∀ p ∈ Canvas.tube L, f.Good p)
    (he : ∀ p ∈ Canvas.tube L, FlipAt f p)
    {p : V 4} (hp : p ∈ Canvas.tube L) :
    jacmat f.map (Yard.flip p) * (-eta 4) = -eta 4 * jacmat f.map p := by
  have hd := fun p hp => (hf p hp).cd_map.differentiableAt (by decide)
  have hφ := fun p => (flip_deriv p).differentiableAt
  have hl := (hd _ (flip_tube hp)).comp p (hφ p)
  have hr := (hφ _).comp p (hd p hp)
  have hu := uniqueDiffOn_convex (Gauge.Transport.tube_convex L)
    ⟨0, Gauge.Transport.tube_interior (by simpa using Real.pi_div_two_pos) (by simpa)⟩
  have hj := hu.eq hp hl.hasFDerivAt.hasFDerivWithinAt
    (hr.hasFDerivAt.hasFDerivWithinAt.congr (fun _ hx => (he _ hx).1) (he p hp).1)
  have hm : jacmat (f.map ∘ Yard.flip) p = jacmat (Yard.flip ∘ f.map) p :=
    Matrix.ext_of_mulVec_single fun _ => by rw [jacmat_mulVec, jacmat_mulVec, hj]
  rwa [jacmat_comp (hd _ (flip_tube hp)) (hφ p), jacmat_comp (hφ _) (hd p hp),
    flip_jac, flip_jac] at hm

public lemma flip_pull {L : ℝ} (hL : 0 < L) {f : Gauge}
    (hf : ∀ p ∈ Canvas.tube L, f.Good p)
    (he : ∀ p ∈ Canvas.tube L, FlipAt f p)
    {p : V 4} (hp : p ∈ Canvas.tube L)
    {g : Rep} (hg : pull (g (Yard.flip (f.map p))) (-eta 4) = g (f.map p)) :
    pull (f.act g (Yard.flip p)) (-eta 4) = f.act g p := by
  rw [Gauge.act, Gauge.act, (he p hp).2, smul_pull, Coord.pullback, Coord.pullback,
    ← pull_mul, flip_square hL hf he hp, pull_mul, (he p hp).1, hg]

section

variable [Request] [Design] [Scene] [Yard] [UIdx]

public lemma flip_yard (h : Yard.Gauge) (p : V 4) : FlipAt yardGauge p := by
  constructor
  · change (P).symm (Yard.psi (P (Yard.flip p))) = _
    rw [disk_flip, h.flips, flip_inv]
    rfl
  · change Yard.scale (P (Yard.flip p)) = _
    rw [disk_flip, h.scale_flip]
    rfl

public lemma yard_event (h : Yard.Gauge) :
    yardGauge.map offset = tx labLaunch 0 := by
  have hx : sp offset = 0 := sp_tx ..
  have hf : Yard.flip offset = offset := by rw [Yard.flip, hx, neg_zero, ← hx, tx_sp]
  have he := (flip_yard h offset).1
  rw [hf] at he
  have hn := congrArg sp he.symm
  rw [Yard.flip, sp_tx, neg_eq_self] at hn
  have ht : yardGauge.map offset 0 = labLaunch := by
    rw [← polarToDisk_time (yardGauge.map offset), on_disk, polarToDisk_center hx]
    rfl
  rw [← ht, ← hn, tx_sp]

end
end Unfold
end

/-! ## The change of gauge from yard to arena

`j` goes from arena to portrait fill. The bridge `b` goes on to lab.
Invert that composite on a tube. Our desired gauge `f` sends the
yard to lab and then through this inverse.

For comparison of fill metrics, write `K f` for the map to the portrait
(via `j`). Followed by the bridge, this agrees with the yard-to-lab map
as germs. Thus the two estimates with respect to lab can be directly
compared via `K f`. Also it is `K f` which has the flip equivariance. -/

section
namespace Transfer

open Ultra _root_.Set _root_.Filter Canvas Launch WGeo Wave Unfold
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Launch.Price

local notation "U" => Canvas.tube (1/20)
local notation "D" => Canvas.tube (1/10)
local notation "R" => Canvas.tube 0.2
local notation "S" => Canvas.tube 0.4

lemma wider {L K : ℝ} (h : L ≤ K) : Canvas.tube L ⊆ Canvas.tube K :=
  fun _ hp => ⟨hp.1, hp.2.trans h⟩

lemma subset : D ⊆ R := wider (by norm_num)

lemma agree_comp {f i j : Gauge} {p : V 4} (hf : ContinuousAt f.map p)
    (h : i.Agree j (f.map p)) : (i.comp f).Agree (j.comp f) p :=
  ⟨h.1.comp_tendsto hf, (.refl .. : f.scale =ᶠ[_] _).mul (h.2.comp_tendsto hf)⟩

lemma act_sub (i : Gauge) (g k : Rep) :
    i.act (g - k) = i.act g - i.act k := by
  funext p
  simp only [Gauge.act, Pi.sub_apply, Coord.pullback, pull, sub_mul, mul_sub, smul_sub]

lemma act_congr {i : Gauge} {p : V 4} (hi : i.Good p)
    {g k : Rep} (he : g =ᶠ[𝓝 (i.map p)] k) : i.act g =ᶠ[𝓝 p] i.act k := by
  filter_upwards [hi.cd_map.continuousAt.eventually he] with q he
  rw [Gauge.act, Gauge.act, Coord.pullback, Coord.pullback, he]

attribute [local instance] Setting.make

variable [Request] [Design] [Scene]

local notation "Light" => Gauge.Small Budget.base (M ^ (0.4 : ℝ))

lemma widen [Sparse] {A : Hy ℝ} {i : Hy Gauge} {T : Hy (Set (V 4))}
    (hi : Gauge.Small .base A i T) (h : A ≲[Budget.base] M ^ (0.4 : ℝ)) :
    Light i T where
  tiny := by price []
  good := hi.good
  map hp := (hi.map hp).mono h
  scale hp := (hi.scale hp).mono h

variable [Portraits]

def j [UIdx] : Gauge := Native.gauge.comp (Map.N Native.model)

section

variable [PortraitAPI] [Native.API] [Map.TransformAPI]

lemma j_zero : Ev (j.map 0 = 0) := by
  filter_upwards [Setting.result.N_zero, Native.API.core] with _ hn hu
  rw [j, Gauge.comp_map, Function.comp_apply, hn, (hu _ (by simp)).1.eq_of_nhds]
  rfl

lemma j_wall :
    Ev (∀ p ∈ D, rad (sp p) = π / 2 →
      j.scale p = 1 ∧ Portraits.twist.map (j.map p) = p) := by
  filter_upwards [Setting.result.N_far, Native.API.wall] with _ hn hu p hp hw
  have he := hn p (by rarith [hw, Real.two_le_pi])
  rw [j, Gauge.comp_scale, Gauge.comp_map, Function.comp_apply,
    he.1.eq_of_nhds, he.2.eq_of_nhds]
  exact ⟨one_mul _, hu p hp.2 hw⟩

lemma N_maps : Ev (MapsTo (Map.N Native.model).map R (Canvas.ball 1)) :=
  Setting.result.N_small.good.mono fun h _ hp => by
    simpa only [Canvas.ball, mem_ofPred_eq, one_mul] using (h _ hp).target

lemma j_fill [Gauge.API] :
    Ev (∀ p ∈ R, arena.fill =ᶠ[𝓝 p] j.act portrait.fill) := by
  filter_upwards [Setting.result.N_small.good, N_maps, Native.API.small.good]
    with _ hn hm hu p hp
  rw [Setting.arena_fill]
  exact (Gauge.API.comp_act (hn p hp) (hu _ (hm hp)) portrait.fill).symm

variable [Sparse] [Gauge.API]

lemma j_light : Light j R := Gauge.API.small_comp
  (widen Setting.result.N_small (by price [])) (widen Native.API.small (by price [])) N_maps

lemma j_maps : Ev (MapsTo j.map R S) :=
  Gauge.API.small_mapsTo j_light (.of_forall (by norm_num)) (by price [])

end

variable [Yard] [Puffer]

def K (f : Gauge) [UIdx] : Gauge := j.comp f

structure Linked (b f : Hy Gauge) : Prop where
  bridge : Bridge b
  light : Light f U
  comm : Ev (∀ p ∈ U, (b.comp (K f)).Agree yardGauge p)

variable [PortraitAPI] [Native.API] [Map.TransformAPI] [Sparse] [Gauge.API]

lemma forward {b : Hy Gauge} (hb : Bridge b) : Light (b.comp j) R :=
  Gauge.API.small_comp j_light (widen hb.b_small (by price [])) j_maps

lemma exists_linked [YardOK] [PortraitBridgeAPI] :
    ∃ f : Hy Gauge, ∃ b : Hy Gauge, Linked b f := by
  obtain ⟨b, hb⟩ := PortraitBridgeAPI.bridge
  obtain ⟨i, hi, hinv⟩ := Gauge.API.small_inverse (K := 1/10) (forward hb)
    (.of_forall (by norm_num)) (by price [])
  have hy : Light yardGauge U := widen (yardGauge_small _) (by price [])
  have hm : Ev (MapsTo yardGauge.map U D) :=
    Gauge.API.small_mapsTo hy (.of_forall (by norm_num)) (by price [])
  refine ⟨i.comp yardGauge, b, hb, Gauge.API.small_comp hy hi hm, ?_⟩
  filter_upwards [hinv, hm, hy.good] with _ hi hm hy p hp
  have h := agree_comp (hy p hp).cd_map.continuousAt (hi.right _ (hm hp))
  simpa only [K, Gauge.comp_assoc, Gauge.ident_comp] using h

namespace Linked

variable {b f : Hy Gauge} (link : Linked b f)
include link

omit [PortraitAPI] [Native.API] [Map.TransformAPI] in
lemma maps : Ev (MapsTo f.map U D) :=
  Gauge.API.small_mapsTo link.light (.of_forall (by norm_num)) (by price [])

lemma kmaps : Ev (MapsTo (K f).map U S) := by
  filter_upwards [j_maps, link.maps] with _ hj hf using fun _ hp => hj (subset (hf hp))

lemma klight : Light (K f) U :=
  Gauge.API.small_comp link.light j_light (link.maps.mono fun h _ hp => subset (h hp))

lemma act :
    Ev (∀ p ∈ U, f.act arena.fill =ᶠ[𝓝 p] (K f).act portrait.fill) := by
  filter_upwards [link.maps, link.light.good, j_light.good, j_fill]
    with _ hm hf hj he p hp
  have h := subset (hm hp)
  exact (act_congr (hf p hp) (he _ h)).trans
    (Gauge.API.comp_act (hf p hp) (hj _ h) portrait.fill).symm

lemma event [YardOK] : Ev (f.map offset = 0) := by
  have ho : Ev (offset ∈ U) := by
    simp only [Canvas.tube, mem_ofPred_eq, offset, sp_tx, rad_zero, tx_zero, ev_and]
    exact ⟨.of_forall Real.pi_div_two_pos.le, by price [offset_tiny]⟩
  filter_upwards [ho, link.maps, link.comm, j_zero, link.bridge.event, YardOK.gauge,
    Gauge.API.small_injOn (forward link.bridge)] with _ ho hm hc hj hb hy hi
  refine hi (subset (hm ho)) (by constructor <;> simp <;> positivity) ?_
  have he := (hc offset ho).1.eq_of_nhds
  rw [yard_event hy] at he
  exact he.trans (by rw [Gauge.comp_map, Function.comp_apply, hj, hb])

lemma wall :
    Ev (∀ p ∈ U, rad (sp p) = π / 2 →
      mark 1 (f.map p) = Yard.mark (Yard.toDisk p) ∧ f.scale p = yardGauge.scale p) := by
  filter_upwards [link.maps, link.light.good, link.kmaps, link.klight.good, link.comm,
    j_wall, link.bridge.b_mark] with _ hm hf hkm hk hc hj hb p hp hw
  obtain ⟨s₁, e₁⟩ := hj _ (hm hp) ((hf p hp).wall_iff.mp hw)
  obtain ⟨s₂, e₂⟩ := hb _ (hkm hp) ((hk p hp).wall_iff.mp hw)
  constructor
  · have he : b.map ((K f).map p) = yardGauge.map p := (hc p hp).1.eq_of_nhds
    rw [he, Twist.mark, Function.comp_apply, K, Gauge.comp_map, Function.comp_apply, e₁] at e₂
    rw [← e₂, Yard.mark]
    exact congrArg Yard.labMark (on_disk p)
  · rw [← (hc p hp).2.eq_of_nhds, Gauge.comp_scale, s₂,
      K, Gauge.comp_scale, s₁, mul_one, mul_one]

lemma flip_k [YardOK] : Ev (∀ p ∈ U, FlipAt (K f) p) := by
  filter_upwards [link.kmaps, link.bridge.b_flip, link.comm, YardOK.gauge,
    link.bridge.b_small.good, Gauge.API.small_injOn link.bridge.b_small]
    with _ hm hb hc hy hg hi p hp
  have hq := flip_tube hp
  obtain ⟨yb, ys⟩ := flip_yard hy p
  obtain ⟨bb, bs⟩ := hb _ (hm hp)
  rw [← (hc _ hq).1.eq_of_nhds, ← (hc _ hp).1.eq_of_nhds, Gauge.comp_map,
    Function.comp_apply, Function.comp_apply, ← bb] at yb
  have he := hi (hm hq) (flip_tube (hm hp)) yb
  rw [← (hc _ hq).2.eq_of_nhds, ← (hc _ hp).2.eq_of_nhds, Gauge.comp_scale,
    Gauge.comp_scale, he, bs] at ys
  exact ⟨he, mul_right_cancel₀ (hg _ (hm hp)).pos.ne' ys⟩

lemma flip [YardOK] :
    Ev (∀ p ∈ U,
      pull (f.act arena.fill (Yard.flip p)) (-eta 4) = f.act arena.fill p) := by
  filter_upwards [link.kmaps, link.bridge.fill_flip, link.flip_k, link.klight.good, link.act]
    with _ hm hg hf hk ha p hp
  rw [(ha _ (flip_tube hp)).eq_of_nhds, (ha _ hp).eq_of_nhds]
  exact flip_pull (by norm_num) hk hf hp (hg _ (hm hp))

variable [YardOK] [YardGate] [PufferOK] [Canvas.API]

lemma diff {p : Hy (V 4)} (hp : Ev (p ∈ U)) :
    AllJetAt bM m (f.act arena.fill - Yard.polar Yard.g) p := by
  have hm : Ev ((K f).map p ∈ S) := by
    filter_upwards [hp, link.kmaps] with _ hp hm using hm hp
  have hk : AllJetAt .base 1 ((K f).map - id) p := (link.klight.map hp).mono (by price [])
  have hu : AllJetAt .base 1 (fun _ => (1:ℝ)) p := .const (by price [])
  have hs : AllJetAt .base 1 (K f).scale p :=
    (((link.klight.scale hp).mono (by price [])).add hu).congr
      (.of_forall (.of_forall fun _ => (sub_add_cancel ..).symm))
  have hw : Budget.base ≤ bM := by price []
  have he := Gauge.API.jet_act (hk.mono_budget hw) (hs.mono_budget hw)
    (link.bridge.b_diff hm)
  refine (((lab_diff hp).mono_budget hw).sub he).congr ?_
  filter_upwards [hp, hm, link.klight.good, link.bridge.b_small.good, link.act, link.comm]
    with _ hp hm hk hb ha hc
  rw [act_sub]
  have h := (Gauge.API.agree_act (hc p hp) (Yard.polar Yard.past)).symm.trans
    (Gauge.API.comp_act (hk p hp) (hb _ hm) _)
  filter_upwards [h, ha p hp] with q h ha
  rw [Pi.sub_apply, ha, Pi.sub_apply, Pi.sub_apply, h]
  abel

end Linked
end Transfer
end

/-! ## Normal coordinates comparison

Build the display for the offset-ray lemma. At the target we use
arena physical fill times `b` (here the reciprocal Gauss factor).
At the source use yard physical metric times the corresponding `b`,
thus compact metric times `z`. -/

section
namespace ForRay

open Ultra _root_.Set _root_.Filter Canvas Launch WGeo Wave Unfold Ray
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Launch.Price

attribute [local instance] Setting.make

local notation "U" => Canvas.tube (1/20)
local notation "B" => Metric.closedBall (0 : V 4) (1/100)

lemma time (p : V 4) : |p 0| ≤ ‖p‖ := norm_le_pi_norm p 0

lemma few (p : V 4) : rad (sp p) ≤ 10 * ‖p‖ := by
  refine (rad_le _).trans (mul_le_mul ?_ (norm_sp_le p) (norm_nonneg _) (by norm_num))
  exact Real.sqrt_le_iff.mpr (by norm_num)

lemma r_le {p : V 4} (hp : p ∈ B) : rad (sp p) ≤ 1/5 := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rarith [few p, hp]

lemma subset : B ⊆ U := by
  intro p hp
  refine ⟨(r_le hp).trans (by rarith [Real.two_le_pi]), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rarith [hp, time p]

def weight (p : V 4) := (factor 1 p ^ 2)⁻¹

lemma weight_cd [Canvas.API] {p : V 4} (hp : p ∈ B) : ContDiffAt ℝ ∞ weight p := by
  have hf := factor_pos one_pos (by rarith [r_le hp, Real.two_le_pi] :
    1 * rad (sp p) < π / 2)
  exact ((Canvas.API.smooth_factor.contDiffAt.comp p
    (contDiffAt_const.prodMk contDiffAt_id)).pow 2).inv (pow_ne_zero _ hf.ne')

lemma yard_gauss [Request] [Design] [Scene] [Yard] [UIdx] (hy : Yard.Setup)
    {p : V 4} (hp : p ∈ B) :
    Yard.polar Yard.g p *ᵥ p = yardGauge.scale p ^ 2 • (eta 4 *ᵥ p) := by
  have ht := (subset hp).2
  have he : Yard.time 0 = 0 := by simp [Yard.time]
  have hg := hy.gauss 0 (by rw [he, abs_zero]; exact div_nonneg (by norm_num) m_pos.le)
    p (by rarith [ht]) (r_le hp)
  have he' : tx 0 0 = (0 : V 4) := by simp
  simp only [he, he', add_zero] at hg
  exact hg

variable [Request] [Design] [Scene]

def range [UIdx] : Set (V 4) := {p | ‖p‖ ≤ 2000 * r0}

lemma small_range [Sparse] :
    Ev (range ⊆ B ∩ central ∩ short) := by
  filter_upwards [show Ev (2000 * r0 ≤ 1/100) by price []] with _ h p hp
  change ‖p‖ ≤ _ at hp
  have hb : p ∈ B := Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hp.trans h)
  have ht : |p 0| ≤ 10^6 * r0 := by rarith [time p, hp, norm_nonneg p]
  exact ⟨⟨hb, ht, by rarith [few p, hp, norm_nonneg p]⟩, ht, (subset hb).1⟩

lemma source_range [UIdx] : Display.region ⊆ range := by
  intro p hp
  rw [Display.region, Metric.mem_ball, dist_zero_right] at hp
  change ‖p‖ ≤ _
  rarith [hp, norm_nonneg p]

lemma source_tiny [Sparse] : Ev (Display.region ⊆ U) :=
  small_range.mono fun h _ hp => subset (h (source_range hp)).1.1

variable [Portraits] [PortraitAPI]

def b [UIdx] (p : V 4) := (arena.gauss p)⁻¹

def metric [UIdx] (p : V 4) := b p • phys 1 arena.fill p

def z [UIdx] (f : Gauge) (p : V 4) := b (f.map p) * weight p

def display [Yard] [UIdx] (f : Gauge) (x : V 3) : Display where
  H := f.map
  g := metric ∘ f.map
  s p := z f p • Yard.polar Yard.g p
  endpoint := x

structure Data [Yard] (f : Hy Gauge) : Prop where
  light : Gauge.Small .base (M ^ (0.4 : ℝ)) f U
  event : Ev (f.map offset = 0)
  diff {p : Hy (V 4)} : Ev (p ∈ U) →
    AllJetAt bM m (f.act arena.fill - Yard.polar Yard.g) p

variable [ArenaAPI]

lemma alignment : Alignment arena.cap arena.fill arena.gauss arena.mass :=
  ArenaAPI.alignment .cap

lemma bjet {p : Hy (V 4)} (hp : Ev (p ∈ central)) : AllJetAt .base 1 b p := by
  have hg := alignment.gauss_cost hp
  obtain ⟨C,hC⟩ := bound_one_iff.mp (Budget.bound_base.mp hg.val)
  have hmem : Ev (arena.gauss p ∈ Icc 1 C) := by
    filter_upwards [hp, alignment.centered, hC] with _ hp hc h
    have hp := hc.positive p hp
    constructor
    · have hi := le_trans (le_abs_self _) (Setting.gauss_inv p)
      rwa [← one_div, div_le_iff₀ hp, one_mul] at hi
    · simpa [abs_of_pos hp] using h
  exact hg.comp_left (.of_compact isCompact_Icc
    (f := fun x : ℝ => x⁻¹)
    (fun _ hx => contDiffAt_id.inv (one_pos.trans_le hx.1).ne') hmem)

lemma metric_jet [Canvas.API] [EmptyAPI] [Sparse] {p : Hy (V 4)}
    (hp : Ev (p ∈ range)) : AllJetAt .base 1 metric p := by
  have h : Ev (p ∈ B ∩ central ∩ short) := by
    filter_upwards [hp, small_range] with _ hp hs using hs hp
  obtain ⟨h₁, hs⟩ := ev_and.mp h
  obtain ⟨hp, hc⟩ := ev_and.mp h₁
  have he : AllJetAt .base 1 emptyMetric p :=
    .of_compact (isCompact_closedBall ..) (fun _ _ => EmptyAPI.smooth.contDiffAt) hp
  have hf := ((alignment.fill_close hs).mono (by price [])).add he
  simp only [Pi.sub_apply, sub_add_cancel] at hf
  have hw : AllJetAt .base 1 weight p :=
    .of_compact (isCompact_closedBall ..) (fun _ => weight_cd) hp
  exact ((bjet hc).smul (hw.smul hf)).mono (by price [])

namespace Data

variable [Sparse] [Yard] {f : Hy Gauge} (h : Data f)
include h

omit [ArenaAPI] in
lemma small {p : Hy (V 4)} (hp : Ev (p ∈ Display.region)) :
    AllJetAt .base (M ^ (0.4 : ℝ)) (f.map - id) p :=
  h.light.map (by filter_upwards [source_tiny, hp] with _ hs hp using hs hp)

omit [ArenaAPI] in
lemma jet {p : Hy (V 4)} (hp : Ev (p ∈ Display.region)) :
    AllJetAt .base 1 f.map p := by
  have hi : AllJetAt .base 1 id p := by
    refine .of_compact (s := B) (isCompact_closedBall ..) (fun _ _ => contDiffAt_id) ?_
    filter_upwards [hp, small_range] with _ hp hs using (hs (source_range hp)).1.1
  have hf := ((h.small hp).mono (by price [])).add hi
  simpa only [Pi.sub_apply, sub_add_cancel] using hf

omit [ArenaAPI] in
lemma image {p : Hy (V 4)} (hp : Ev (p ∈ Display.region)) :
    Ev (f.map p ∈ range) := by
  have hval : ‖f.map p - p‖ ≲[Budget.base] M ^ (0.4 : ℝ) := (h.small hp).val
  have hd : Ev (‖f.map p - p‖ ≤ r0) := by price [hval]
  filter_upwards [hp, hd] with _ hp hd
  rw [Display.region, Metric.mem_ball, dist_zero_right] at hp
  exact (norm_le_norm_sub_add _ p).trans (by rarith [hd,hp,norm_nonneg p])

variable [Canvas.API]

lemma zjet {p : Hy (V 4)} (hp : Ev (p ∈ Display.region)) :
    AllJetAt .base 1 (z f) p := by
  have hw : AllJetAt .base 1 weight p := by
    refine .of_compact (isCompact_closedBall ..) (fun _ => weight_cd) ?_
    filter_upwards [hp, small_range] with _ hp hs using (hs (source_range hp)).1.1
  refine (((h.jet hp).comp_left (bjet ?_)).smul hw).mono (by price [])
  filter_upwards [h.image hp, small_range] with _ hp hs using (hs hp).1.2

lemma error [Gauge.API] {p : Hy (V 4)} (hp : Ev (p ∈ Display.region)) (x : Hy (V 3)) :
    AllJetAt bM m (display f x).err p := by
  have hd := h.diff (p := p) (by filter_upwards [source_tiny, hp] with _ hs hp using hs hp)
  refine ((((h.zjet hp).mono_budget (by price [])).smul hd).mono (by price [])).congr ?_
  filter_upwards [source_tiny, h.light.good, hp] with _ hs hf hp
  filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
  have he := Gauge.API.phys_act (hf q (hs hq)) arena.fill
  change weight q • f.act arena.fill q = pull (phys 1 arena.fill (f.map q)) _ at he
  change pull (metric _) (jacmat f.map q) - z f q • _ = z f q • _
  rw [Pi.sub_apply, smul_sub, metric, smul_pull, ← he, smul_smul]
  rfl

variable [Gauge.API] [YardOK]

lemma exact_display {x : Hy (V 3)}
    (hx : Ev (r0 / 100 ≤ rad x ∧ rad x ≤ 100 * r0)) :
    Ev (display f x).Exact := by
  have hh : Ev (∀ p ∈ Display.region, f.map p ∈ range ∧ ContinuousAt (z f) p) := by
    refine ev_forall.mpr fun p => ev_imp.mpr fun hp => ev_and.mpr ⟨h.image hp, ?_⟩
    exact ((h.zjet hp) 0).cd.mono fun h => h.continuousAt
  filter_upwards [hx, h.event, hh, small_range, alignment.centered, alignment.fill_basic,
    YardOK.setup, (yardGauge_small (1/20)).good] with _ hx he hh hr hc hf hy hg
  refine ⟨hx, he, ?_, fun p hp => ?_, ?_⟩
  · change metric (f.map offset) = _
    rw [he, metric, b, hc.base_b, hc.base, inv_one, one_smul]
  · obtain ⟨⟨_, h₁⟩, h₂⟩ := hr (hh p hp).1
    refine ⟨((hf _ h₂).sliced.isSymm.smul _).smul _, ?_⟩
    change metric _ *ᵥ f.map p = eta 4 *ᵥ f.map p
    rw [metric, Matrix.smul_mulVec, hc.normal _ h₁, b, inv_smul_smul₀ (hc.positive _ h₁).ne']
  · refine ⟨fun p => z f p * yardGauge.scale p ^ 2, fun p hp => ?_⟩
    have hb := (hr (source_range hp)).1.1
    have hs := (hg p (subset hb)).cd_scale.continuousAt
    refine ⟨((hy.long.sliced _).isSymm.pull _).smul _, (hh p hp).2.mul (hs.pow 2), ?_⟩
    change (z f p • Yard.polar Yard.g p) *ᵥ p = _
    rw [Matrix.smul_mulVec, yard_gauss hy hb, smul_smul]

lemma retarded [EmptyAPI] {x : Hy (V 3)}
    (hx : Ev (r0 / 100 ≤ rad x ∧ rad x ≤ 100 * r0)) :
    AllJetAt bM m (fun y => Launch.u (f.map (offset + tx (rad y) y))) x := by
  have hd : Display.Good (display f x) :=
    { data := h.exact_display hx
      small := h.small
      metric := fun hp => (h.jet hp).comp_left (metric_jet (h.image hp))
      error := fun hp => h.error hp x }
  exact hd.estimate

end Data
end ForRay
end

/-! ## Assembly -/

section
namespace Fitting

open Ultra _root_.Set _root_.Filter Canvas Launch WGeo Wave Transfer
open scoped _root_.ContDiff Real _root_.Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise Launch.Price

attribute [local instance] Setting.make
local notation "W" => Canvas.tube (1/20)

variable [Request] [Design] [Scene] [Sparse]

lemma narrow : Ev (10^4 * r0 < 1/20) := by price []

lemma sub : Ev (standsTube ⊆ W) :=
  narrow.mono fun h => Transfer.wider h.le

variable [Portraits] [Yard] [Puffer] [PortraitAPI] [Native.API] [Map.TransformAPI]
  [Gauge.API] [YardOK] [PortraitBridgeAPI]

@[instance_reducible] public def stands : Stands where
  stand := exists_linked.choose

attribute [local instance] stands

variable [ArenaAPI] [Canvas.API] [YardGate] [PufferOK] [Sky.LabAPI] [EmptyAPI]

public theorem standsOK : StandsAPI := by
  obtain ⟨b, link⟩ := (exists_linked.choose_spec : ∃ b : Hy Gauge, Linked b stand)
  refine
    { small := link.light.subset sub
      event := link.event
      mark := ?_
      induces := ?_
      flip := ?_
      diff := ?_
      offset_cost := ?_ }
  · filter_upwards [sub, link.wall] with _ hs hw using fun p hp hr => (hw p (hs hp) hr).1
  · filter_upwards [sub, narrow, link.wall, link.light.good,
      Sky.LabAPI.good, Unfold.reach (1/20)] with _ hs hn hw hg hl hr
    intro p hp he
    refine Unfold.induces hl he ((hs hp).2.trans hr) ?_ (hw p (hs hp) he).2
    have ht := hp.2.trans_lt hn
    filter_upwards [(continuous_apply 0).abs.continuousAt.eventually (gt_mem_nhds ht)]
      with q ht he
    have hq : q ∈ W := ⟨he.le, ht.le⟩
    exact ⟨hg q hq, (hw q hq he).1⟩
  · filter_upwards [sub, link.flip] with _ hs hf using fun p hp => hf p (hs hp)
  · exact fun hp => link.diff (by filter_upwards [sub, hp] with _ hs hp using hs hp)
  · exact fun hx => ForRay.Data.retarded ⟨link.light, link.event, link.diff⟩ hx

end Fitting
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Align.Fitting.stands
  SmoothBranching.ADS.Align.Fitting.standsOK

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align
