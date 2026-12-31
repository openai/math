module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch.Script
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DRowFacts

/-!
# Ink: coefficient bounds

The nominal and oscillatory coefficients entering the parametrix.
We cost them and their differences under a step of variation in the
inputs. Line cancellation in these coefficients is treated separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Corr Micro Ultra Render Stat.High Render.High
open Cyl hiding shift
open Filter Set Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix
open scoped Render.ModuleShortcut

open Stat.Chart Render.High.Chart Render.Gravity

/-! ## Nominal -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem cnice_post_sub [CompleteSpace F]
    {b : Budget} {p r : Hy ℝ} {f g : Hy (V 4 → E)} {φ : Hy (E → F)}
    (hf : CNice b p 1 f) (hg : CNice b p 1 g)
    (h : CNice b p r (f-g))
    (hφ : ∀ (x : Hy (V 4)) (z : Hy E), Ev (x ≠ 0) →
      Ev (z ∈ segment ℝ (f x) (g x)) → AllJetAt b 1 φ z) :
    CNice b p r (puncture (fun x => φ (f x) - φ (g x))) := by
  refine ⟨.of_forall (puncture_at_zero _), fun x hx => ?_⟩
  refine (((h.at_pt hx).comp_sub (hf.at_pt hx) (hg.at_pt hx) (h := φ)
    (fun z hz => hφ x z hx (by simpa only [smul_zero,add_zero] using hz))).mono
      (by ugrow [])).congr ?_
  filter_upwards [hx] with _ hx
  have ht : ContinuousAt (fun y : V 4 => x + (rad x / p) • y) 0 := by fun_prop
  exact (ht.eventually_ne (by simpa using hx)).mono fun _ hy => puncture_eq _ hy

def glyph (c : Config) (j : ℤ) (f : DiffOp) : DiffOp where
  a i k := look j (coat c.w) (f.a i k)
  b k := look j (coat c.w / rad) (f.b k) + ∑ i, look j (pd i (coat c.w)) (f.a i k)

theorem glyph_local (c : Config) (d : Core) (j : ℤ) :
    localNom c d j = glyph c j (native d) := by
  unfold localNom High.Page.diff glyph
  congr 1
  · funext i k x
    simp only [look_apply,native,coeff_a]
  · funext k x
    simp only [Pi.add_apply,look_apply,Finset.sum_apply,native,coeff_b,coeff_a,Pi.div_apply]

theorem glyph_difference (c : Config) (j : ℤ) (f g : DiffOp) :
    difference (glyph c j f) (glyph c j g) = glyph c j (difference f g) := by
  unfold difference glyph
  congr 1
  · funext i k
    simp only [Pi.sub_apply,map_sub]
  · funext k
    simp only [Pi.sub_apply,map_sub,Finset.sum_sub_distrib,add_sub_add_comm]

variable [Freq] [Later]
local notation "N" => Freq.N

theorem Veil.light {m : Hy (V 4 → ℝ)} (h : Veil m) {f : Hy (V 4 → E)} {A : Hy ℝ}
    (hf : CNice subpow 1 A (puncture f)) (j : Hy ℤ) :
    Hue A (look j m f) := by
  refine fun k => (h.lit hf j k).tcongr ?_
  filter_upwards [h.mask] with _ hm
  funext x
  rw [look_apply,look_apply]
  rcases eq_or_ne (m (wrap x)) 0 with e|e
  · rw [e,zero_smul,zero_smul]
  · obtain ⟨_, -, hK, hm⟩ := hm.compact
    have he : dy j (wrap x) ≠ 0 := smul_ne_zero (by positivity) (hK (hm e)).1
    rw [puncture_eq _ he]

variable {c : Hy Config} (hc : Std 2 c)

omit [Freq] [Later] in
theorem veil_coat (hc : Std 2 c) : Veil (coat c.w) :=
  ⟨hc.map (fun c => coat c.w),.of_forall (mask_coat _)⟩

omit [Freq] [Later] in
theorem veil_rad (hc : Std 2 c) : Veil (coat c.w / rad) :=
  ⟨hc.map (fun c => coat c.w / rad),.of_forall (mask_coat _).div_rad⟩

include hc in
theorem glyph_limpid (j : Hy ℤ) {f : Hy DiffOp} {A : Hy ℝ}
    (ha : ∀ i k, CNice subpow 1 A (puncture (f.a i k)))
    (hb : ∀ k, CNice subpow 1 A (puncture (f.b k))) :
    Limpid A (glyph c j f) := by
  have v (i) : Veil (pd i (coat c.w)) :=
    ⟨hc.map (fun c => pd i (coat c.w)),.of_forall ((mask_coat _).pd _)⟩
  refine ⟨fun i k => (veil_coat hc).light (ha i k) j, fun k n =>
    ((veil_rad hc).light (hb k) j n).tadd ?_⟩
  simp only [Fin.sum_univ_four]
  exact ((((v 0).light (ha _ k) j n).tadd ((v 1).light (ha _ k) j n)).tadd
    ((v 2).light (ha _ k) j n)).tadd ((v 3).light (ha _ k) j n)

omit [Freq] [Later] in
theorem pressA (i k : Fin 4) (y : RowArg) (h : y.Admissible) :
    ContDiffAt ℝ ∞ (fun r : RowArg => r.A i k) y :=
  contDiffAt_pi.mp (contDiffAt_pi.mp h.regular.A_cd i) k

omit [Freq] [Later] in
theorem pressB (k : Fin 4) (y : RowArg) (h : y.Admissible) :
    ContDiffAt ℝ ∞ (fun r : RowArg => r.B k) y :=
  contDiffAt_pi.mp h.regular.B_cd k

include hc in
theorem nominal {d : Hy Core} (hd : Background d) (j : Hy ℤ) :
    Limpid 1 (localNom c d j) := by
  simp only [glyph_local]
  exact glyph_limpid hc j (fun i k => (hd.row_cd (pressA i k)).mono_budget sharp_le)
    (fun k => (hd.row_cd (pressB k)).mono_budget sharp_le)

variable {C : Hy Calendar} {t : Tune} {i : ℕ} {a a' : Hy Act} {r : Hy ℝ}

namespace Step
variable (hs : Step C t i a a' r) (hcal : Calendar.Good C)
    (hd : Background a.d) (hd' : Background a'.d)
include hs

omit [Later] in
theorem records : a.d - a'.d ≲g[subpow,C.macroG] N⁻¹*r := ⟨_,hs.small,.refl _⟩

include hcal
omit [Later] in
theorem metric : CNice subpow 1 (N⁻¹*r) (a.d.g - a'.d.g) :=
  .of_cdGauge (hcal.g_lower hs.records)

omit [Later] in
theorem block : CNice subpow 1 (N⁻¹*r) (a.d.block - a'.d.block) :=
  .of_cdGauge (hcal.block_lower hs.records)

include hd hd'
omit [Later] in
theorem row : CNice subpow 1 (N⁻¹*r) (a.d.row - a'.d.row) := by
  have hb : CNice subpow 1 (N⁻¹*r) (a.d.stress - a'.d.stress) :=
    .of_cdGauge (hcal.stress_lower hs.records)
  refine (((hs.metric hcal).rj2.map Jets.wjEquiv.symm.toContinuousLinearMap).prodMk
    ((hs.block hcal).rj2.prodMk (CNice.null.prodMk hb))).congr ?_
  have h1 := Ev.of_forall (one_ne_zero (α := ℝ))
  filter_upwards [hd.g.cd h1 2,hd'.g.cd h1 2,hd.block.cd h1 2,hd'.block.cd h1 2]
    with _ hg hg' hb hb'
  funext x
  rw [rj2_sub hg hg',rj2_sub hb hb',map_sub,Pi.sub_apply]
  simp only [Pi.sub_apply,Core.row,Prod.mk_sub_mk,sub_self]
  rfl

theorem post [CompleteSpace E] {φ : RowArg → E}
    (hφ : ∀ y, y.Admissible → ContDiffAt ℝ ∞ φ y) :
    CNice subpow 1 (N⁻¹*r)
      (puncture (fun x => φ (a.d.row x) - φ (a'.d.row x))) := by
  have hr := hs.row hcal hd hd'
  refine cnice_post_sub (hd.row.mono_budget sharp_le) (hd'.row.mono_budget sharp_le) hr
    (fun x z hx hz => ?_)
  have hle : Ev (‖z - a.d.row x‖ ≤ ‖(a.d.row - a'.d.row) x‖) := hz.mono fun hz => by
    rw [← dist_eq_norm,Pi.sub_apply,← dist_eq_norm]
    exact (convex_closedBall _ _).segment_subset
      (show _ ∈ Metric.closedBall (a.d.row x) (dist (a.d.row x) (a'.d.row x)) from
        Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall'.mpr le_rfl) hz
  have pert : ‖z - a.d.row x‖ ≺[sharp] 1 := by
    dgrow [hr.val x,hle,hs.size,freq_large zero_lt_one,n1,sharp_le]
  exact (((hd.row_halo hx).perturb_norm pert).allJetAt hφ).mono_budget sharp_le

include hc in
theorem nominal (j : Hy ℤ) :
    Limpid (N⁻¹*r) (difference (localNom c a.d j) (localNom c a'.d j)) := by
  simp only [glyph_local,glyph_difference]
  exact glyph_limpid hc j (fun i k => hs.post hcal hd hd' (pressA i k))
    (fun k => hs.post hcal hd hd' (pressB k))

end Step

omit [Freq] [Later] in
theorem shift_nice {b : Budget} {r : Hy ℝ} {f : Hy (V 4 → E)} (hf : CNice b 1 r f) (j : Hy ℤ) :
    CNice b 1 r (scroll j f) :=
  hf.rescale (r := (2:ℝ)^(j:ℤ)) (.of_forall (zpow_pos (by norm_num) _))

omit [Freq] [Later] in
theorem suitable (hd : Background a.d) (j : Hy ℤ) : Suitable (a.source j) := by
  have nz (x : Hy (V 4)) (hx : Ev (x ≠ 0)) : Ev (dy j x ≠ 0) :=
    hx.mono fun hx => smul_ne_zero (by positivity) hx
  exact ⟨.of_forall (map_zero _),shift_nice hd.g j,shift_nice hd.block j,
    fun x hx => hd.metric (nz x hx),fun x hx => hd.blockPos (nz x hx),
    hd.good.mono (fun h x hx => h (dy j x) (smul_ne_zero (by positivity) hx)),
    hd.pos.mono (fun h _ hx => h (smul_ne_zero (by positivity) hx)),
    .of_forall rfl⟩

/-! ## First-order oscillatory coefficient -/

section

omit [Freq] [Later]
open EAlg

abbrev derivPart := Fin 4 → Ten ℝ

def nib (i : Fin 4) (g : Ten ℝ) : derivPart →L[ℝ] RM :=
  fderiv ℝ (fun v => einB (g,v) i) 0

theorem nib_cd (i : Fin 4) (g : Ten ℝ) (hg : Sliced (mat g)) : ContDiffAt ℝ ∞ (nib i) g := by
  apply ContDiffAt.fderiv (f := fun g v => einB (g,v) i) (g := fun _ => 0)
    (n := ∞) _ contDiffAt_const (by simp)
  exact contDiffAt_pi.mp (einB_cd (x := (g,0)) contDiffAt_id hg.toLorentz.det_ne) i

theorem nib_eq [API] (i : Fin 4) {g : Ten ℝ} (hg : Sliced (mat g)) (v : derivPart) :
    nib i g v = einB (g,v) i := by
  have hd : ContDiffAt ℝ 1 (fun v => einB (g,v) i) 0 :=
    contDiffAt_pi.mp (einB_cd (x := 0) (g := fun v => (g,v)) (contDiffAt_const.prodMk contDiffAt_id) hg.toLorentz.det_ne) i
  have h : HasDerivAt (fun t : ℝ => einB (g,t • v) i) (nib i g v) 0 := by
    have hin : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
    exact (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 hin (zero_smul ..).symm
  have he (t : ℝ) : einB (g,t • v) i = t • einB (g,v) i :=
    congrFun (API.einB_scale (g := (g,v)) t hg.toLorentz.det_ne) i
  simp only [he] at h
  exact h.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (einB (g,v) i))

end

def tailGrad (f : Tensor) (x : V 4) : derivPart := (rj1 f x).2

omit [Freq] [Later] in
theorem tailGrad_eq (f : Tensor) (x : V 4) (i : Fin 4) : tailGrad f x i = rpd i f x := rfl

omit [Freq] [Later] in
theorem tailGrad_sub {f g : Tensor} (hf : IsCd 2 f) (hg : IsCd 2 g) :
    tailGrad (f-g) = tailGrad f - tailGrad g := by
  funext x
  exact congrArg (fun y => y.1.2) (rj2_sub hf hg x)

omit [Later] in
theorem tailGrad_nice {A : Hy ℝ} {f : Hy Tensor} (hf : CNice subpow N A f) :
    CNice subpow N (A*N) (tailGrad f) :=
  .pi fun i => hf.rpd (by ugrow [n1]) i

structure Tint (f : Hy Tensor) : Prop where
  field : CNice subpow N 1 f
  grad : CNice subpow N 1 (tailGrad f)
  halo {x : Hy (V 4)} : Ev (x ≠ 0) → Halo 2 {g | Sliced (EAlg.mat g)} (f x)

theorem set_tint {d : Hy Core} (hd : Background d) : Tint d.g where
  field := (hd.g.mono_budget sharp_le).mono_freq (.of_forall one_ne_zero) (by ugrow [n1])
  grad := by
    have hg : CNice sharp 1 (1*1) (tailGrad d.g) := .pi fun i => hd.g.rpd (.refl _) i
    rw [one_mul] at hg
    exact (hg.mono_budget sharp_le).mono_freq (.of_forall one_ne_zero) (by ugrow [n1])
  halo hx := hd.metric hx

namespace Tint

variable {f g : Hy Tensor} (hf : Tint f)
include hf

omit [Later] in
theorem cd : Ev (IsCd 2 f) :=
  hf.field.cd (Freq.huge.pos.mono fun h => h.ne') _

theorem perturb (hg : CNice subpow N N⁻¹ g) : Tint (f+g) := by
  have h := hf.field.add (hg.mono (by ugrow [n1]))
  refine ⟨h,(hf.grad.add ((tailGrad_nice hg).mono (by ugrow []))).congr ?_,?_⟩
  · filter_upwards [hf.cd,h.cd (Freq.huge.pos.mono fun h => h.ne') 2] with _ hc hc'
    have e := tailGrad_sub hc' hc
    rw [add_sub_cancel_left] at e
    rw [e,add_sub_cancel]
  · intro x hx
    apply (hf.halo hx).perturb_norm
    simp only [Pi.add_apply,add_sub_cancel_left]
    dgrow [hg.val x,n1,sharp_le,freq_large zero_lt_one]

theorem ink (j : Fin 4) :
    CNice subpow N 1 (puncture (fun x => nib j (f x))) := by
  refine CNice.puncture fun x hx =>
    (NiceAt.one_iff.mpr (((hf.halo hx).allJetAt (nib_cd j)).mono_budget sharp_le)).comp
      (.of_forall one_ne_zero) ?_
  simp only [inv_one]
  exact hf.field.niceAt hx

variable [API]

omit [Later] in
theorem linear (j : Fin 4) :
    Ev (∀ x : V 4, x ≠ 0 → einB (rj1 f x) j = nib j (f x) (tailGrad f x)) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hx =>
    ((hf.halo hx).mem Wave.open_metric).mono fun h => (nib_eq j h _).symm

theorem sub (hg : Tint g) (hd : CNice subpow N (N⁻¹*r) (f-g)) (hr : r ≲ₛ 1) (j : Fin 4) :
    CNice subpow N r (puncture (fun x => einB (rj1 f x) j - einB (rj1 g x) j)) := by
  have hn : CNice subpow N (N⁻¹*r) (puncture fun x => nib j (f x) - nib j (g x)) := by
    refine cnice_post_sub hf.field hg.field hd fun x z hx hz => ?_
    have hle : Ev (‖z - f x‖ ≤ ‖(f-g) x‖) := hz.mono fun hz => by
      rw [← dist_eq_norm,Pi.sub_apply,← dist_eq_norm]
      exact (convex_closedBall _ _).segment_subset
        (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall'.mpr le_rfl) hz
    have hp := (hf.halo hx).perturb_norm (y := z)
      (by dgrow [hd.val x,hle,hr,n1,freq_large zero_lt_one,sharp_le])
    exact (hp.allJetAt (nib_cd j)).mono_budget sharp_le
  let L : (derivPart →L[ℝ] RM) →L[ℝ] derivPart →L[ℝ] RM := .id ℝ _
  refine (((hn.bilinear L hf.grad).mono (by ugrow [n1])).add
    (((hg.ink j).bilinear L (tailGrad_nice hd)).mono (by ugrow []))).congr ?_
  filter_upwards [hf.cd,hg.cd,hf.linear j,hg.linear j] with _ cf cg lf lg
  funext x
  rcases eq_or_ne x 0 with rfl|hx
  · simp only [Pi.add_apply,puncture_at_zero,map_zero,_root_.zero_apply,add_zero]
  · simp only [L,Pi.add_apply,puncture_eq _ hx,lf _ hx,lg _ hx,tailGrad_sub cf cg,
      ContinuousLinearMap.id_apply,_root_.sub_apply,Pi.sub_apply,map_sub]
    abel

end Tint

/-! ## Second-order coefficient

Two additional tapers allow us to realize a singular matrix function
on the torus using the composition rule whose hypothesis only asks
for good function estimates near the anchor.
-/

namespace Canvas

section
omit [Freq] [Later]

def width (w : ℕ) := depth w / 2 + 1 + 1 + 1 + 1

def brim (w : ℕ) := taper w (width w)

def tent (w : ℕ) := taper w (width w + 1)

theorem cut₁ (w : ℕ) : IsCut w (width w) (brim w) := (exists_cut ..).choose_spec

theorem cut₂ (w : ℕ) : IsCut w (width w + 1) (tent w) := (exists_cut ..).choose_spec

theorem mask_aux {w : ℕ} {r : ℝ} {f : V 4 → ℝ} (h : IsCut w r f) (hr : r ≤ width w + 1) : Mask f :=
  ⟨h.smooth, _, isCompact_band ..,
    fun _ hx => ⟨hx.1,around_small hx (by unfold width at hr; linarith only [large w,hr])⟩,
    (subset_tsupport _).trans h.supp⟩

open EAlg

abbrev Fabric := ℝ × ℝ × Ten ℝ

def sheet (w : ℕ) (j : ℤ) (f : Tensor) (x : V 4) : Fabric :=
  (brim w (wrap x), coat w (wrap x), look j (tent w) f x)

def apply (l m : Fin 4) (z : Fabric) : RM :=
  Real.smoothTransition (2*z.1-1) • z.2.1 • einA z.2.2 l m

theorem trim {w : ℕ} {x : V 4} (h : brim w (wrap x) ≠ 0) (j : ℤ) (f : Tensor) :
    dy j (wrap x) ≠ 0 ∧ look j (tent w) f x = f (dy j (wrap x)) := by
  have hm := (cut₁ w).supp (subset_tsupport _ h)
  have ht : tent w (wrap x) = 1 := ((cut₂ w).one hm).self_of_nhds
  exact ⟨smul_ne_zero (by positivity) hm.1,by rw [look_apply,ht,one_smul]⟩

theorem exact_rule (w : ℕ) (j : ℤ) (l m : Fin 4) (f g : Tensor) (x : V 4) :
    apply l m (sheet w j f x) - apply l m (sheet w j g x) =
    look j (coat w) (puncture (fun x => einA (f x) l m - einA (g x) l m)) x := by
  simp only [apply,sheet,look_apply]
  rcases eq_or_ne (coat w (wrap x)) 0 with hx|hx
  · simp [hx]
  have he : brim w (wrap x) = 1 :=
    ((cut₁ w).one ((cut_coat w).supp (subset_tsupport _ hx))).self_of_nhds
  have hb := he.trans_ne one_ne_zero
  have ht : tent w (wrap x) = 1 :=
    ((cut₂ w).one ((cut₁ w).supp (subset_tsupport _ hb))).self_of_nhds
  rw [he,puncture_eq _ (trim hb j f).1,ht,one_smul,one_smul,smul_sub]
  norm_num

end

open EAlg

theorem smooth {d : Hy Core} (hd : Background d)
    {w : Hy ℕ} (j : Hy ℤ) (l m : Fin 4)
    (x : Hy (V 4)) (z : Hy Fabric) (hz : ‖z-sheet w j d.g x‖ ≺ₛ 1) :
    AllJetAt subpow 1 (apply l m) z := by
  by_cases hb : Ev (brim w (wrap x) = 0)
  · refine AllJetAt.zero.congr ?_
    have hl : Ev (z.1 < 1/2) := by
      have hs : ‖z-sheet w j d.g x‖ ≺ₛ (1/2) := by ugrow [hz]
      filter_upwards [hb,hs.strict.lt] with _ h hs
      have e := (show ‖(z-sheet w j d.g x).1‖ ≤ ‖z-sheet w j d.g x‖ from le_max_left ..).trans_lt
        (show _ < 1/2 by simpa using hs)
      simp only [Prod.fst_sub,sheet,h,sub_zero,Real.norm_eq_abs] at e
      exact (le_abs_self _).trans_lt e
    exact hl.mono fun hl => (continuous_fst.continuousAt.eventually
      (gt_mem_nhds hl)).mono fun y hy => by
        rw [apply,Real.smoothTransition.zero_of_nonpos (by linarith),zero_smul]
  · have htrim := (ev_not.mpr hb).mono fun hb => trim hb j d.g
    have hmet := (hd.metric (ev_and.mp htrim).1).congr (htrim.mono fun h => h.2.symm)
    have aux (b : Hy ℝ) (h : Ev (b ∈ Icc 0 1)) : Halo 2 univ b :=
      .of_compact_subset (.const (Icc (0:ℝ) 1)) (ev_const.mpr isCompact_Icc) (ev_const.mpr (subset_univ _)) h
    have hb1 := aux (brim w (wrap x)) (.of_forall ((cut₁ _).bound _))
    have hb2 := aux (coat w (wrap x)) (.of_forall ((cut_coat _).bound _))
    have hz' : ‖z-sheet w j d.g x‖ ≺[sharp] 1 := by ugrow [hz,sharp_le]
    refine (((hb1.prod (hb2.prod hmet)).perturb_norm hz').allJetAt ?_).mono_budget sharp_le
    intro y hy
    have hm : Sliced (mat y.2.2) := hy.2.2
    exact ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)).contDiffAt).smul
      (contDiffAt_id.snd.fst.smul (einA_cd contDiffAt_id.snd.snd hm.toLorentz.det_ne l m))

variable {w : Hy ℕ} (hw : Std 2 w)

omit [Freq] [Later] in
theorem shelter (hw : Std 2 w) : Veil (tent w) :=
  ⟨hw.map tent,.of_forall (mask_aux (cut₂ _) le_rfl)⟩

omit [Later] in
theorem pair {f g : Hy Tensor} {j : Hy ℤ}
    (hp : Paint i r (look j (tent w) (f-g))) :
    Paint i r (sheet w j f - sheet w j g) := by
  have hz : Paint i r (fun _ => (0:ℝ)) :=
    .of_sup ⟨.of_forall (TPer.const _),fun _ => JetAt.zero⟩
  refine (hz.prod (hz.prod hp)).congr (.of_forall ?_)
  intro
  funext x
  simp only [sheet,map_sub,Pi.sub_apply,Prod.mk_sub_mk,sub_self]

include hw

theorem post [TorBoxAPI] {d : Hy Core} (hd : Background d) {j : Hy ℤ}
    {f g : Hy Tensor}
    (hf : Paint i N⁻¹ (look j (tent w) (f-d.g)))
    (hg : Paint i N⁻¹ (look j (tent w) (g-d.g)))
    (hp : Paint i r (look j (tent w) (f-g))) (l m : Fin 4) :
    Paint i r (look j (coat w) (puncture (fun x => einA (f x) l m - einA (g x) l m))) := by
  have h1 : Veil (brim w) :=
    ⟨hw.map brim,.of_forall (mask_aux (cut₁ _) (by linarith))⟩
  have h2 : Veil (coat w) := ⟨hw.map coat,.of_forall (mask_coat _)⟩
  have h3 := (shelter hw).lit (hd.g.mono_budget sharp_le) j
  have hm : TorC subpow N (i+20) 1 (sheet w j d.g) :=
    (h1.shade.scaled _).tprod ((h2.shade.scaled _).tprod (h3.scaled _))
  exact (Paint.post_sub hm (pair hf) (pair hg)
    (by dgrow [n1,freq_large zero_lt_one]) (pair hp) (smooth hd j l m)).congr
      (.of_forall (funext fun _ => exact_rule ..))

end Canvas

/-! ## Ink pieces and their variations -/

def Dyed (i : ℕ) (r : Hy ℝ) (f : Hy Tensor) : Prop :=
  ∀ (m : Hy (V 4 → ℝ)), Veil m → ∀ j : Hy ℤ, Paint i r (look j m f)

theorem Dyed.nice {f : Hy Tensor} (h : CNice subpow N r f) : Dyed i r f :=
  fun _ hm j => .of_sup (hm.see n1 (h.scC n1 _) j)

theorem Dyed.soft [DilationAPI] {f : Hy Tensor}
    (h : Cushioned t i f r) : Dyed i (N ^ (-1-t.δ/2) * r) f := by
  obtain ⟨v,hv,hlo,hhi⟩ := h
  intro m hm j
  refine ⟨_,(hm.see n1 hv j).of_le (by omega),?_⟩
  simp only [← map_sub]
  refine ⟨(hm.see n1 hlo j).of_le (by unfold midLevel shoulder; omega),?_⟩
  obtain ⟨lo,hi⟩ := (gbound_scH (t := fun {_} => i) Freq.huge.pos).mp
    (hhi.map (Freq.huge.pos.mono fun h _ => twoG_mono h (by positivity) (by linarith)))
  exact ⟨hm.see_loc lo j,hm.see_loc hi j⟩

omit [Later] in
theorem Dyed.add {f g : Hy Tensor} (hf : Dyed i r f) (hg : Dyed i r g) :
    Dyed i r (f+g) :=
  fun _ hm j => ((hf _ hm j).add (hg _ hm j)).congr (.of_forall (map_add _ _ _).symm)

omit [Later] in
theorem Dyed.mono {f : Hy Tensor} {s : Hy ℝ} (hf : Dyed i r f) (hs : r ≲ₛ s) :
    Dyed i s f :=
  fun _ hm j => (hf _ hm j).mono hs

omit [Later] in
theorem Dyed.neg {f : Hy Tensor} (hf : Dyed i r f) : Dyed i r (-f) :=
  fun _ hm j => (hf _ hm j).neg.congr (.of_forall (map_neg _ _).symm)

open EAlg

def jump (c : Config) (j : ℤ) (g f g' f' : Tensor) : Ink where
  h := look j (coat c.w) (g-g')
  a l m := look j (coat c.w) (puncture fun x => einA (g x) l m - einA (g' x) l m)
  b l := look j (coat c.w/rad) (puncture fun x => einB (rj1 f x) l - einB (rj1 f' x) l)

def Act.full (a : Act) := a.d.g + a.h

def Act.fast (a : Act) := a.d.g + a.x

omit [Freq] [Later] in
theorem Act.pieces (c : Config) (j : ℤ) (a : Act) :
    a.ink c j = jump c j a.full a.fast a.d.g a.d.g := by
  unfold full jump
  rw [add_sub_cancel_left]
  rfl

omit [Freq] [Later] in
theorem card {F G H I : V 4 → RM} :
    puncture (fun x => F x - G x) - puncture (fun x => H x - I x) =
      puncture (fun x => F x - H x) - puncture (fun x => G x - I x) := by
  funext x
  rw [Pi.sub_apply,Pi.sub_apply]
  rcases eq_or_ne x 0 with rfl|hx
  · simp only [puncture_at_zero]
  · simp only [puncture_eq _ hx]
    exact sub_sub_sub_comm ..

omit [Freq] [Later] in
theorem Act.pieces_sub (c : Config) (j : ℤ) (a b : Act) :
    a.ink c j - b.ink c j = jump c j a.full a.fast b.full b.fast -
      jump c j a.d.g a.d.g b.d.g b.d.g := by
  rw [a.pieces,b.pieces]
  have sub (x y : Ink) : x-y = Ink.mk (x.a-y.a) (x.b-y.b) (x.h-y.h) := rfl
  rw [sub, sub (jump _ _ a.full _ b.full _)]
  unfold jump
  congr 1
  · funext l m
    simp only [Pi.sub_apply,← map_sub]
    exact congrArg _ card
  · funext l
    simp only [Pi.sub_apply,← map_sub]
    exact congrArg _ card
  · simp only [← map_sub]
    exact congrArg _ (sub_sub_sub_comm ..)

structure Bill (i : ℕ) (r : Hy ℝ) (K : Hy Ink) : Prop where
  h : Paint i (N⁻¹*r) K.h
  a (l m : Fin 4) : Paint i (N⁻¹*r) (K.a l m)
  b (k : ℕ) (l : Fin 4) : TorC subpow N k r (K.b l)

omit [Later] in
theorem Bill.sub {K L : Hy Ink} (h : Bill i r K) (h' : Bill i r L) : Bill i r (K-L) :=
  ⟨h.h.sub h'.h,fun l m => (h.a l m).sub (h'.a l m),fun k l => (h.b k l).tsub (h'.b k l)⟩

omit [Later] in
theorem Bill.paid {K : Hy Ink} (h : Bill i r K) (hi : 1000 ≤ i) :
    InkBounds K r ∧ Motif i r K :=
  have hlo : 100 ≤ shoulder i := by unfold shoulder; omega
  ⟨⟨fun l m => (h.a l m).sup.of_le hlo,h.b,h.h.sup.of_le hlo⟩,
    h.a,fun l => .of_sup (h.b _ l)⟩

variable [API] [TorBoxAPI]
include hc

theorem jump_bill {d : Hy Core} (hd : Background d) (j : Hy ℤ)
    {g g' f f' : Hy Tensor} (hf : Tint f) (hf' : Tint f')
    (hsub : CNice subpow N (N⁻¹*r) (f-f')) (hr : r ≲ₛ 1)
    (hg : Dyed i N⁻¹ (g-d.g))
    (hg' : Dyed i N⁻¹ (g'-d.g))
    (hp : Dyed i (N⁻¹*r) (g-g')) :
    Bill i r (jump c j g f g' f') := by
  have hw := hc.map Config.w
  have v := Canvas.shelter hw
  exact ⟨hp _ (veil_coat hc) j,
    Canvas.post hw hd (hg _ v j) (hg' _ v j) (hp _ v j),
    fun k l => (veil_rad hc).see n1 ((hf.sub hf' hsub hr l).scC n1 k) j⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Pitch
