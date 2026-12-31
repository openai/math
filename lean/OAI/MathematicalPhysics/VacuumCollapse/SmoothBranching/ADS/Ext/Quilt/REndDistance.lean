module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt.REndMacro
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Lantern
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartExtension
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Barrel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.REndCaskAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Coframe
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraChord
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Comparisons and exit from the chamber construction

We relate the BL to the EF comparisons:

* In the far region, turn BL accuracy negligible at polynomial
  radii into EF and end-chart accuracy (including jets). Both time
  directions are needed. All times, with no requirement of closeness
  in a single bounded-time chart. Use that the time changes have
  bounded **centered** jets, e.g. `center_bend`.
* In the compact chamber, account for a slow screw along a symmetry
  of the comparison solution; cf. `cap_kerr` and the coframe
  computation in `Ell.Chart.Coframe`.

`panorama_exists`: if the solutions satisfy the estimates needed at
the seams, get the package (a Portrait in the sense of Align, with
the associated contracts). Uses the sewing and centering constructions
in `Macro`, as well as the gauge comparison with the Fill of the wave
construction. The estimate hypotheses are collected mostly in `Visit`
(extending `Voyage`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Align _root_.Filter Seed Ax
open Ell (Lantern)
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-! ## Pullbacks -/

section

variable {b : Budget} {a c : Hy ℝ} {k : ℕ} {p : Hy (V 4)}
variable {g h : Hy Piece} {f : Hy (V 4 → V 4)}

lemma jet_matrix : JetAt b k a g p ↔ ∀ i j, JetAt b k a (fun x => g x i j) p := by
  let u : Hy (V 4 → Fin 4 → Fin 4 → ℝ) := g
  change JetAt _ _ _ u _ ↔ _
  exact ⟨fun h i j => (h.apply i).apply j, fun h => .pi fun i => .pi (h i)⟩

lemma jet_transpose (hg : JetAt b k a g p) :
    JetAt b k a (fun x => (g x)ᵀ) p :=
  jet_matrix.mpr fun i j => jet_matrix.mp hg j i

lemma jet_mul (hg : JetAt b k a g p) (hh : JetAt b k c h p) :
    JetAt b k (a * c) (fun x => g x * h x) p := by
  refine jet_matrix.mpr fun i j => ?_
  simp only [Matrix.mul_apply]
  refine JetAt.sum (f := fun t x => g x i t * h x t j) fun t _ => ?_
  exact (jet_matrix.mp hg i t).mul (jet_matrix.mp hh t j) (.const _)

lemma jet_jacmat (hf : JetAt b (k + 1) a (fun x => f x - f p) p) :
    JetAt b k a (jacmat f) p := by
  refine jet_matrix.mpr fun i j => ?_
  simpa only [jacmat_apply, pd, fderiv_sub_const] using (hf.pd j).apply i

lemma jet_pull (hf : AllJetAt b 1 (fun x => f x - f p) p)
    (hg : JetAt b k a g (f p)) :
    JetAt b k a (Coord.pullback f g) p := by
  have hj := jet_jacmat (f := f) (k := k) (hf _)
  unfold Coord.pullback pull
  simpa only [one_mul, mul_one] using
    jet_mul (jet_mul (jet_transpose hj) (hg.comp_centered (hf k) (.const _))) hj

lemma pullback_sub (φ : V 4 → V 4) (g h : Piece) :
    Coord.pullback φ (g - h) = Coord.pullback φ g - Coord.pullback φ h := by
  funext
  simp only [Coord.pullback, pull, Pi.sub_apply, mul_sub, sub_mul]

lemma pull_compare (hf : AllJetAt b 1 (fun x => f x - f p) p)
    (hg : AllJetAt b a (g - h) (f p)) :
    AllJetAt b a (Coord.pullback f g - Coord.pullback f h) p := by
  simp only [← pullback_sub]
  exact fun k => jet_pull hf (hg k)

end

/-! ## Changes of time -/

lemma tx_jet {p : Hy (V 4)} {u : Hy (V 4 → ℝ)} {w : Hy (V 4 → V 3)}
    {b : Budget} {A : Hy ℝ} (ht : AllJetAt b A u p) (hx : AllJetAt b A w p) :
    AllJetAt b A (fun q => tx (u q) (w q)) p :=
  (ht.prodMk hx).map (txCLE 3).toContinuousLinearMap

lemma sp_jet {p : Hy (V 4)} {w : Hy (V 4 → V 4)}
    {b : Budget} {A : Hy ℝ} (hw : AllJetAt b A w p) :
    AllJetAt b A (fun q => sp (w q)) p :=
  (hw.map (txCLE 3).symm.toContinuousLinearMap).snd

lemma center_jet (p : Hy (V 4)) (b : Budget) :
    AllJetAt b 1 (fun q => q - p) p := by
  simp only [sub_eq_add_neg]
  exact translate_jet (-p) (.id (by simp; exact Budget.Bound.zero))

private def lag (y : ℝ × ℝ × V 3) : ℝ :=
  2 * y.1 * Real.log (rad y.2.2 / 2 - y.1 * y.2.1)

private lemma lag_eq (μ R : ℝ) (hR : 0 < R) (x : V 3) (hx : 2 * μ < rad x) :
    massDelay μ (rad x) = lag (μ, R⁻¹, R⁻¹ • x) + 2 * μ * Real.log R := by
  have h : rad x / 2 - μ ≠ 0 := by linarith
  dsimp only [lag]
  rw [massDelay, rad_smul, abs_of_pos (inv_pos.mpr hR),
    show R⁻¹ * rad x / 2 - μ * R⁻¹ = (rad x / 2 - μ) / R by ring,
    Real.log_div h hR.ne']
  ring

private lemma lag_cd (μ u : ℝ) (x : V 3)
    (hm : μ ∈ Set.Icc 0.9 1.1) (hu : u ∈ Set.Icc 0 (1/4)) (hx : rad x = 1) :
    ContDiffAt ℝ ∞ lag (μ, u, x) := by
  have hn : x ≠ 0 := rad_pos_iff.mp (hx.symm ▸ one_pos)
  refine (contDiffAt_const.mul contDiffAt_id.fst).mul
    (((((contDiffAt_rad hn).comp (μ, u, x) contDiffAt_id.snd.snd).div_const _).sub
      (contDiffAt_id.fst.mul contDiffAt_id.snd.fst)).log ?_)
  change rad x / 2 - μ * u ≠ 0
  linarith only [hx, mul_le_mul hm.2 hu.2 hu.1 (by norm_num)]

section

variable {μ : Hy ℝ} {p : Hy (V 4)}
variable (hm : Ev (μ ∈ Set.Icc 0.9 1.1)) (hp : Ev (4 ≤ srad p))
include hm hp

lemma delay_center :
    AllJetAt .base 1 (fun q => massDelay μ (srad q) - massDelay μ (srad p)) p := by
  let u : Hy ℝ := (srad p)⁻¹
  let f : Hy (V 4 → ℝ × ℝ × V 3) := fun q => (μ, u, u • sp q)
  have hu : Ev (u ∈ Set.Icc 0 (1/4)) := by
    filter_upwards [hp] with _ hr
    rw [one_div]
    exact ⟨inv_nonneg.mpr (rad_nonneg _), inv_anti₀ (by norm_num) hr⟩
  have hub : u ≲[Budget.base] 1 := Budget.bound_base.mpr
    ((Bound.of_le (hu.mono fun h => h.1) (hu.mono fun h => h.2)).trans (.const _))
  have hf : AllJetAt .base 1 (fun q => f q - f p) p := by
    have hs := (sp_jet (center_jet p .base)).const_smul hub
    simpa only [one_mul, f, Prod.mk_sub_mk, sub_self, ← smul_sub, sp_sub] using
      AllJetAt.zero.prodMk (AllJetAt.zero.prodMk hs)
  have hl : AllJetAt .base 1 lag (f p) := by
    have hc : IsCompact {x : V 3 | rad x = 1} :=
      (isCompact_rad_le 1).of_isClosed_subset (isClosed_eq continuous_rad continuous_const)
        fun _ h => le_of_eq h
    refine .of_compact (isCompact_Icc.prod (isCompact_Icc.prod hc))
      (fun _ h => lag_cd _ _ _ h.1 h.2.1 h.2.2) ?_
    filter_upwards [hm, hu, hp] with _ hm hu hr
    refine ⟨hm, hu, ?_⟩
    change rad (u • sp p) = 1
    rw [rad_smul, abs_of_nonneg hu.1]
    exact inv_mul_cancel₀ (lt_of_lt_of_le (by norm_num) hr).ne'
  have hj := hl.comp_centered hf
  apply (hj.sub (.const hj.val)).congr
  filter_upwards [hm, hp] with _ hm hr
  have hg : 2 * μ < srad p := by linarith only [hm.2, hr]
  have hp0 : 0 < srad p := lt_of_lt_of_le (by norm_num) hr
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hg)] with q hq
  simp only [srad, lag_eq μ _ hp0 _ hq, lag_eq μ _ hp0 _ hg, add_sub_add_right_eq_sub]
  rfl

lemma center_bend :
    AllJetAt .base 1 (fun q => flipEF μ q - flipEF μ p) p := by
  have d := delay_center hm hp
  have hj := center_jet p .base
  apply (tx_jet (((hj.apply 0).neg).sub (d.add d)) (sp_jet hj)).congr
  filter_upwards with _
  filter_upwards with q
  simp only [flipEF, ← tx_sub, srad, Pi.sub_apply, sp_sub]
  ring_nf

end

lemma past_center {f : Hy HarborClock} {p : Hy (V 4)}
    (hm : Ev (f.mass ∈ Set.Icc 0.9 1.1)) (hp : Ev (4 ≤ srad p)) :
    AllJetAt .base 1 (fun q => f.past q - f.past p) p := by
  have hj := center_jet p .base
  apply (tx_jet (((hj.apply 0).neg).sub (delay_center hm hp)) (sp_jet hj)).congr
  filter_upwards with _
  filter_upwards with q
  simp only [HarborClock.past, ← tx_sub, srad, Pi.sub_apply, sp_sub,
    show efLog = massDelay from rfl]
  congr 1
  ring

lemma flip_rad (μ : ℝ) (p : V 4) : srad (flipEF μ p) = srad p := by
  rw [flipEF, srad, sp_tx]

lemma flip_ef [EndAPI] (B : Lantern) {p : V 4} (hm : B.mass ≤ 1.1) (hp : 4 ≤ srad p) :
    Coord.pullback (flipEF B.mass) (B.ef false) p = B.ef true p := by
  let f : HarborClock := ⟨1, 0, B.mass⟩
  have hg : 2 * B.mass < srad p := by linarith
  have hpos : 0 < srad p := by linarith
  have d : DifferentiableAt ℝ (flipEF B.mass) p := by
    have hh : ContDiffAt ℝ ∞ (flipEF B.mass) p :=
      ((contDiff_apply ℝ ℝ _).contDiffAt.neg.sub
        (contDiffAt_const.mul ((EndAPI.smooth_massDelay (by exact hg)).comp p
          (contDiffAt_const.prodMk (contDiffAt_srad hpos))))).tx contDiff_sp.contDiffAt
    exact hh.differentiableAt (by simp)
  have e : Lantern.castTime B.mass true = f.past ∘ flipEF B.mass := by
    funext q
    simp only [Lantern.castTime, ↓reduceIte, Function.comp_apply, HarborClock.past, f,
      flipEF, sp_tx, tx_zero, srad, show efLog = massDelay from rfl]
    congr 1
    ring
  rw [Lantern.ef, Lantern.ef, e]
  exact (Coord.pullback_comp ((f.past_cd (by rwa [flip_rad]) (by rwa [flip_rad])).differentiableAt
    (by simp)) d B.g).symm

/-! ## Reciprocal chart -/

private lemma jet_inv {b : Budget} {z : Hy (V 4)} {f : V 4 → ℝ}
    (hf : AllJetAt b 1 f z) (hn : Ev (f z ≠ 0)) (hi : (f z)⁻¹ ≲[b] 1) :
    AllJetAt b 1 (fun y => (f y)⁻¹) z := by
  have h : AllJetAt b 1 (fun y => (f z)⁻¹ * f y) z := by
    simpa only [one_mul, smul_eq_mul] using hf.const_smul hi
  have j : AllJetAt b 1 (fun y : ℝ => y⁻¹) 1 :=
    .of_near (contDiffAt_inv ℝ one_ne_zero) tendsto_const_nhds
  have k := (h.comp_left (j.congr_point
    (hn.mono fun hn => (inv_mul_cancel₀ hn).symm))).const_smul hi
  simp only [one_mul, smul_eq_mul] at k
  apply k.congr
  filter_upwards [hn] with _ hn
  filter_upwards with x
  rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hn]

private lemma chart_jets [EndAPI] {b : Budget} {z : Hy (V 4)}
    (hz : Ev (v z ∈ Set.Ioc 0 1)) (hi : (v z)⁻¹ ≲[b] 1) :
    AllJetAt b 1 v z ∧ AllJetAt b 1 (fun y => ef y - ef z) z := by
  have hl : Ev (1 ≤ srad z) := hz.mono fun h => (sub_pos.mp h.1).le
  have hu : srad z ≲ 1 :=
    (Bound.of_le (.of_forall (rad_nonneg _))
      (hz.mono fun h => sub_le_iff_le_add.mp h.2)).trans (.const _)
  obtain ⟨x, hx, hn⟩ := near_axis hl hu
  have hp := one_pos.trans_le hx
  have a : AllJetAt b 1 v z := by
    apply (translate_jet (tx (-z 0) 0) (.of_near (EndAPI.smooth_v hp) hn)).congr
    filter_upwards with _
    filter_upwards with y
    rw [v, v, sp_add, sp_tx, add_zero]
  have c : AllJetAt b 1 (fun y => dir (sp y)) z := by
    apply (translate_jet (tx (-z 0) 0) (.of_near
      ((contDiffAt_dir (rad_pos_iff.mp hp)).comp x contDiff_sp.contDiffAt) hn)).congr
    filter_upwards with _
    filter_upwards with y
    rw [Function.comp_apply, sp_add, sp_tx, add_zero]
  have t := jet_inv a (hz.mono fun h => h.1.ne') hi
  have s : AllJetAt b 1 (fun y => (v y)⁻¹ • dir (sp y)) z := by
    simpa only [one_mul] using t.smul c
  refine ⟨a, (tx_jet (((center_jet z b).apply 0).add (t.sub (.const t.val)))
    (s.sub (.const s.val))).congr ?_⟩
  filter_upwards with _
  filter_upwards with y
  rw [ef, ef, ← tx_sub, Pi.sub_apply, add_sub_add_comm]

private lemma scri_compare [EndAPI] {b : Budget} {z : Hy (V 4)}
    (hz : Ev (v z ∈ Set.Ioc 0 1)) (hi : (v z)⁻¹ ≲[b] 1)
    {A : Hy ℝ} {g h : Hy Piece} (hg : AllJetAt b A (g - h) (ef z)) :
    AllJetAt b A (scriPull g - scriPull h) z := by
  obtain ⟨hv, he⟩ := chart_jets hz hi
  have t := (hv.mul hv).smul (pull_compare he hg)
  simp only [one_mul] at t
  apply t.congr
  filter_upwards with _
  filter_upwards with y
  rw [Pi.sub_apply, scriPull, scriPull, sq, Pi.sub_apply, smul_sub]

/-! ## From comparison in BL to both EF comparisons -/

section
variable [Request] [Design]

@[expose] def dew [Moment] : ℝ := d ^ (S 500 : ℝ)

variable [Scene]

section
variable [Sparse]

lemma dew_n (n : ℕ) : dew ≺[poly] h ^ n := by
  have hpow : 1 ≲[poly] h ^ n := by
    have u : 1 ≲[poly] h := by price [hv.same_poly]
    induction n with
    | zero => simp; exact Budget.Bound.rfl
    | succ n hn => simpa only [pow_succ, one_mul] using hn.mul u
  price [show dew ≺[poly] 1 from highTiny, hpow]

lemma dew_fee : dew ≺[poly] fee₂ := by
  unfold fee₂
  price [dew_n 2]

omit [Sparse] in
lemma cash_out {A : Hy ℝ} {g : Hy Piece} {p : Hy (V 4)}
    (hg : AllJetAt poly dew g p) (hA : dew ≺[poly] A) :
    AllJetAt .base A g p :=
  fun k => ⟨(hg k).cd, by price [(hg k).bound, hA]⟩

end

open Canvas

structure Docked (k : Hy Kit) (B : Hy Lantern) : Prop where
  joined : Ev k.Joined
  rough : Ev (k.clock.mass ∈ Set.Icc 0.9 1.1)
  mass : Ev (k.clock.mass = B.mass)
  good : Ev B.Good
  far {p : Hy (V 4)} : Ev (4.32 < srad p) → srad p ≲[poly] 1 →
    AllJetAt poly dew (corePhysical k.outer - B.g) p

namespace Docked

variable [Canvas.API] [BlendAPI] [Sparse] {k : Hy Kit} {B : Hy Lantern} (D : Docked k B)
include D

lemma past {p : Hy (V 4)} (hl : Ev (4.32 < srad p)) (hu : srad p ≲[poly] 1) :
    AllJetAt poly dew (k.core - B.ef false) p := by
  have hp := past_center D.rough (p := p) (hl.mono fun h => le_trans (by norm_num) h.le)
  apply (pull_compare (hp.mono_budget (Budget.base_le poly)) (D.far
    (by simpa only [HarborClock.srad_past])
    (by simpa only [HarborClock.srad_past]))).congr
  filter_upwards [D.mass, D.joined, hl, macro_small hu] with _ hm hj hl hu
  apply (hj.on_outer hl hu).sub
  rw [Lantern.ef, ← hm]
  exact .refl _ _

lemma past_shift {p : Hy (V 4)} (hl : Ev (4.32 < srad p)) (hu : srad p ≲[poly] 1) (e : Hy ℝ) :
    AllJetAt poly dew (corePhysical (k.centered e) - B.ef false) p := by
  have hp := D.past (p := move (e/m) p)
    (by simpa only [srad_move]) (by simpa only [srad_move])
  apply (translate_jet (tx (e/m) 0) hp).congr
  filter_upwards [D.good, hl] with _ hb hl
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hl)] with q hq
  have h := (hb.toric_ef false q (le_trans (by norm_num) hq.le)).time (e/m)
  rw [shiftT_eq_move] at h
  rw [Pi.sub_apply, Kit.core_centered, ← h]
  rfl

lemma future [EndAPI] {p : Hy (V 4)} (hl : Ev (4.32 < srad p)) (hu : srad p ≲[poly] 1)
    (e : Hy ℝ) {μ : Hy ℝ} (hm : Ev (μ = k.clock.mass)) :
    AllJetAt poly dew
      (Coord.pullback (flipEF μ) (corePhysical (k.centered e)) - B.ef true) p := by
  have hp := D.past_shift (p := flipEF k.clock.mass p) (by simpa only [flip_rad])
    (by simpa only [flip_rad]) e
  have hd := center_bend D.rough (p := p) (hl.mono fun h => le_trans (by norm_num) h.le)
  apply (pull_compare (hd.mono_budget (Budget.base_le poly)) hp).congr
  filter_upwards [hm, D.joined, D.mass, hl] with _ hm hj he hl
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hl)] with q hq
  rw [Pi.sub_apply, Pi.sub_apply, hm, he, flip_ef B (by rw [← he]; exact hj.mass)
    (le_trans (by norm_num) hq.le)]

end Docked

@[expose] def edge : ℝ := 0.000009

omit [Request] [Design] [Scene] in
lemma edge_far {z : V 4} (hz : v z ∈ Set.Ioo 0 edge) : 5 < srad (ef z) := by
  rw [srad, ef_radius hz.1, lt_inv_comm₀ (by norm_num) hz.1]
  exact hz.2.trans (by norm_num [edge])

omit [Request] [Design] [Scene] in
lemma edge_there {z : V 4} (hz : |v z| < edge) : Lantern.there z :=
  hz.le.trans (by norm_num [edge])

@[expose] def station (B : Lantern) (o : Bool) : Station := ⟨B.compact o, B.W o⟩

lemma station_matches [Sparse] [EndAPI] {B : Hy Lantern} (hb : Ev B.Good)
    (o : Bool) {g : Hy Piece}
    (cmp : ∀ p : Hy (V 4), Ev (4.32 < srad p) → srad p ≲[poly] 1 →
      AllJetAt poly dew (g - B.ef o) p) :
    Station.Matches edge (station B o) g := by
  intro z _ hz hu n
  have hz : Ev (v z ∈ Set.Ioo 0 edge) := hz.mono fun h => ⟨h.1, h.2.1⟩
  have hp : Ev (4.32 < srad (ef z)) :=
    hz.mono fun h => lt_trans (by norm_num) (edge_far h)
  have he : Ev (srad (ef z) = (v z)⁻¹) := hz.mono fun h => ef_radius h.1
  have hr : srad (ef z) ≲[poly] 1 := by price [he, show (v z)⁻¹ ≲[poly] 1 from hu]
  refine cash_out ((scri_compare (hz.mono fun h =>
    ⟨h.1, h.2.le.trans (by norm_num [edge])⟩) hu (cmp _ hp hr)).congr ?_) (dew_n n)
  filter_upwards [hb, hz] with _ hb hz
  filter_upwards [continuous_v.continuousAt.eventually (Ioo_mem_nhds hz.1 hz.2)]
    with y hy
  have h : Lantern.there y := edge_there (by rw [abs_of_pos hy.1]; exact hy.2)
  rw [Pi.sub_apply, Pi.sub_apply, ← hb.match_end o y h hy.1]
  rfl

lemma chamber_long {g : Hy Piece} {s : Hy Station} (hm : Station.Matches edge s g) :
    Chamber.Long edge s.g g := by
  intro z hz hu n
  have ht : z 0 ≲ 1 :=
    ((abs_same _).2.trans (Bound.of_le (.of_forall (abs_nonneg _))
      (hz.mono fun h => h.1.2.le))).trans (.const _)
  have he : Ev (0 < v z ∧ v z < edge ∧ |z 0| * v z ≤ 1/10) := by
    filter_upwards [hz] with _ hz
    have h := lt_of_abs_lt hz.1.1
    refine ⟨hz.2, h, ?_⟩
    exact (mul_le_mul hz.1.2.le h.le hz.2.le (by norm_num)).trans (by norm_num [edge])
  have hi : (v z)⁻¹ ≲[poly] 1 := by
    price [hu, show Ev (0 < v z) from hz.mono And.right]
  exact (hm ht he hi n).mono_budget (Budget.base_le loss)

end

/-! ## Companion Kerr comparison

Both companions (target station and reference Kerr comparison) are
Lanterns with reciprocal charts, from asymptotically flat completion
of a stationary vacuum exterior. We sew the Kerr one to the analytic
model at the horizon, at a fixed radius, using exact agreement. -/

open Seed.Chamber Ell.Chart

@[expose] def proxy (J : Lantern) (w : Piece) : KCore where
  g p := if srad p ≤ 4.33 then w p else J.ef false p
  endMetric := J.compact false
  W := J.W false

lemma cap_unit : unitClock.cap = unitClock.past := by
  funext q
  simp [unitClock, HarborClock.cap, HarborClock.screw]

structure Sew (δ a : ℝ) (J : Lantern) (w : Piece) : Prop where
  good : J.Good
  ref : Lantern.Reference a J
  inner : Extended δ 4.5 0 unitClock (Kerr.bl a) w

namespace Sew

variable {δ a : ℝ} {J : Lantern} {w : Piece} (S : Sew δ a J w) {p : V 4}
include S

lemma seam (hp : srad p ∈ Set.Icc 4.19 4.5) : J.ef false p = w p := by
  have ht : Lantern.castTime J.mass false = unitClock.past := by rw [S.ref.mass]; rfl
  rw [S.inner.glue _ ⟨le_trans (by norm_num) hp.1, hp.2⟩, cap_unit, Lantern.ef, ht,
    Coord.pullback, S.ref.near _ (by rwa [HarborClock.srad_past])]
  rfl

lemma low (hp : srad p < 4.5) : (proxy J w).g =ᶠ[𝓝 p] w := by
  filter_upwards [continuous_srad.continuousAt.eventually (gt_mem_nhds hp)] with q hq
  simp only [proxy]
  split
  · rfl
  · rename_i hlo
    exact S.seam ⟨le_trans (by norm_num) (not_le.mp hlo).le, hq.le⟩

lemma high (hp : 4.19 < srad p) : (proxy J w).g =ᶠ[𝓝 p] J.ef false := by
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hp)] with q hq
  simp only [proxy]
  split
  · rename_i hlo
    exact (S.seam ⟨hq.le, hlo.trans (by norm_num)⟩).symm
  · rfl

lemma vac (hp : 2 - 2 * δ ≤ srad p) : Vacuum 0 (proxy J w).g p := by
  rcases lt_or_ge (srad p) 4.5 with h | h
  · exact vacuum_congr (S.inner.vacuum p ⟨hp, h.le⟩) (S.low h)
  · have u := lt_of_lt_of_le (by norm_num : (4.19:ℝ) < 4.5) h
    exact vacuum_congr (S.good.vac_ef _ _ u.le) (S.high u)

lemma still (hp : 2 - 2 * δ ≤ srad p) (t : ℝ) :
    (proxy J w).g (move t p) = (proxy J w).g p := by
  simp only [proxy, srad_move]
  rw [← shiftT_eq_move]
  split
  · rename_i h
    exact (S.inner.toric p ⟨hp, h.trans (by norm_num)⟩).time t
  · rename_i h
    exact (S.good.toric_ef _ p (le_trans (by norm_num) (not_le.mp h).le)).time t

lemma scri {z : V 4} (hz : v z ∈ Set.Ioo 0 edge) :
    (proxy J w).endMetric z = scriPull (proxy J w).g z := by
  have hu := lt_trans (by norm_num : (4.19:ℝ) < 5) (edge_far hz)
  rw [scriPull, Coord.pullback, (S.high hu).self_of_nhds]
  exact S.good.match_end false z (edge_there (by rw [abs_of_pos hz.1]; exact hz.2)) hz.1

end Sew

section
variable [Request] [Design] [Scene]

structure Lights (B J : Hy Lantern) : Prop where
  good : Ev B.Good
  ref_good : Ev J.Good
  ref : Ev (Lantern.Reference holeSpin J)
  near : Lantern.Near .base fee₂ B J
  model : Lantern.NearModel .base fee₁ J

lemma Lights.station_good [Sparse] {B J : Hy Lantern} (L : Lights B J) (o : Bool) :
    Station.Good edge (station B o) where
  valid _ hz := by
    filter_upwards [L.good, hz] with _ hb hz using hb.valid o _ (edge_there hz)
  limit {z} _ hz := by
    have he : Ev (Lantern.there z) := hz.mono fun h => edge_there h
    refine ⟨_, fee₁_tiny, (((L.near.compact o z he).mono (Budget.bound_base.mpr fee₂_bound)).add
      (L.model.compact o z he)).congr ?_⟩
    filter_upwards with _
    filter_upwards with y
    exact (sub_add_sub_cancel ..).symm

structure Twins (δ : ℝ) (B J : Hy Lantern) (w : Hy Piece) : Prop extends Lights B J where
  pos : 0 < δ
  inner : Ev (Extended δ 4.5 0 unitClock (Kerr.bl holeSpin) w)
  spin : ∀ p : Hy (V 4), Ev (p ∈ efBelt δ 4.5) → AllJetAt .base holeSpin (w - schw) p

namespace Twins

variable {δ : ℝ} {B J : Hy Lantern} {w : Hy Piece} (T : Twins δ B J w)
include T

lemma sew : Ev (Sew δ holeSpin J w) := by
  filter_upwards [T.ref_good, T.ref, T.inner] with _ h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

variable [Sparse]

lemma schw_approx {p : Hy (V 4)} (hp : Ev (2 - 2 * δ ≤ srad p)) :
    AllJetAt .base fee₁ ((proxy J w).g - schw) p := by
  by_cases hl : Ev (srad p < 4.5)
  · apply ((T.spin p ?_).mono (Budget.bound_base.mpr spin_bound)).congr
    · filter_upwards [T.sew, hl] with _ S h using (S.low h).sub (.refl _ _)
    · exact hp.and (hl.mono le_of_lt)
  · have hu : Ev (4.19 < srad p) := by
      filter_upwards [ev_not.mpr hl] with _ h using lt_of_lt_of_le (by norm_num) (not_lt.mp h)
    apply (T.model.ef false p (hu.mono le_of_lt)).congr
    filter_upwards [T.sew, hu] with _ S h using (S.high h).sub (.refl _ _)

lemma kGood : KGood (δ/2) edge (proxy J w) where
  native _ hp _ := by
    filter_upwards [hp, T.sew] with _ hp S using
      S.vac (le_trans (by linarith only [T.pos]) hp.1.le)
  native_approx _ hp _ :=
    ((T.schw_approx (hp.mono fun h => le_trans (by linarith only [T.pos]) h.1.le)).mono_budget
      (Budget.base_le loss)).mono fee₁_loss
  compact _ hz := by
    filter_upwards [hz, T.ref_good] with _ hz h using h.valid false _ (edge_there hz.1)
  compact_approx z hz :=
    ((T.model.compact false z (hz.mono fun h => edge_there h.1)).mono_budget
      (Budget.base_le loss)).mono fee₁_loss
  match_end _ hz _ := by
    filter_upwards [hz, T.sew] with _ hz S using S.scri ⟨hz.2, lt_of_abs_lt hz.1.1⟩

lemma stationGood :
    StationGood edge (proxy J w) (station B false).g (station B false).W where
  compact _ hz := by
    filter_upwards [hz, T.good] with _ hz h using h.valid false _ (edge_there hz.1)
  close z hz :=
    ((T.near.compact false z (hz.mono fun h => edge_there h.1)).mono_budget
      (Budget.base_le loss)).mono fee₂_loss

lemma upper [Canvas.API] [BlendAPI] {k : Hy Kit} (D : Docked k B)
    {p : Hy (V 4)} (hl : Ev (4.32 < srad p)) (hu : srad p ≲ 1) :
    AllJetAt .base fee₂ (k.core - (proxy J w).g) p := by
  have hh : Ev (4.19 < srad p) := hl.mono fun h => lt_trans (by norm_num) h
  apply ((cash_out (D.past hl (poly.of_bound hu)) dew_fee).add
    (T.near.ef false _ (hh.mono le_of_lt))).congr
  filter_upwards [hh, T.sew] with _ hh S
  filter_upwards [S.high hh] with _ h
  rw [Pi.sub_apply, h]
  exact (sub_add_sub_cancel ..).symm

end Twins

end

/-! ## Comparing around the trapped ray

The cap coordinate change uses a very slow screw. Of course it can
move an unlimited amount in very long times; yet when pulling back
Kerr we can totally ignore this rotation! The effective coframe
(`capFrame`) replaces the Jacobian when the field is toric. We can
control the perturbation using **centered** jets of the actual change.
-/

lemma gap_cap (f : HarborClock) (p : V 4) : gap (f.cap p) = gap p := by
  change |srad (f.cap p) - 3| + _ = _
  rw [HarborClock.srad_cap]; rfl

lemma cap_move (f : HarborClock) (p : V 4) (t : ℝ) :
    f.cap (move t p) = move (-(f.a * t)) (rot (-(f.b * (f.a * t))) (f.cap p)) := by
  let u := f.a * (-p 0 - efLog f.mass (srad p))
  have e : tx (u - f.a * t) (sp p) = move (-(f.a * t)) (tx u (sp p)) := by
    rw [move, ← tx_add, add_zero, sub_eq_add_neg]
  have h : f.a * (-(move t p) 0 - efLog f.mass (srad p)) = u - f.a * t := by
    change f.a * (-(p 0 + t) - _) = _
    dsimp only [u]
    ring
  simp only [HarborClock.cap, HarborClock.screw, HarborClock.past, sp_move, srad_move, sp_tx,
    tx_zero, h]
  rw [e, show f.b * (u - f.a * t) = -(f.b * (f.a * t)) + f.b * u from by ring,
    ← shiftT_eq_move, rot_shiftT, rot_add]

private lemma rot_jet {p : Hy (V 4)} {f : Hy (V 4 → V 4)}
    (hf : AllJetAt .base 1 f p) (z : Hy ℝ) :
    AllJetAt .base 1 (fun x => rot z (f x)) p := by
  have ha (i : Fin 4) (w : Hy ℝ) (hw : Ev (|w| ≤ 1)) :
      AllJetAt .base 1 (fun x => w * f x i) p := by
    have h : w ≲ 1 := ⟨1, one_pos, by simpa only [abs_one, mul_one]⟩
    simpa only [one_mul, smul_eq_mul] using (hf.apply i).const_smul (Budget.of_bound _ h)
  have hc (i) := ha i (Real.cos z) (.of_forall (Real.abs_cos_le_one _))
  have hs (i) := ha i (Real.sin z) (.of_forall (Real.abs_sin_le_one _))
  refine .pi fun i => ?_
  fin_cases i
  · exact hf.apply 0
  · exact (hc 1).sub (hs 2)
  · exact (hs 1).add (hc 2)
  · exact hf.apply 3

private abbrev Params := ℝ × ℝ × ℝ

private def abc (f : HarborClock) : Params := (f.a, f.b, f.mass)
private def clk (v : Params) : HarborClock := ⟨v.1, v.2.1, v.2.2⟩

private lemma cap_smooth {p : V 4} (hp : 2.5 ≤ srad p) :
    ContDiffAt ℝ ∞ (fun x : Params × V 4 => (clk x.1).cap x.2) (abc unitClock, p) := by
  let u (x : Params × V 4) :=
    x.1.1 * (-x.2 0 - efLog x.1.2.2 (srad x.2))
  have ht : ContDiffAt ℝ ∞ u (abc unitClock, p) := by
    have hm : 2 * (abc unitClock).2.2 < srad p :=
      show 2 * (1:ℝ) < _ from lt_of_lt_of_le (by norm_num) hp
    exact contDiffAt_id.fst.fst.mul
      ((((contDiff_apply ℝ ℝ _).contDiffAt.comp _ contDiffAt_id.snd).neg).sub
        ((efLog_cd hm).comp (abc unitClock, p) (contDiffAt_id.fst.snd.snd.prodMk
          ((contDiffAt_srad (lt_of_lt_of_le (by norm_num) hp)).comp _ contDiffAt_id.snd))))
  have hr : ContDiff ℝ ∞ (fun x : ℝ × V 4 => rot x.1 x.2) :=
    contDiff_rot contDiff_fst contDiff_snd
  simp only [HarborClock.cap, HarborClock.screw, HarborClock.past, sp_tx]
  exact hr.contDiffAt.comp _ ((contDiffAt_id.fst.snd.fst.mul ht).prodMk
    (ht.tx (contDiff_sp.contDiffAt.comp _ contDiffAt_id.snd)))

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : Hy (V 4)} {x : V 4} {a b : Hy E} {e : E}

private lemma pair_jet (ha : Near (𝓝 e) a) (hp : Near (𝓝 x) p) :
    AllJetAt .base 1 (fun y => (a, y)) p :=
  (AllJetAt.const (AllJetAt.of_near contDiffAt_id ha).val).prodMk
    (.of_near contDiffAt_id hp)

private lemma family_diff [CompleteSpace F] {f : E × V 4 → F} {A : Hy ℝ}
    (hf : ContDiffAt ℝ ∞ f (e, x)) (ha : Near (𝓝 e) a) (hb : Near (𝓝 e) b)
    (hd : ‖a - b‖ ≲ A) (hp : Near (𝓝 x) p) :
    AllJetAt .base A (fun y => f (a, y) - f (b, y)) p := by
  refine AllJetAt.comp_sub_of_near ?_ (pair_jet ha hp) (pair_jet hb hp) hf
    (ha.prodMk hp) (hb.prodMk hp)
  simp only [Prod.mk_sub_mk, sub_self]
  exact (AllJetAt.const (Budget.bound_base.mpr hd)).prodMk .zero

end

private lemma cap_center' {f : Hy HarborClock} {p : Hy (V 4)}
    (hf : Near (𝓝 (abc unitClock)) (abc f)) (hl : Ev (2.5 ≤ srad p)) (hu : srad p ≲ 1) :
    AllJetAt .base 1 (fun q => f.cap q - f.cap p) p := by
  obtain ⟨x, hx, hp⟩ := near_axis hl hu
  have hj : AllJetAt .base 1 f.cap (move (-p 0) p) :=
    (pair_jet hf hp).comp_left (.of_near (cap_smooth hx) (hf.prodMk hp))
  let z : Hy ℝ := -(f.b * (f.a * (-p 0)))
  have h := rot_jet (translate_jet (tx (-p 0) 0) hj) (-z)
  apply (h.sub (.const h.val)).congr
  filter_upwards with _
  filter_upwards with q
  change _ = rot (-z) (f.cap (move (-p 0) q)) - rot (-z) (f.cap (move (-p 0) p))
  rw [cap_move, cap_move]
  simp only [z, ← shiftT_eq_move, rot_shiftT, rot_neg_rot]
  rw [shiftT_eq_move, move, move, add_sub_add_right_eq_sub]

private def lens (x : (Params × ℝ) × V 4) : Mat 4 4 :=
  Coord.pullback (clk x.1.1).cap (Kerr.bl x.1.2) x.2

private lemma bl_smooth [Kerr.BLTheory] {p : V 4} (hp : 2.5 ≤ srad p) :
    ContDiffAt ℝ ∞ (Function.uncurry Kerr.bl) (0, p) :=
  (Kerr.contDiffAt_bl (by norm_num)
    ((Kerr.rplus_le _).trans_lt (lt_of_lt_of_le (by norm_num) hp))).of_le le_top

private lemma lens_smooth [Kerr.BLTheory] {p : V 4} (hp : 2.5 ≤ srad p) :
    ContDiffAt ℝ ∞ lens ((abc unitClock, 0), p) := by
  let x : (Params × ℝ) × V 4 := ((abc unitClock, 0), p)
  let f (q : (Params × ℝ) × V 4) := clk q.1.1
  have hm : 2 * (f x).mass < srad p :=
    lt_of_lt_of_le (show (2:ℝ)*1 < 2.5 by norm_num) hp
  have he : 0 < srad p := lt_of_lt_of_le (by norm_num) hp
  have dm : ContDiffAt ℝ ∞ (fun q => (f q).mass) x :=
    contDiffAt_id.fst.fst.snd.snd
  have hj : ContDiffAt ℝ ∞ (fun q => Ell.Chart.capFrame (f q) q.2) x :=
    Ell.Chart.cd_capFrame contDiffAt_id.fst.fst.fst contDiffAt_id.fst.fst.snd.fst dm
      contDiffAt_snd he hm
  have h := (bl_smooth hp).comp x (contDiffAt_id.fst.snd.prodMk contDiffAt_snd)
  have dr : ContinuousAt (fun q => srad q.2) x :=
    (continuous_srad.comp continuous_snd).continuousAt
  apply ((hj.matrix_transpose.matrix_mul h).matrix_mul hj).congr_of_eventuallyEq
  filter_upwards [dr.eventually (lt_mem_nhds he),
    (continuousAt_const.mul dm.continuousAt).eventually_lt dr hm] with q hq1 hq2
  exact Ell.Chart.pull_cap (f q) hq1 hq2 (fun _ _ => Kerr.toric_bl ..)

private lemma lens_shift [Kerr.BLTheory] {p : V 4} (hp : 2.4 < srad p)
    (f : HarborClock) (hm : f.mass ≤ 1.1) (a t : ℝ) :
    lens ((abc f, a), move t p) = lens ((abc f, a), p) := by
  have h : Ax.ToricAt (Coord.pullback f.cap (Kerr.bl a)) p :=
    Ell.Chart.toric_cap f (by linarith) (by linarith) (fun _ _ => Kerr.toric_bl ..)
  rw [← shiftT_eq_move]
  exact h.time t

variable [Request] [Design] [Scene] [Sparse]

lemma tight {f : Hy HarborClock} (hf : Ev f.Good) : TightClock fee₂ f where
  ratio := by
    unfold fee₂
    price [show Ev (|f.a - 1| ≤ d ^ (S 510 : ℝ)) from hf.mono (·.ratio)]
  speed := by
    unfold fee₂
    price [show Ev (|f.b| ≤ d ^ (S 510 : ℝ)) from hf.mono (·.speed)]
  mass := by
    unfold fee₂
    price [show Ev (|f.mass - 1| ≤ h ^ 2 * d ^ (-(S 330 : ℝ))) from hf.mono (·.mass)]

lemma fee₂_tiny : fee₂ ≺ 1 := fee₂_bound.trans_strict fee₁_tiny

lemma spin_near : Near (𝓝 0) holeSpin :=
  near_zero_iff.mpr (spin_bound.trans_strict fee₁_tiny)

private lemma clock_close {f : Hy HarborClock} (hf : Ev f.Good) :
    ‖abc f - abc unitClock‖ ≲ fee₂ := by
  simp only [abc, unitClock, Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs, sub_zero]
  price [(tight hf).mass, (tight hf).speed, (tight hf).ratio]

private lemma clock_near {f : Hy HarborClock} (hf : Ev f.Good) :
    Near (𝓝 (abc unitClock)) (abc f) := by
  simpa only [near_nhds_iff, dist_eq_norm_sub] using (clock_close hf).trans_strict fee₂_tiny

lemma mass_rough {f : Hy HarborClock} (hf : Ev f.Good) :
    Ev (f.mass ∈ Set.Icc 0.9 1.1) :=
  (clock_near hf).snd.snd.mem (Icc_mem_nhds
    (show (0.9:ℝ) < 1 by norm_num) (show (1:ℝ) < 1.1 by norm_num))

lemma cap_center {f : Hy HarborClock} {p : Hy (V 4)}
    (hf : Ev f.Good) (hl : Ev (2.5 ≤ srad p)) (hu : srad p ≲ 1) :
    AllJetAt .base 1 (fun q => f.cap q - f.cap p) p :=
  cap_center' (clock_near hf) hl hu

section
variable [Kerr.BLTheory] {p : Hy (V 4)}
variable (hl : Ev (2.5 ≤ srad p)) (hu : srad p ≲ 1)
include hl hu

lemma cap_kerr {f : Hy HarborClock} (hf : Ev f.Good) :
    AllJetAt .base fee₂
      (Coord.pullback f.cap (Kerr.bl holeSpin) -
       Coord.pullback unitClock.cap (Kerr.bl holeSpin)) p := by
  obtain ⟨x, hx, hp⟩ := near_axis hl hu
  have hd : ‖(abc f, holeSpin) - (abc unitClock, holeSpin)‖ ≲ fee₂ := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def (_, (0:ℝ)), norm_zero,
      max_eq_left (norm_nonneg _)]
    exact clock_close hf
  apply (translate_jet (tx (-p 0) 0) (family_diff (lens_smooth hx)
    ((clock_near hf).prodMk spin_near) ((Near.const _).prodMk spin_near) hd hp)).congr
  filter_upwards [mass_rough hf, hl] with _ hm hl
  have hr : 2.4 < srad p := lt_of_lt_of_le (by norm_num) hl
  filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hr)] with q hq
  change _ = lens ((abc f, holeSpin), move _ q) - lens (_, move _ q)
  rw [lens_shift hq f hm.2, lens_shift hq unitClock (by norm_num [unitClock])]
  rfl

lemma kerr_zero :
    ‖Kerr.bl 0 p - Kerr.bl holeSpin p‖ ≺ 1 := by
  obtain ⟨x, hx, hp⟩ := near_axis hl hu
  have hd : ‖(0:ℝ) - holeSpin‖ ≲ fee₁ := by price [spin_bound]
  have ht := family_diff (bl_smooth hx) (.const _) spin_near hd hp
  have he (p : V 4) (a t : ℝ) : Kerr.bl a (move t p) = Kerr.bl a p := by
    rw [← shiftT_eq_move]
    exact (Kerr.toric_bl a p).time t
  simpa only [Function.uncurry_apply_pair, he] using (Budget.bound_base.mp ht.val).trans_strict fee₁_tiny

end

/-! ## Comparison issued on stitched sectors

`Voyage` collects hypotheses on the pieces of the quilt. Fixed `δ`
here is the full Wick width; the quilt's width for alignment is `δ/2`.
-/

structure Voyage (δ : ℝ) (k : Hy Kit) (B J : Hy Lantern) (w : Hy Piece) : Prop where
  twins : Twins δ B J w
  dock : Docked k B
  active : Ev (k.Active (2 - 2 * δ))
  good : Ev k.clock.Good
  size : δ ≤ 0.01
  wick {p : Hy (V 4)} : Ev (p ∈ efBelt δ 2.75) →
    AllJetAt .base fee₂ (k.wick - w) p
  cask {p : Hy (V 4)} : Ev (srad p ∈ Set.Ioo 2.69 3.26) → 1 ≲ gap p →
    AllJetAt .base fee₂ (k.cask - Kerr.bl holeSpin) p
  shed {p : Hy (V 4)} : Ev (srad p ∈ Set.Ioo 3.2 4.34) →
    AllJetAt .base fee₂ (k.shed - Kerr.bl holeSpin) p
  ring : ∃ R : Hy ℝ, 1 ≲ R ∧ ∀ {p : Hy (V 4)}, srad p - 3 ≺ 1 →
    ‖k.cask p - Kerr.bl 0 p‖ ≺ 1 ∧ JetAt .base 1 R k.cask p

namespace Voyage

variable {δ : ℝ} {k : Hy Kit} {B J : Hy Lantern} {w : Hy Piece} {p : Hy (V 4)}
variable (Vg : Voyage δ k B J w)
include Vg

omit [Sparse] in
lemma proxy_lens (hp : Ev (srad p ∈ Set.Ioo 2.4 4.5)) :
    Ev ((proxy J w).g =ᶠ[𝓝 p] Coord.pullback unitClock.cap (Kerr.bl holeSpin)) := by
  filter_upwards [Vg.twins.sew, hp] with _ S hp
  apply (S.low hp.2).trans
  filter_upwards [continuous_srad.continuousAt.eventually (Ioo_mem_nhds hp.1 hp.2)]
    with q hq using S.inner.glue q ⟨hq.1.le, hq.2.le⟩

variable [Kerr.BLTheory]

lemma proxy_clock (hl : Ev (2.5 ≤ srad p)) (hu : Ev (srad p < 4.5)) :
    AllJetAt .base fee₂ (Coord.pullback k.clock.cap (Kerr.bl holeSpin) - (proxy J w).g) p := by
  have hb : srad p ≲ 1 :=
    (Bound.of_le (.of_forall (rad_nonneg _)) (hu.mono le_of_lt)).trans (.const _)
  apply (cap_kerr hl hb Vg.good).congr
  have h := Vg.proxy_lens ((hl.mono fun h => lt_of_lt_of_le (by norm_num) h).and hu)
  exact h.mono fun h => EventuallyEq.sub (.refl ..) h

lemma sector (hl : Ev (2.5 ≤ srad p)) (hu : Ev (srad p < 4.5)) (hb : srad p ≲ 1)
    {g : Hy Piece} (he : Ev (k.core =ᶠ[𝓝 p] Coord.pullback k.clock.cap g))
    (hg : AllJetAt .base fee₂ (g - Kerr.bl holeSpin) (k.clock.cap p)) :
    AllJetAt .base fee₂ (k.core - (proxy J w).g) p := by
  apply ((pull_compare (cap_center Vg.good hl hb) hg).add (Vg.proxy_clock hl hu)).congr
  filter_upwards [he] with _ h
  filter_upwards [h] with _ h
  rw [Pi.sub_apply, h]
  exact (sub_add_sub_cancel ..).symm

lemma away [Canvas.API] [BlendAPI]
    (hp : Ev (2 - 2 * δ ≤ srad p)) (hb : srad p ≲ 1) (hd : 1 ≲ gap p) :
    AllJetAt .base fee₂ (k.core - (proxy J w).g) p := by
  by_cases hu : Ev (srad p < 2.75)
  · apply (Vg.wick (hp.and (hu.mono le_of_lt))).congr
    filter_upwards [Vg.dock.joined, Vg.twins.sew, hu] with _ hj S hu
    exact (hj.on_wick hu).sub (S.low (hu.trans (by norm_num)))
  have h₁ : Ev (2.69 < srad p) := (ev_not.mpr hu).mono fun h =>
    lt_of_lt_of_le (by norm_num) (not_lt.mp h)
  have hl : Ev (2.5 ≤ srad p) := h₁.mono fun h => le_trans (by norm_num) h.le
  by_cases hu : Ev (srad p < 3.26)
  · refine Vg.sector hl (hu.mono fun h => h.trans (by norm_num)) hb ?_ (Vg.cask ?_ ?_)
    · filter_upwards [Vg.dock.joined, h₁, hu] with _ hj h₁ hu using hj.on_cask h₁ hu
    · simp only [HarborClock.srad_cap]
      exact h₁.and hu
    · simpa only [gap_cap]
  have h₂ : Ev (3.2 < srad p) := (ev_not.mpr hu).mono fun h =>
    lt_of_lt_of_le (by norm_num) (not_lt.mp h)
  by_cases hu : Ev (srad p < 4.34)
  · refine Vg.sector hl (hu.mono fun h => h.trans (by norm_num)) hb ?_ (Vg.shed ?_)
    · filter_upwards [Vg.dock.joined, h₂, hu] with _ hj h₂ hu
      exact hj.on_shed h₂ (hu.trans (by norm_num))
    · simp only [HarborClock.srad_cap]
      exact h₂.and hu
  have h₃ : Ev (4.32 < srad p) := (ev_not.mpr hu).mono fun h =>
    lt_of_lt_of_le (by norm_num) (not_lt.mp h)
  exact Vg.twins.upper Vg.dock h₃ hb

omit [Request] [Design] [Scene] [Sparse] Vg [Kerr.BLTheory] in
private lemma tiny_trans {A B C : Hy (Mat 4 4)} (ha : ‖A - B‖ ≺ 1) (hb : ‖B - C‖ ≺ 1) :
    ‖A - C‖ ≺ 1 := by
  have ha : Near (𝓝 0) (A - B) := by simpa [near_nhds_iff]
  have hb : Near (𝓝 0) (B - C) := by simpa [near_nhds_iff]
  simpa [near_nhds_iff] using ha.add hb

omit [Request] [Design] [Scene] [Sparse] Vg [Kerr.BLTheory] in
private lemma tiny_pull {f : Hy (V 4 → V 4)}
    (hf : AllJetAt .base 1 (fun q => f q - f p) p)
    {g h : Hy Piece} (he : ‖g (f p) - h (f p)‖ ≺ 1) :
    ‖Coord.pullback f g p - Coord.pullback f h p‖ ≺ 1 := by
  have j : JetAt .base 1 ‖g (f p) - h (f p)‖ (fun _ => g (f p) - h (f p)) (f p) :=
    .const Budget.Bound.rfl
  have b := (Budget.bound_base.mp (jet_pull hf j).val).trans_strict he
  change ‖Coord.pullback f (g - h) p‖ ≺ 1 at b
  simpa only [pullback_sub, Pi.sub_apply] using b

lemma native [Canvas.API] [BlendAPI] : Native (δ/2) k (proxy J w) where
  delta := ⟨half_pos Vg.twins.pos, by linarith only [Vg.size]⟩
  active := by
    rw [show 4 * (δ / 2) = 2 * δ by ring]
    exact Vg.active
  proxy hp _ := Vg.twins.schw_approx (hp.mono fun h => le_trans (by linarith) h)
  away hp := Vg.away (hp.mono fun h => le_trans (by linarith) h)
  still := Vg.twins.sew.mono fun S _ hp t => S.still (le_trans (by linarith) hp) t
  ring := by
    obtain ⟨R, hR, hr⟩ := Vg.ring
    refine ⟨R, hR, fun p hp => ?_⟩
    have h : Ev (2.69 < srad p ∧ srad p < 3.26) := by price [hp]
    have hl : Ev (2.5 ≤ srad p) := h.mono fun h => le_trans (by norm_num) h.1.le
    have hu : srad p ≲ 1 := by price [hp]
    have cap := cap_center Vg.good hl hu
    have he : Ev (k.core =ᶠ[𝓝 p] Coord.pullback k.clock.cap k.cask) := by
      filter_upwards [Vg.dock.joined, h] with _ hj h using hj.on_cask h.1 h.2
    obtain ⟨hm, hj⟩ := hr (p := k.clock.cap p) (by simpa only [HarborClock.srad_cap])
    refine ⟨?_, Budget.bound_base.mp ((jet_pull cap hj).congr he).bound⟩
    have hz := kerr_zero (p := k.clock.cap p) (by simpa) (by simpa)
    have u₁ := tiny_pull cap (tiny_trans hm hz)
    have u₂ := (Budget.bound_base.mp (Vg.proxy_clock hl
      (h.mono fun h => h.2.trans (by norm_num))).val).trans_strict fee₂_tiny
    have u₃ := (Budget.bound_base.mp (Vg.twins.schw_approx (hl.mono fun h =>
      le_trans (by linarith only [Vg.twins.pos]) h)).val).trans_strict fee₁_tiny
    have e : Ev (k.core p = Coord.pullback k.clock.cap k.cask p) :=
      he.mono fun h => h.self_of_nhds
    have e' : Ev (‖k.core p - schw p‖ = ‖Coord.pullback k.clock.cap k.cask p - schw p‖) :=
      e.mono fun h => congrArg (fun x => ‖x - schw p‖) h
    price [tiny_trans u₁ (tiny_trans u₂ u₃), e']

end Voyage

/-! ## Export to alignment

In the EF conventions, `false` selects the past-regular end and
`true` the future-regular end of a stationary comparison. On the
past side it is the past-oriented chamber which we supply directly;
on the future side we supply the comparison after a time reversal
adjusted to EF conventions. Both agreements are to negligible error
in the reciprocal chart, through polynomial radii.
-/

open Wave WGeo Canvas
open G (Outer)

variable [Outer] [Cask] [Trace]

structure Scenes : Prop where
  aligned : Ev (Outer.twist.Aligned (rev Outer.g))
  twist (x : Hy ℝ) : Ev (|x| ≤ 0.65) →
    AllJetAt .base (M ^ (0.435 : ℝ)) (Outer.twist.clock - id) x ∧
    AllJetAt .base (M ^ (0.435 : ℝ)) (fun y => Outer.twist.rot y - 1) x
  delay : Map.Delay.Input (rev Outer.g) Trace.fill Outer.mass
  loaded : Ev (T.Barrel.Loaded Cask.g)

structure Visit (δ : ℝ) (k : Hy Kit) (B J : Hy Lantern) (w : Hy Piece) : Prop
    extends Voyage δ k B J w where
  wall_mass : Ev (k.clock.mass = Outer.mass)
  wall : Ev (k.outer = Outer.g)
  chamber : Ev (k.cask = Cask.g)

variable [Yard] [Puffer]

class Panorama where
  image : Portraits
  backdrop : letI := image; PortraitAPI
  chamber : letI := image; PortraitChamberAPI
  gauges : letI := image; PortraitBridgeAPI
  cask : letI := image; PortraitCaskAPI

variable [Canvas.API] [Canvas.Gauge.API] [EndAPI] [BlendAPI] [CurvatureAPI]
variable [Kerr.BLTheory] [Map.Delay.API] [TraceAPI] [LabLaunchAPI] [T.Barrel.Rule]

lemma panorama_exists (h : Scenes)
    {δ : ℝ} {k : Hy Kit} {B J : Hy Lantern} {w : Hy Piece} (v : Visit δ k B J w) :
    Nonempty Panorama := by
  obtain ⟨e, he⟩ := center_exists
  let portraitInst := frame (δ/2) edge (k.centered e) e
  have r := centered_reach v.wall_mass v.wall e
  have n := v.native
  have pg : Station.Matches edge (station B false) (corePhysical portrait.g) :=
    station_matches v.dock.good false (fun _ hl hu => v.dock.past_shift hl hu e)
  have fg : Station.Matches edge (station B true)
      (Coord.pullback (flipEF Outer.mass) (corePhysical portrait.g)) :=
    station_matches v.dock.good true (fun _ hl hu =>
      v.dock.future hl hu e (v.wall_mass.mono Eq.symm))
  refine ⟨⟨portraitInst, {
    ρ_pos := show 0 < edge by norm_num [edge]
    ρ_lt := show edge < _ by norm_num [edge]
    model := model (n.inner e) r he h.delay
    aligned := aligned r h.aligned
    twist_close := twist_close he h.twist
    past := ⟨_, v.twins.station_good false, pg⟩
    future := ⟨_, v.twins.station_good true, fg⟩
  }, ⟨{
    delta := n.delta
    extent := show 0 < edge by norm_num [edge]
    exact_metric := n.exact_core e
    comparisons := ⟨_, _, _, v.twins.kGood, v.twins.stationGood, n.limited e, ?_, chamber_long pg⟩
  }⟩, bridge he _ _ _, ⟨?_⟩⟩⟩
  · apply T.Barrel.Rule.ring _ _ _ h.loaded
    have hb : Ev (|e / m| ≤ (m ^ 2)⁻¹) := by price [he.tiny]
    filter_upwards [v.dock.joined, v.good, hb, v.chamber, v.twins.sew] with _ hj hg hb hc S
    refine ⟨k.clock, e / m, hg, hb, fun p hl hu => ?_⟩
    rw [← hc]
    refine ⟨hj.centered_cask e (lt_of_lt_of_le (by norm_num) hl)
      (lt_of_le_of_lt hu (by norm_num)), ?_⟩
    have h₂ := lt_of_le_of_lt hu (by norm_num : (3.02:ℝ) < 4.5)
    rw [(S.low h₂).self_of_nhds]
    exact S.inner.glue _ ⟨le_trans (by norm_num) hl, h₂.le⟩
  · filter_upwards [v.dock.joined, v.good, v.chamber] with _ hj hg hc
    rw [← hc]
    exact ⟨k.clock, e / m, hg, fun _ hl hu =>
      hj.centered_cask e (lt_of_lt_of_le (by norm_num) hl) (lt_of_le_of_lt hu (by norm_num))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Quilt
