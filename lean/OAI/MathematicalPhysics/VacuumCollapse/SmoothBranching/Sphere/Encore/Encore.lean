module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Cycles
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Optics.Model
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore.Depth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GreatCircle
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology

/-!
# Forcing channels on a side excursion

For the twin excursion of VI §21 we need a book providing special
pages on which the minimum of F switches caps. Here we show how to
use them in an effective instrument.

There are three parts.

1. As the fit tolerance goes to zero and we tune to the limiting
   threshold, force the basin of *any* playing station into the
   channels at the special setting. Use depth extremization; a
   purely C⁰ barrier argument.
2. On a finalized compact station family, get the test at finite depth.
3. Route the excursion from the anchor, guiding it by pilots; stay
   slightly beyond the threshold for strict verticality.

Only the resulting `rich` is needed downstream.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore

set_option autoImplicit false
noncomputable section

open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter Geometry World Optics Ultra
open Bichar (Met)
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

def Color (r : unitInterval) (x : V 3) :=
  (0.01 < x 2 ∧ r ≠ 1) ∨ (x 2 < -0.01 ∧ r ≠ 0)

lemma color_near {r : unitInterval} {R : Hy unitInterval} {x : V 3} {X : Hy (V 3)}
    (hr : Near (𝓝 r) R) (hx : Near (𝓝 x) X) (h : Color r x) : Ev (Color R X) := by
  rcases h with ⟨p, n⟩ | ⟨p, n⟩
  · filter_upwards [(Near.const _).ev_lt (hx.apply 2) p, hr.ev_ne (.const _) n]
      with _ p n using Or.inl ⟨p, n⟩
  · filter_upwards [(hx.apply 2).ev_lt (.const _) p, hr.ev_ne (.const _) n]
      with _ p n using Or.inr ⟨p, n⟩

def bias (ε : ℝ) := -0.5 - ε

/-! ## Comparison with neck, up to clocks -/

/-- Tests transfer from a matrix M. Typically M is a conformal
multiple of the metric in a rescaled clock. -/
structure FrameOf (g : Met) (x : V 3) (M : Mat 4 4) : Prop where
  slice (ξ : V 3) :
    SpacelikeKer M (tx 0 ξ) → SpacelikeKer (g (tx 0 x)) (tx 0 ξ)
  time : M 0 0 < 0 → bil (g (tx 0 x)) (tx 1 0) (tx 1 0) < 0

lemma frameOf {ν a : ℝ} (hν : ν ≠ 0) (ha : 0 < a) (g : Met) (x : V 3) :
    FrameOf g x (a • Clock.back ν 0 g (tx 0 x)) := by
  have h (v : V 4) : bil (a • Clock.back ν 0 g (tx 0 x)) v v =
      a * bil (g (tx 0 x)) (tx (ν * v 0) (sp v)) (tx (ν * v 0) (sp v)) := by
    rw [smul_bil, Clock.bil_back, Clock.fderiv_read ν (φ := 0) (differentiableAt_const _)]
    simp [Clock.read]
  constructor
  · intro ξ k v hv hn
    let u := tx (ν⁻¹ * v 0) (sp v)
    have e : tx (ν * u 0) (sp u) = v := by
      unfold u
      rw [tx_zero, sp_tx, mul_inv_cancel_left₀ hν, tx_sp]
    have un : u ≠ 0 := by
      intro hz
      apply hn
      rw [← e, hz]
      simp
    have hu : tx 0 ξ ⬝ᵥ u = 0 := by rwa [tx_zero_dot, sp_tx, ← tx_zero_dot]
    have p := k hu un
    rwa [h, e, mul_pos_iff_of_pos_left ha] at p
  · intro m
    by_contra! bad
    apply m.not_ge
    rw [← bil_single (a • Clock.back ν 0 g (tx 0 x)), ← tx_single_zero, h, sp_tx, tx_zero]
    have e : tx (ν * 1) 0 = ν • (tx 1 0 : V 4) := by rw [← tx_smul, smul_zero]
    rw [e, bil_smul_smul]
    exact mul_nonneg ha.le (mul_nonneg (sq_nonneg _) bad)

def coreBand := Icc (0.16:ℝ) 0.18

/-- The station-level hypotheses. Comparison is only in the core;
outside it we have the rising shoulder condition. -/
structure Heard (f : ℝ → ℝ → Neck) (C τ d c s w : ℝ) (g : Met) : Prop where
  steady : SteadyMetric g
  setup : Geometry.Setup g rim stop
  shoulder : ∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial g r
  curv : c ∈ Curv
  compare x : rad x ∈ coreBand →
    ∃ M, FrameOf g x M ∧ dist M ((f d c).metric C s w (tx 0 x)) ≤ τ

def Hear (f : ℝ → ℝ → Neck) (C τ d s w : ℝ) (g : Met) : Prop :=
  ∃ c, Heard f C τ d c s w g

/-! ## Creased neck algebra -/

variable {γ H δ C d c s w ε τ : ℝ} {f : ℝ → ℝ → Neck} {J : ℕ}
  {x : V 3} {g : Met} {r : unitInterval}

open Geometry.Neck in
lemma spacelike {n : Neck} (hn : x ≠ 0)
    (hp : 0 < n.potential s w (X C x) (angle x)) :
    SpacelikeKer (n.metric C s w (tx 0 x)) (tx 0 (angle x)) := by
  intro v hv nz
  rw [tx_zero_dot] at hv
  rw [bil_metric, sp_tx, Neck.form, dX, hv, ← rad_sq]
  simp only [mul_zero, add_zero, sub_zero]
  rw [mul_assoc _ (v 0), ← sq]
  by_cases ht : v 0 = 0
  · have spatial : sp v ≠ 0 := by
      intro e
      exact nz ((tx_sp v).symm.trans (by rw [ht, e, tx_zero_zero]))
    simp only [ht, mul_zero, zero_smul, add_zero, sq, zero_add, dθ, fderiv_angle hn, hv, sub_zero]
    exact mul_self_pos.mpr (rad_pos_iff.mpr
      (smul_ne_zero (inv_ne_zero (rad_pos_iff.mpr hn).ne') spatial)).ne'
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (mul_pos (by norm_num) hp) (sq_pos_of_ne_zero ht)) (sq_nonneg _)

section
variable (b : Book γ H δ true f)
include b

lemma potential (hc : c ∈ Curv) (d s w Z : ℝ) {θ : V 3} (ht : rad θ = 1) :
    (f d c).potential s w Z θ = c * Z^2 - (1-s)^2 + s * ((f d c).F θ + w) := by
  have hp := curv_pos hc
  have e : 1-s = (f d c).u s * Real.sqrt c := by
    rw [Neck.u, b.c, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  have k := ((b.page d).valid _ hc).untilted rfl θ ht
  rw [Neck.potential, Neck.K, k, b.c, e]
  have h := Real.sq_sqrt hp.le
  linear_combination (Z^2 - (Z - (f d c).u s)^2) * h

/-- Across the threshold the station is strictly vertical at a point
over any minimizing pole with B=0. Includes the homotopy; at strength zero
no pole restriction. -/
lemma vertical (hh : Heard f C τ d c s w g)
    (he : ε ∈ Ioc 0 0.1) (hτ : τ < ε) (hx : rad x = 0.17)
    (pilot : s = 0 ∨ (w = bias ε ∧
      (f d c).F (angle x) = 0.5 ∧ (f d c).B (angle x) = 0)) : Vertical g x := by
  have hm : (f d c).metric C s w (tx 0 x) 0 0 ≤ -ε := by
    rw [← bil_single ((f d c).metric C s w (tx 0 x)), ← tx_single_zero, Neck.bil_metric, Neck.form]
    rw [tx_zero, sp_tx, sp_tx, potential b hh.curv d s w _ (rad_angle _)]
    rw [Neck.X, hx, Neck.dX, Neck.dθ, map_zero, dotProduct_zero]
    rcases pilot with rfl | ⟨rfl, hF, hB⟩
    · simp
      linarith [he.2]
    · rw [bias, hF, hB, smul_zero, add_zero, dotProduct_zero]
      linarith [sq_nonneg (1-s-ε/2), mul_nonneg he.1.le (sub_nonneg.mpr he.2), he.1]
  obtain ⟨M, fr, dist⟩ := hh.compare x (by rw [hx]; constructor <;> norm_num)
  have hM : M 0 0 < 0 := by
    let N := (f d c).metric C s w (tx 0 x)
    rw [dist_eq_norm] at dist
    have dp : ‖(M - N) 0 0‖ < ε :=
      (Matrix.norm_entry_le_entrywise_sup_norm (M - N)).trans_lt (dist.trans_lt hτ)
    have q := (abs_lt.mp (Real.norm_eq_abs _ ▸ dp)).2
    rw [Matrix.sub_apply] at q
    linarith only [q, show N 0 0 ≤ -ε from hm]
  refine ⟨show rad x ∈ Icc rim stop from by rw [hx]; constructor <;> norm_num [rim, stop], ?_⟩
  intro t
  have eq : g (tx t x) = g (tx 0 x) := by
    have h := congrFun (hh.steady t) (tx 0 x)
    rwa [Bichar.shift, ← tx_add, zero_add, add_zero] at h
  change bil (g (tx t x)) (tx 1 0) (tx 1 0) < 0 ∧ _
  rw [eq]
  exact ⟨fr.time hM, by rw [tx_zero]; exact one_pos⟩

end

lemma continuous_twinPage : Continuous twinPage := by unfold twinPage; fun_prop

lemma twinPage_mem (r : unitInterval) : |twinPage r| ≤ 1/2 := by
  obtain ⟨lo, hi⟩ := r.property
  rw [abs_le, twinPage]
  constructor <;> linarith

/-- At threshold on a special page, radial slice positivity can only
fail at the central radius over a minimizing cap. -/
lemma threshold (b : Book γ H δ true f) (tw : TwinPages f)
    (hC : 0 < C) (hc : c ∈ Curv) (hn : x ≠ 0)
    (hk : ¬ SpacelikeKer ((f (twinPage r) c).metric C 1 (bias 0) (tx 0 x)) (tx 0 (angle x))) :
    rad x = 0.17 ∧ Color r x := by
  have h := le_of_not_gt (mt (spacelike hn) hk)
  rw [potential b hc _ 1 (bias 0) _ (rad_angle x), bias] at h
  have low := tw.low r c (angle x)
  have nn := mul_nonneg (curv_pos hc).le (sq_nonneg (Neck.X C x))
  have hX : Neck.X C x = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (le_antisymm (by linarith) nn)).resolve_left (curv_pos hc).ne')
  have hr : rad x = 0.17 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left (neg_ne_zero.mpr hC.ne'))
  refine ⟨hr, ?_⟩
  have hy := congrFun (rad_smul_angle x) 2
  rw [hr, Pi.smul_apply, smul_eq_mul] at hy
  rcases tw.caps r c (angle x) (by linarith) with ⟨p, n⟩ | ⟨p, n⟩
  · exact .inl ⟨by linarith only [p, hy], n⟩
  · exact .inr ⟨by linarith only [p, hy], n⟩

/-!
## Forcing

Let tolerance and bias margin go to zero. We don't need convergence
of the stations: the tests in their core pass through frame comparison.

* In limiting calculations, failure of slice positivity in a
  direction tending to radial forces radius .17 and gives color.
* Radius extremization on the basin detects such failure. Thus
  the entire basin concentrates at radius .17.
* To see this failure at an arbitrary limiting point, use an
  affine support along its radial normal. Affine maximizers in
  the basin now limit to the same point, as the limiting sphere
  is strictly convex.
-/

lemma band_of_shoulder {R : ℝ} (h : R ∈ Icc rim stop)
    (hn : R ∉ Icc rim 0.16 ∪ Icc 0.18 stop) : R ∈ coreBand :=
  ⟨le_of_not_ge (fun a => hn (Or.inl ⟨h.1, a⟩)), le_of_not_ge (fun a => hn (Or.inr ⟨a, h.2⟩))⟩

def deviation (x : V 3) := |rad x - 0.17|

lemma cont_dev : Continuous deviation := (continuous_rad.sub continuous_const).abs

lemma radius_extr {S : Set (V 3)} (h : IsMaxOn deviation S x) : IsExtrOn rad S x := by
  rcases le_total 0 (rad x - 0.17) with e | e
  · right; intro y hy
    change rad y ≤ rad x
    have a : deviation y ≤ deviation x := h hy
    unfold deviation at a
    rw [abs_of_nonneg e] at a
    linarith [le_abs_self (rad y - 0.17)]
  · left; intro y hy
    change rad x ≤ rad y
    have a : deviation y ≤ deviation x := h hy
    unfold deviation at a
    rw [abs_of_nonpos e] at a
    linarith [neg_le_abs (rad y - 0.17)]

lemma support_eq {y : V 3} (e : rad x = rad y) (h : angle x ⬝ᵥ x ≤ angle x ⬝ᵥ y) :
    x = y := by
  have d := mul_le_mul_of_nonneg_left h (rad_nonneg x)
  simp only [← smul_eq_mul, ← smul_dotProduct, rad_smul_angle] at d
  have q : rad (x - y)^2 ≤ 0 := by
    rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm y x,
      ← rad_sq y, ← e, rad_sq]
    linarith
  exact sub_eq_zero.mp (rad_eq_zero.mp (sq_eq_zero_iff.mp (q.antisymm (sq_nonneg _))))

lemma model_cd (book : Book γ H δ true f) (C : ℝ) {p : ℝ × ℝ × ℝ} {z : V 4}
    (valid : p.2.1 ∈ Curv) (hz : sp z ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (f q.1.1 q.1.2.1).metric C 1 q.1.2.2 q.2) (p, z) := by
  have hc : ContDiffAt ℝ ∞ (fun a => (f a.1 a.2.1).c) p := by
    simp only [book.c]
    exact contDiffAt_snd.fst
  have cp : 0 < (f p.1 p.2.1).c := by rw [book.c]; exact curv_pos valid
  let proj (q : (ℝ × ℝ × ℝ) × V 3) := (q.1.1, q.1.2.1, q.2)
  have hd : ContDiff ℝ ∞ proj :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)
  exact Neck.cd_metric (E := ℝ × ℝ × ℝ) (x := p) (z := z) (k := ∞)
      (n₀ := fun a => f a.1 a.2.1) (C₀ := fun _ => C) (s₀ := fun _ => 1)
      (w₀ := fun a => a.2.2) hc cp contDiffAt_const
      contDiffAt_const contDiffAt_snd.snd hz
      ((book.k_cd p.1 p.2.1 valid _ (rad_angle (sp z))).comp (f := proj) (p, angle (sp z)) hd.contDiffAt)
      ((book.F_cd p.1 p.2.1 valid _ (rad_angle (sp z))).comp (f := proj) (p, angle (sp z)) hd.contDiffAt)
      ((book.B_cd p.1 p.2.1 valid _ (rad_angle (sp z))).comp (f := proj) (p, angle (sp z)) hd.contDiffAt)

/-- Approach the threshold with a fixed book and scale. Capital
letters G (station metric), R (page index), E (bias margin), T
(tolerance), K (curvature parameter) denote hyperobjects. -/
structure Close (γ H δ : ℝ) (f : ℝ → ℝ → Neck) (C : ℝ)
    (G : Hy Met) (R : Hy unitInterval) (r : unitInterval) (E T K : Hy ℝ) (c : ℝ) : Prop where
  book : Book γ H δ true f
  twin : TwinPages f
  scale : 0 < C
  index : Near (𝓝 r) R
  small : Near (𝓝 0) E
  tol : Near (𝓝 0) T
  curv : Near (𝓝 c) K
  valid : c ∈ Curv
  heard : Ev (Heard f C T (twinPage R) K 1 (bias E) G)

namespace Close

variable {G : Hy Met} {R : Hy unitInterval} {E T K : Hy ℝ} {X : Hy (V 3)}
  (v : Close γ H δ f C G R r E T K c)
include v

lemma model (hx : Near (𝓝 x) X) (hn : x ≠ 0) :
    Near (𝓝 ((f (twinPage r) c).metric C 1 (bias 0) (tx 0 x)))
      ((f (twinPage R) K).metric C 1 (bias E) (tx 0 X)) := by
  let p := (twinPage r, c, bias 0)
  have hz : Near (𝓝 (tx 0 x)) (tx 0 X) :=
    ((Near.const 0).prodMk hx).map_nhds (txCLE 3).continuous.continuousAt
  have hp : Near (𝓝 p) (twinPage R, K, bias E) :=
    (v.index.map_nhds continuous_twinPage.continuousAt).prodMk
      (v.curv.prodMk ((Near.const _).sub v.small))
  have hm := model_cd (p := p) (z := tx 0 x) v.book C v.valid (by rwa [sp_tx])
  exact (hp.prodMk hz).map_nhds (f := fun q => (f q.1.1 q.1.2.1).metric C 1 q.1.2.2 q.2)
    hm.continuousAt

lemma force {ξ : Hy (V 3)} (hx : Near (𝓝 x) X) (hn : x ≠ 0)
    (hξ : Near (𝓝 (angle x)) ξ)
    (band : Ev (rad X ∈ coreBand)) (k : Ev (¬ SpacelikeKer (G (tx 0 X)) (tx 0 ξ))) :
    rad x = 0.17 ∧ Color r x := by
  apply threshold v.book v.twin v.scale v.valid hn
  intro h
  let N : Hy (Mat 4 4) := (f (twinPage R) K).metric C 1 (bias E) (tx 0 X)
  have ex : Ev (∃ M, FrameOf G X M ∧ dist M N ≤ T) := by
    filter_upwards [v.heard, band] with _ g b using g.compare _ b
  obtain ⟨M, m⟩ := ev_exists.mp ex
  have t : Near (𝓝 0) (dist N M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds v.tol.tendsto
      (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [m] with _ fresh
    rw [dist_comm]
    exact fresh.2
  have tz : Near (𝓝 (tx 0 (angle x))) (tx 0 ξ) :=
    ((Near.const 0).prodMk hξ).map_nhds (txCLE 3).continuous.continuousAt
  have ker : Ev (SpacelikeKer M (tx 0 ξ)) :=
    (((v.model hx hn).trans_dist t).prodMk tz).ev h.eventually
  apply ev_not.mp k
  filter_upwards [m, ker] with _ f s using f.1.slice _ s

variable [TubeAPI]

lemma maximize (hx : Near (𝓝 x) X) (m : Ev (X ∈ basin G)) {φ : V 3 → ℝ}
    (hc : Continuous φ) :
    ∃ (Y : Hy (V 3)) (y : V 3), Near (𝓝 y) Y ∧ Ev (Y ∈ basin G) ∧ y ≠ 0 ∧
      Ev (IsMaxOn φ (basin G) Y) ∧ φ x ≤ φ y := by
  have ex : Ev (∃ z ∈ basin G, IsMaxOn φ (basin G) z) := by
    filter_upwards [v.heard, m] with _ h a using
      (compact_basin h.setup).exists_isMaxOn ⟨_, a⟩ hc.continuousOn
  obtain ⟨Y, hY⟩ := ev_exists.mp ex
  have b : Ev (Y ∈ annulus) := hY.mono fun q => basin_sub _ q.1
  obtain ⟨y, my, ty⟩ := isCompact_annulus.exists_near b
  have n := rad_pos_iff.mp (lt_of_lt_of_le (by norm_num [rim]) my.1)
  refine ⟨Y, y, ty, hY.mono (fun q => q.1), n, hY.mono (fun q => q.2),
    (hx.map_nhds hc.continuousAt).le (ty.map_nhds hc.continuousAt) ?_⟩
  filter_upwards [hY, m] with _ q a using q.2 a

variable [Lor.PathTheory]

lemma narrow (hx : Near (𝓝 x) X) (m : Ev (X ∈ basin G)) : rad x = 0.17 := by
  obtain ⟨Y, y, ty, mem, ny, hi, le⟩ := v.maximize hx m cont_dev
  have e : Ev (rad Y ∈ coreBand ∧ ¬SpacelikeKer (G (tx 0 Y)) (tx 0 (angle Y))) := by
    filter_upwards [v.heard, mem, hi] with _ g b h
    obtain ⟨no, k⟩ := resistance g.setup g.steady b (radius_extr h)
    exact ⟨band_of_shoulder (basin_sub _ b) (fun a => no (g.shoulder _ a)), k⟩
  have q := v.force ty ny (ty.map_nhds (contDiffAt_angle (k := 0) ny).continuousAt)
    (e.mono fun a => a.1) (e.mono fun a => a.2)
  simpa [deviation, q.1, sub_eq_zero] using le

lemma painted (hx : Near (𝓝 x) X) (m : Ev (X ∈ basin G)) : Ev (Color R X) := by
  have cont : Continuous (angle x ⬝ᵥ ·) := (dotProductB (angle x)).continuous
  obtain ⟨Y, y, ty, mem, ny, hi, le⟩ := v.maximize hx m cont
  have radx := v.narrow hx m
  obtain rfl := support_eq (radx.trans (v.narrow ty mem).symm) le
  have band : Ev (rad Y ∈ coreBand) := by
    apply (ty.map_nhds continuous_rad.continuousAt).mem
    rw [radx]
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  have k : Ev (¬SpacelikeKer (G (tx 0 Y)) (tx 0 (angle x))) := by
    filter_upwards [v.heard, mem, hi] with _ g b h using support g.setup g.steady b _ h
  exact color_near v.index hx (v.force ty ny (.const _) band k).2

end Close

def Forcing (f : ℝ → ℝ → Neck) (C ε τ : ℝ) :=
  ∀ r g, Hear f C τ (twinPage r) 1 (bias ε) g → ∀ x ∈ basin g, Color r x

lemma forcing [TubeAPI] [Lor.PathTheory] (b : Book γ H δ true f) (tw : TwinPages f)
    (hC : 0 < C) : ∀ᶠ τ in 𝓝[>] 0, Forcing f C (τ + τ) τ := by
  refine eventually_iff_near.mpr fun T ht => ev_forall.mpr fun R => ev_forall.mpr fun G =>
    ev_imp.mpr fun h => ev_forall.mpr fun X => ev_imp.mpr fun m => ?_
  obtain ⟨K, hK⟩ := ev_exists.mp h
  have k : Ev (K ∈ Curv) := hK.mono fun g => g.curv
  have mx : Ev (X ∈ annulus) := m.mono fun p => basin_sub _ p
  obtain ⟨x, -, tx⟩ := isCompact_annulus.exists_near mx
  obtain ⟨c, hc, tc⟩ := isCompact_Icc.exists_near k
  obtain ⟨r, hr⟩ := exists_near_of_compactSpace R
  have e := ht.of_within.add ht.of_within
  rw [add_zero] at e
  have v : Close γ H δ f C G R r (T+T) T K c :=
    ⟨b, tw, hC, hr, e, ht.of_within, tc, hc, hK⟩
  exact v.painted tx m

/-! ## From depth to finite tests -/

lemma tests [TubeAPI] (stations : unitInterval → Met)
    (setup : ∀ r, Geometry.Setup (stations r) rim stop)
    (cont : ∀ (R : Hy unitInterval) r, Near (𝓝 r) R →
      TendstoLocallyUniformlyOn (fun i => stations (@R i)) (stations r) uf (shell rim stop))
    (color : ∀ r, ∀ x ∈ basin (stations r), Color r x) :
    ∃ D : ℝ, 0 < D ∧ ∀ r, Cal.TwinTest (stations r) r D := by
  suffices h : ∀ᶠ D in atTop, ∀ r x, Straddle (stations r) (tx 0 x) D → Color r x by
    obtain ⟨D, force, pos⟩ := (h.and (eventually_gt_atTop 0)).exists
    refine ⟨D, pos, ?_⟩
    intro r x y z a b c l k
    apply force r (sp y)
    rw [show tx 0 (sp y) = y from b ▸ tx_sp y]
    exact ⟨x, z, a.le, c.ge, l, k⟩
  refine eventually_iff_near.mpr fun D hd => ev_forall.mpr fun R => ev_forall.mpr fun X =>
    ev_imp.mpr fun h => ?_
  obtain ⟨r, hr⟩ := exists_near_of_compactSpace R
  have m : Ev (X ∈ annulus) := h.mono fun s => by simpa only [sp_tx] using s.mem
  obtain ⟨x, -, hx⟩ := isCompact_annulus.exists_near m
  have deep : x ∈ basin (stations r) :=
    deep_limit (setup r) (.of_forall (setup _)) (cont _ r hr) hd hx h
  exact color_near hr hx (color r x deep)

/-! ## Playing the excursion -/

def ramp (t : unitInterval) : ℝ := min (2*t) 1
def level (t : unitInterval) : ℝ := max 0 (2*t - 1)

/-- First set the page and bias, at zero strength. Then
raise to full strength. -/
def route (d ε : ℝ) (u : unitInterval × unitInterval) : ℝ × ℝ × ℝ :=
  ((1 - ramp u.2) * d + ramp u.2 * twinPage u.1, level u.2, ramp u.2 * bias ε)

lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop

lemma route_cont (d ε : ℝ) : Continuous (route d ε) := by
  have h := continuous_twinPage
  have m := ramp_cont
  unfold route level
  fun_prop

lemma start (d ε : ℝ) (r : unitInterval) :
    route d ε (r, 0) = (d, 0, 0) := by
  norm_num [route, level, ramp]

lemma finish (d ε : ℝ) (r : unitInterval) :
    route d ε (r, 1) = (twinPage r, 1, bias ε) := by
  norm_num [route, level, ramp]

lemma route_mem (he : ε ∈ Ioc 0 0.1) (hd : |d| ≤ 1/2) (u) :
    route d ε u ∈ panel := by
  obtain ⟨r, t⟩ := u
  obtain ⟨lo, hi⟩ := t.property
  have p : 0 ≤ ramp t := le_min (by linarith) zero_le_one
  have q : 0 ≤ 1 - ramp t := sub_nonneg.mpr (min_le_right ..)
  exact ⟨convex_Icc _ _ (abs_le.mp hd) (abs_le.mp (twinPage_mem r)) q p (sub_add_cancel ..),
    ⟨le_max_left .., max_le zero_le_one (by linarith)⟩,
    abs_le.mp (show |ramp t * bias ε| ≤ 0.8 from by
      rw [abs_mul, abs_of_nonneg p]
      refine (mul_le_of_le_one_left (abs_nonneg _) (sub_nonneg.mp q)).trans ?_
      rw [bias, abs_le]; constructor <;> linarith [he.1, he.2])⟩

/-- A pilot can be chosen continuously along each excursion; no
continuity between different excursions is needed. -/
lemma guide (b : Book γ H δ true f) (tw : TwinPages f)
    (he : ε ∈ Ioc 0 0.1) (ht : τ < ε)
    (station : unitInterval → Met)
    (listen : ∀ t, let q := route d ε (r, t); Hear f C τ q.1 q.2.1 q.2.2 (station t)) :
    ∃ y : unitInterval → V 3, Continuous y ∧ y 0 = center ∧
      ∀ t, Vertical (station t) (y t) := by
  obtain ⟨θ, hθ, pilot⟩ := tw.pilot r
  let len := Real.arccos (Neck.north ⬝ᵥ θ)
  obtain ⟨a, h₀, h₁⟩ := GreatCircle.through (by decide) Neck.rad_north hθ
  let y (t) := (0.17 : ℝ) • a.pos (ramp t * len)
  have s : Continuous (fun _ : unitInterval => (0.17:ℝ)) := continuous_const
  have l : Continuous (fun _ : unitInterval => len) := continuous_const
  refine ⟨y, s.smul
    ((a.contDiff_pos (k := 0)).continuous.comp (ramp_cont.mul l)),
    by simp [center, y, ramp, h₀], fun t => ?_⟩
  have hy : rad (y t) = 0.17 := by unfold y; rw [rad_smul, a.rad_pos]; norm_num
  obtain ⟨c, hh⟩ := listen t
  refine vertical b hh he ht hy ?_
  rcases le_total (2*(t:ℝ)) 1 with h|h
  · exact .inl (max_eq_left (sub_nonpos.mpr h))
  · right
    have p : ramp t = 1 := min_eq_right h
    have ay : angle (y t) = θ := by
      unfold y len
      rw [p, one_mul, h₁, angle_smul (by norm_num), angle_eq hθ]
    simpa [route, p, ay] using pilot c

lemma audition {l e : ℝ} {i : Instrument} {m : Melody} {k : ℕ}
    (hav : m.Available i k J 0 l) (hk : 3 ≤ k) (he : |e| ≤ 1)
    (q) (hq : q ∈ panel) :
    SeedAt 1 k m.seed (dial e l q) ∧
    Hear i.model i.C i.τ q.1 q.2.1 q.2.2 (Cyl.ge (m.g (dial e l q))) := by
  have perf := hav q.1 e (abs_le.mpr hq.1) he
  have p := perf.plays q.2 hq.2
  have equipped := Equipped.of_cd hk p.tuned.gentle.base p.smooth.fst.isCd
  obtain ⟨c, hc, fit⟩ := perf.fits
  obtain ⟨μ, pos, val⟩ := fit.value hq.2
  refine ⟨p.smooth, c, steady_back .e p.smooth.fst.css, equipped.e, p.shoulder, hc, ?_⟩
  intro x core
  have hx : tx 0 x ∈ shell 0.159 0.181 := by
    simp only [shell, mem_ofPred, sp_tx]
    exact Icc_subset_Icc (by norm_num) (by norm_num) core
  obtain ⟨_, ha, h⟩ := val _ hx
  exact ⟨_, frameOf (div_ne_zero (by norm_num) pos.ne') ha _ _, h⟩

lemma excursion [TubeAPI] (b : Book γ H δ true f) (tw : TwinPages f)
    (small : ε ∈ Ioc 0 0.1) (ht : τ < ε) (force : Forcing f C ε τ)
    (hall : Hall) : Instrument.Rich ⟨f, C, τ, hall⟩ J := by
  intro k hk m l d e hav hd he K sub
  let visit := dial e l ∘ route d ε
  let st (u) := Cyl.ge (m.g (visit u))
  have cont : Continuous visit := (continuous_dial e l).comp (route_cont d ε)
  have heard (u) :
      SeedAt 1 k m.seed (visit u) ∧
      Hear f C τ (route d ε u).1 (route d ε u).2.1 (route d ε u).2.2 (st u) :=
    audition hav hk he _ (route_mem small hd u)
  let stations (r) := st (r, 1)
  have heard₁ (r) : Hear f C τ (twinPage r) 1 (bias ε) (stations r) := by
    have h := (heard (r, 1)).2
    rw [finish] at h
    exact h
  have tl (R : Hy unitInterval) (r) (hr : Near (𝓝 r) R) :
      TendstoLocallyUniformlyOn (fun i => stations (@R i)) (stations r) uf (shell rim stop) := by
    have v := (hr.prodMk (Near.const 1)).map_nhds cont.continuousAt
    exact ((heard (r, 1)).1.continuous_e hk v.tendsto).tendstoLocallyUniformlyOn.mono sub_areaE
  obtain ⟨D, pos, h⟩ := tests stations
    (fun r => (heard₁ r).elim fun _ a => a.setup) tl
    (fun r => force r _ (heard₁ r))
  exact ⟨D, pos, visit, cont,
    fun r => congrArg (dial e l) (start d ε r),
    fun u => sub ⟨_, route_mem small hd u, rfl⟩, h,
    fun r => guide (d := d) (r := r) b tw small ht (fun t => st (r, t)) (fun t => (heard _).2)⟩

public theorem rich [TubeAPI] [Lor.PathTheory] {creased : Bool}
    (b : Book γ H δ creased f) (tw : creased = true → TwinPages f)
    (hC : 0 < C) (hall : Hall) :
    ∀ᶠ τ in 𝓝[>] 0, creased = true → Instrument.Rich ⟨f, C, τ, hall⟩ J := by
  cases creased
  · simp
  · filter_upwards [forcing b (tw rfl) hC, Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 0.05)]
      with τ h s _
    exact excursion b (tw rfl) (by constructor <;> linarith [s.1, s.2])
      (by linarith [s.1]) h hall

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.Encore
