module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSignatureTopology
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManFilterTools
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Box
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record.Lens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WorldFlashAPI

/-!
# Geometry of a collar box

For ADn through ADp. We describe the pasts and optical fronts, robustly
for metrics in a class, and show the special behavior at the horizon
needed here.

* Elementary geometry of the triangle.
* In a ready box: optical functions and causal paths; the characteristic rays;
  horizon foot and tag rigidity.
* Stability of actual pasts; compact relation of possible causal links;
  the usable part of a box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Topology Bichar
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-!
## Elementary geometry of a collar box

Auxiliary results on sizes and bounds, triangle density, graph and masks.
-/

section

variable {k : ℕ∞ω} {p q : V 4} {x : V 3} {R t : ℝ}

lemma radius_pos : 0 < radius := by unfold radius; norm_num

lemma contDiff_rho : ContDiff ℝ k rho :=
  contDiff_const.sub (contDiff_id.dotProduct contDiff_id)

lemma continuous_rho : Continuous rho :=
  (contDiff_rho (k := 0)).continuous

lemma diff_rho : Differentiable ℝ rho :=
  contDiff_rho.differentiable one_ne_zero

lemma grad_rho (x : V 3) : grad rho x = (-2 : ℝ) • x := by
  funext i
  have d : DifferentiableAt ℝ id x := differentiableAt_id
  change pd i (fun y => radius^2 - id y ⬝ᵥ id y) x = _
  rw [pd_fun_sub (differentiableAt_const _) (d.dotProduct d), pd_const, pd_dotProduct d d,
    pd_id, single_one_dotProduct, dotProduct_single_one, id_eq, Pi.smul_apply, smul_eq_mul]
  ring

lemma grad_rho_ne (hx : rho x < radius^2) : grad rho x ≠ 0 := by
  rw [grad_rho]
  refine smul_ne_zero (by norm_num) ?_
  rintro rfl
  simp only [rho, zero_dotProduct, sub_zero, lt_self_iff_false] at hx

private lemma vec_norm {r : ℝ} (hr : 0 ≤ r) (hx : x ⬝ᵥ x ≤ r^2) : ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).mpr fun i => ?_
  rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) hr, sq_abs, sq]
  exact le_trans (Finset.single_le_sum (f := fun j => x j * x j)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)) hx

lemma norm_of_rho_nonneg (hx : 0 ≤ rho x) : ‖x‖ ≤ radius :=
  vec_norm radius_pos.le (sub_nonneg.mp hx)

lemma compact_rho_upper (t : ℝ) : IsCompact {x | t ≤ rho x} := by
  refine (isCompact_closedBall (0 : V 3) (Real.sqrt (radius^2 - t))).of_isClosed_subset
    (isClosed_le continuous_const continuous_rho) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact vec_norm (Real.sqrt_nonneg _)
    (le_trans (le_sub_comm.mp hx) (by
      rcases le_total 0 (radius^2 - t) with h | h
      · exact (Real.sq_sqrt h).symm.le
      · exact h.trans (sq_nonneg _)))

lemma depth_tx (t : ℝ) (x : V 3) : depth (tx t x) = rho x := by rw [depth, sp_tx]

lemma contDiff_depth : ContDiff ℝ k depth :=
  contDiff_rho.comp contDiff_sp

lemma continuous_depth : Continuous depth :=
  (contDiff_depth (k := 0)).continuous

lemma diff_depth : Differentiable ℝ depth :=
  contDiff_depth.differentiable one_ne_zero

lemma grad_depth (p : V 4) : grad depth p = tx 0 (grad rho (sp p)) := by
  funext i
  change pd i (rho ∘ sp) p = _
  rw [pd_comp (diff_rho _) (differentiable_sp _), pd_sp]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [sp_single_zero, map_zero, tx_zero]
  · rw [sp_single_succ, tx_succ]; rfl

lemma grad_depth_ne (h : depth p < radius^2) : grad depth p ≠ 0 := by
  intro eq
  rw [grad_depth] at eq
  exact grad_rho_ne h ((sp_tx ..).symm.trans (congrArg sp eq))

lemma isClosed_half : IsClosed half :=
  isClosed_le continuous_const continuous_depth

lemma open_band : IsOpen (band R) :=
  (isOpen_lt (continuous_apply _).abs continuous_const).inter
    (isOpen_lt continuous_depth.abs continuous_const)

lemma band_sub : band R ⊆ closedBand R :=
  fun _ h => ⟨h.1.le, h.2.le⟩

private lemma compact_of_bounds {S : Set (V 4)} (R t : ℝ) (hc : IsClosed S)
    (h : ∀ p ∈ S, |p 0| ≤ R ∧ t ≤ depth p) : IsCompact S := by
  have i : IsCompact (Icc (-R) R) := isCompact_Icc
  refine ((i.prod (compact_rho_upper t)).image (txCLE 3).continuous).of_isClosed_subset hc ?_
  intro p hp
  exact ⟨(p 0, sp p), ⟨abs_le.mp (h p hp).1, (h p hp).2⟩, tx_sp p⟩

lemma compact_closedBand (R : ℝ) : IsCompact (closedBand R) :=
  compact_of_bounds R (-R)
    ((isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_le continuous_depth.abs continuous_const))
    fun _ hp => ⟨hp.1, (abs_le.mp hp.2).1⟩

namespace Box

variable {B : Box}

lemma beta_tx (B : Box) (t : ℝ) (x : V 3) :
    B.beta (tx t x) = t + B.ell * rho x := by rw [beta, tx_zero, depth_tx]

lemma gap_tx (B : Box) (t : ℝ) (x : V 3) :
    B.gap (tx t x) = t + B.A x := by rw [gap, tx_zero, sp_tx]

lemma contDiff_beta (B : Box) : ContDiff ℝ k B.beta :=
  (contDiff_apply ℝ ℝ _).add (contDiff_const.mul contDiff_depth)

lemma continuous_beta (B : Box) : Continuous B.beta :=
  (B.contDiff_beta (k := 0)).continuous

lemma diff_beta (B : Box) : Differentiable ℝ B.beta :=
  B.contDiff_beta.differentiable one_ne_zero

lemma continuous_height (B : Box) : Continuous B.height :=
  (continuous_apply _).abs.add (continuous_const.mul continuous_depth)

lemma closed_both (B : Box) (t : ℝ) : IsClosed (B.Both t) :=
  isClosed_half.inter (isClosed_le B.continuous_height continuous_const)

lemma closed_K (B : Box) : IsClosed B.K :=
  (isClosed_le continuous_const (continuous_apply _)).inter
    (isClosed_half.inter (isClosed_le B.continuous_beta continuous_const))

lemma mem_K_tx :
    tx t x ∈ B.K ↔ 0 ≤ t ∧ 0 ≤ rho x ∧ t + B.ell * rho x ≤ B.T := by
  simp only [K, mem_ofPred, tx_zero, depth_tx, beta_tx]

lemma K_vertical (hp : p ∈ B.K) (ht : t ∈ Icc 0 (p 0)) :
    tx t (sp p) ∈ B.K :=
  mem_K_tx.mpr ⟨ht.1, hp.2.1, (add_le_add_left ht.2 _).trans hp.2.2⟩

lemma mem_both_of_K (hp : p ∈ B.K) : p ∈ B.Both B.T := by
  refine ⟨hp.2.1, ?_⟩
  rw [height, abs_of_nonneg hp.1]; exact hp.2.2

namespace Sized

lemma both_time (h : B.Sized) (hp : p ∈ B.Both t) : |p 0| ≤ t :=
  (le_add_of_nonneg_right (mul_nonneg h.ell_pos.le hp.1)).trans hp.2

lemma both_depth (h : B.Sized) (hp : p ∈ B.Both t) : depth p ≤ t / B.ell :=
  (le_div_iff₀' h.ell_pos).mpr ((le_add_of_nonneg_left (abs_nonneg _)).trans hp.2)

lemma K_time (h : B.Sized) (hp : p ∈ B.K) : p 0 ≤ B.T :=
  (le_abs_self _).trans (h.both_time (mem_both_of_K hp))

lemma K_depth (h : B.Sized) (hp : p ∈ B.K) : depth p ≤ B.Z :=
  h.both_depth (mem_both_of_K hp)

lemma Z_pos (h : B.Sized) : 0 < B.Z := div_pos h.T_pos h.ell_pos

lemma T_small (h : B.Sized) : 4 * B.T < B.R := by
  linarith only [h.room, h.Z_pos]

lemma Z_small (h : B.Sized) : 4 * B.Z < B.R := by
  linarith only [h.room, h.T_pos]

lemma both_band (h : B.Sized) (ht : t ≤ 4 * B.T) : B.Both t ⊆ band B.R := by
  intro p hp
  refine ⟨((h.both_time hp).trans ht).trans_lt h.T_small, ?_⟩
  rw [abs_of_nonneg hp.1]
  have d := div_le_div_of_nonneg_right ht h.ell_pos.le
  rw [mul_div_assoc] at d
  exact ((h.both_depth hp).trans d).trans_lt h.Z_small

lemma K_band (h : B.Sized) : B.K ⊆ band B.R :=
  fun _ hp => h.both_band (by linarith only [h.T_pos]) (mem_both_of_K hp)

lemma compact_both (h : B.Sized) (t : ℝ) : IsCompact (B.Both t) :=
  compact_of_bounds t 0 (B.closed_both t) fun _ hp => ⟨h.both_time hp, hp.1⟩

lemma compact_K (h : B.Sized) : IsCompact B.K :=
  (h.compact_both B.T).of_isClosed_subset B.closed_K fun _ hp => mem_both_of_K hp

lemma bottom_iff (h : B.Sized) : tx 0 x ∈ B.K ↔ rho x ∈ Icc 0 B.Z := by
  rw [mem_K_tx, zero_add, and_iff_right le_rfl, ← le_div_iff₀' h.ell_pos]; rfl

end Sized

lemma frequently_lt {n : ℕ} {f : V n → ℝ} {x : V n} (h : grad f x ≠ 0) :
    ∃ᶠ y in 𝓝 x, f y < f x := by
  intro hn
  have m : IsLocalMin f x := hn.mono fun _ hi => le_of_not_gt hi
  refine h (funext fun i => ?_)
  rw [grad, pd, m.fderiv_eq_zero]; rfl

lemma frequently_gt {n : ℕ} {f : V n → ℝ} {x : V n} (h : grad f x ≠ 0) :
    ∃ᶠ y in 𝓝 x, f x < f y := by
  intro hn
  have m : IsLocalMax f x := hn.mono fun _ hi => le_of_not_gt hi
  refine h (funext fun i => ?_)
  rw [grad, pd, m.fderiv_eq_zero]; rfl

/-- Density for spatial slabs. -/
lemma closure_slab {a b : ℝ} (ab : a < b) (hb : b < radius^2) (hx : rho x ∈ Icc a b) :
    x ∈ closure (rho ⁻¹' Ioo a b) := by
  have g := grad_rho_ne (hx.2.trans_lt hb)
  rcases hx.1.eq_or_lt with e|l
  · subst a
    exact mem_closure_iff_frequently.mpr ((frequently_gt g).and_eventually
      (continuous_rho.continuousAt.eventually (gt_mem_nhds ab)))
  rcases hx.2.eq_or_lt with e|u
  · subst b
    exact mem_closure_iff_frequently.mpr (((frequently_lt g).and_eventually
      (continuous_rho.continuousAt.eventually (lt_mem_nhds l))).mono fun _ h => ⟨h.2, h.1⟩)
  exact subset_closure ⟨l, u⟩

def strict (B : Box) : Set (V 4) :=
  {p | 0 < p 0 ∧ 0 < depth p ∧ B.beta p < B.T}

lemma open_strict (B : Box) : IsOpen B.strict :=
  (isOpen_lt continuous_const (continuous_apply _)).inter
    ((isOpen_lt continuous_const continuous_depth).inter
      (isOpen_lt B.continuous_beta continuous_const))

lemma strict_sub (B : Box) : B.strict ⊆ B.K :=
  fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩

lemma Sized.strict_dense (h : B.Sized) : B.K ⊆ closure B.strict := by
  intro p hp
  let d := fun x => B.T - B.ell * rho x
  have top : p 0 ≤ d (sp p) := le_sub_iff_add_le.mpr hp.2.2
  obtain ⟨t, tI, eq⟩ : ∃ t ∈ Icc (0 : ℝ) 1, t * d (sp p) = p 0 := by
    rcases (hp.1.trans top).eq_or_lt with z|pos
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, (zero_mul _).trans
        (hp.1.antisymm (top.trans z.ge))⟩
    · exact ⟨_, ⟨div_nonneg hp.1 pos.le, (div_le_one pos).mpr top⟩,
        div_mul_cancel₀ _ pos.ne'⟩
  have c : (t, sp p) ∈ closure (Ioo 0 1 ×ˢ (rho ⁻¹' Ioo 0 B.Z)) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
    exact ⟨tI, closure_slab h.Z_pos (by linarith only [h.narrow, h.R_pos, h.Z_small])
      ⟨hp.2.1, h.K_depth hp⟩⟩
  let f : ℝ × V 3 → V 4 := fun v => tx (v.1 * d v.2) v.2
  have cf : Continuous f :=
    (continuous_fst.mul (continuous_const.sub
      (continuous_const.mul (continuous_rho.comp continuous_snd)))).tx continuous_snd
  have fp : f (t, sp p) = p := by change tx (_ * _) _ = _; rw [eq, tx_sp]
  rw [← fp]
  refine closure_mono ?_ (mem_closure_image cf.continuousAt c)
  rintro _ ⟨⟨s, y⟩, hsy, rfl⟩
  have dp : 0 < d y :=
    sub_pos.mpr ((lt_div_iff₀' h.ell_pos).mp hsy.2.2)
  change tx (s * d y) y ∈ B.strict
  rw [strict, mem_ofPred, tx_zero, depth_tx, beta_tx]
  exact ⟨mul_pos hsy.1.1 dp, hsy.2.1, lt_sub_iff_add_lt.mp (mul_lt_of_lt_one_left dp hsy.1.2)⟩

namespace Layout

lemma cd_gap (h : B.Layout) (hp : p ∈ band B.R) :
    ContDiffAt ℝ 3 B.gap p :=
  (contDiff_apply ℝ ℝ _).contDiffAt.add
    ((h.graph_cd _ hp.2).comp p contDiff_sp.contDiffAt)

lemma cont_gap (h : B.Layout) (hp : p ∈ B.K) :
    ContinuousAt B.gap p :=
  (h.cd_gap (h.K_band hp)).continuousAt

lemma compact_gap (h : B.Layout) {S : Set ℝ} (hs : IsClosed S) :
    IsCompact (B.K ∩ B.gap ⁻¹' S) := by
  have c : ContinuousOn B.gap B.K := fun _ hp => (h.cont_gap hp).continuousWithinAt
  exact h.compact_K.of_isClosed_subset
    (c.preimage_isClosed_of_isClosed B.closed_K hs) inter_subset_left

lemma compact_H (h : B.Layout) : IsCompact B.H :=
  h.compact_gap (S := {0}) isClosed_singleton

lemma beta_lt (h : B.Layout) (hp : p ∈ B.K) (hg : B.gap p ≤ 0) :
    B.beta p < B.T :=
  hp.2.2.lt_of_ne fun e => (h.edge p hp e).not_ge hg

lemma wall_neg (h : B.Layout) (hx : rho x = 0) : B.A x < 0 := by
  linarith only [(h.cut x hx).1, h.T_pos]

lemma top_pos (h : B.Layout) (hx : rho x = B.Z) : 0 < B.A x := by
  have e : B.beta (tx 0 x) = B.T := by
    rw [beta_tx, hx, zero_add, Z, mul_div_cancel₀ _ h.ell_pos.ne']
  have k : tx 0 x ∈ B.K := h.bottom_iff.mpr (by rw [hx]; exact ⟨h.Z_pos.le, le_rfl⟩)
  simpa only [gap_tx, zero_add] using h.edge _ k e

lemma pre_dense (h : B.Layout) (hp : p ∈ B.K) (hg : B.gap p ≤ 0) :
    p ∈ closure {q ∈ B.K | B.gap q < 0} := by
  rcases hg.lt_or_eq with l|g
  · exact subset_closure ⟨hp, l⟩
  rw [gap] at g
  rcases hp.1.lt_or_eq with t|t
  · have c : Continuous (fun s => tx s (sp p)) :=
      continuous_id.tx continuous_const
    have tp : p 0 ∈ closure (Ioo 0 (p 0)) := by rw [closure_Ioo t.ne]; exact ⟨t.le, le_rfl⟩
    rw [← tx_sp p]
    have i := mem_closure_image c.continuousAt tp
    refine closure_mono ?_ i
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨K_vertical hp ⟨hs.1.le, hs.2.le⟩, by rw [gap_tx, ←g]; gcongr; exact hs.2⟩
  rw [←t, zero_add] at g
  have l : 0 < rho (sp p) := hp.2.1.lt_of_ne fun e => (h.wall_neg e.symm).ne g
  have u : rho (sp p) < B.Z := (h.K_depth hp).lt_of_ne fun e => (h.top_pos e).ne' g
  have c : sp p ∈ closure {x | B.A x < 0 ∧ rho x ∈ Ioo 0 B.Z} := by
    have oftn := frequently_lt (h.graph_ne _ (h.K_band hp).2)
    rw [g] at oftn
    exact mem_closure_iff_frequently.mpr (oftn.and_eventually
      (continuous_rho.continuousAt.eventually (Ioo_mem_nhds l u)))
  have c' : Continuous (tx 0 : V 3 → V 4) := continuous_const.tx continuous_id
  rw [← tx_sp p, ←t]
  refine closure_mono ?_ (mem_closure_image c'.continuousAt c)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨h.bottom_iff.mpr ⟨hx.2.1.le, hx.2.2.le⟩, by rw [gap_tx, zero_add]; exact hx.1⟩

lemma strict_pre_dense (h : B.Layout) (hp : p ∈ B.K) (hg : B.gap p ≤ 0) :
    p ∈ closure {q ∈ B.strict | B.gap q < 0} := by
  refine closure_minimal ?_ isClosed_closure (h.pre_dense hp hg)
  intro q hq
  exact mem_closure_iff_frequently.mpr
    ((mem_closure_iff_frequently.mp (h.strict_dense hq.1)).and_eventually
      ((h.cont_gap hq.1).eventually (gt_mem_nhds hq.2)))

end Layout

variable {σ τ : ℝ} {m : V 3 → ℝ}

lemma Mask.nonneg (h : Mask σ m) : 0 ≤ σ :=
  (abs_nonneg _).trans (h.size 0)

lemma Mask.mono (h : Mask σ m) (e : σ ≤ τ) : Mask τ m :=
  ⟨fun x => (h.size x).trans e, fun x y =>
    (h.lip x y).trans (mul_le_mul_of_nonneg_right e dist_nonneg)⟩

lemma Mask.continuous (h : Mask σ m) : Continuous m :=
  (LipschitzWith.of_dist_le_mul (K := ⟨σ, h.nonneg⟩) h.lip).continuous

lemma Mask.shift (h : Mask σ m) (a : ℝ) : Mask (σ + |a|) (fun x => m x - a) := by
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add (h.size x) (abs_neg a).le)
  · rw [sub_eq_add_neg, sub_eq_add_neg, dist_add_right]
    exact (h.mono (le_add_of_nonneg_right (abs_nonneg _))).lip x y

lemma mask_anti {m' : V 3 → ℝ} (h : ∀ x, m x ≤ m' x) :
    B.mask m' ⊆ B.mask m :=
  fun x hx => ⟨hx.1, fun e => (h x).trans (hx.2 e)⟩

lemma Sized.mask_bottom (h : B.Sized) (hx : tx 0 x ∈ B.K) :
    x ∈ B.mask m ↔ m x ≤ B.A x :=
  ⟨fun hm => hm.2 (h.bottom_iff.mp hx).2, fun e => ⟨(h.bottom_iff.mp hx).1, fun _ => e⟩⟩

variable {g : Met} {i j : ℕ}

lemma Fits.mono (h : B.Fits j g) (e : i ≤ j) : B.Fits i g where
  cd p hp := (h.cd p hp).of_le (by exact_mod_cast e)
  symm := h.symm
  close p hp := (jnorm_mono e).trans (h.close p hp)

lemma Agrees.mono (h : B.Agrees j g) (e : i ≤ j) : B.Agrees i g :=
  ⟨h.toFits.mono e, h.eq⟩

lemma Fits.three (h : B.Fits 4 g) : B.Fits 3 g := h.mono (by decide)

lemma Agrees.three (h : B.Agrees 4 g) : B.Agrees 3 g := h.mono (by decide)

lemma Layout.agrees (h : B.Layout) : B.Agrees 4 B.g₀ where
  cd := h.cd
  symm := h.symm
  close p _ := by rw [sub_self, jnorm_zero_fun]; exact h.eps_pos.le
  eq _ _ _ := rfl

lemma Agrees.link (h : B.Agrees 4 g) (hc : (Lor.ofSlice g).Causal B.K p q) :
    (p, q) ∈ B.links :=
  subset_closure ⟨_, h, hc⟩

lemma closed_links (B : Box) : IsClosed B.links := isClosed_closure

end Box

end

/-!
## Optical fronts in a collar

Characteristics, causal monotonicity and behavior at the horizon.
-/

section

namespace Box

structure Ready (B : Box) (g : Met) : Prop extends B.Safe where
  fits : B.Fits 3 g

variable {B : Box} {g : Met} {p q : V 4} {φ : V 4 → ℝ}

lemma Safe.ready (s : B.Safe) (f : B.Fits 3 g) : B.Ready g := ⟨s, f⟩

namespace Ready

lemma angles_band (h : B.Ready g) : ∀ p ∈ band B.R, Angles B.ell g p :=
  h.angles h.fits

lemma angles_K (h : B.Ready g) (hp : p ∈ B.K) : Angles B.ell g p :=
  h.angles_band p (h.K_band hp)

lemma reg_band (h : B.Ready g) : (Lor.ofSlice g).Regular 3 (band B.R) :=
  Lor.regular_ofSlice (fun p hp => (h.angles_band p hp).sliced) open_band
    fun p hp => (h.fits.cd p hp).contDiffWithinAt

lemma good_K (h : B.Ready g) : (Lor.ofSlice g).GoodOn B.K :=
  h.reg_band.toGoodOn.mono h.K_band

lemma time_K (h : B.Ready g) : (Lor.ofSlice g).TemporalOn (fun p : V 4 => p 0) B.K :=
  Lor.temporalOn_ofSlice (fun _ hp => (h.angles_K hp).sliced)

lemma beta_K (h : B.Ready g) : (Lor.ofSlice g).TemporalOn B.beta B.K :=
  fun _ hp => (h.angles_K hp).plus

lemma front_w (h : B.Ready g) : B.Front g (B.w g) := h.front h.fits

end Ready

lemma jac_line (φ : V 4 → ℝ) (p v : V 4) :
    (SmoothBranching.jac (flat 4) line φ p *ᵥ v) 0 = fderiv ℝ φ p v := by
  rw [jac_mulVec]; rfl

lemma temporal_iff {h : Lor (flat 4)} :
    h.TemporalAt φ p ↔ ContDiffAt ℝ 1 φ p ∧ (h.cone p).temporal (grad φ p) := by
  constructor
  · intro ht
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mp ht.cdAt, fun v hv hn => ?_⟩
    rw [grad_dot, ← jac_line]
    exact ht.pos v hv hn
  · rintro ⟨cd, pos⟩
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr cd, fun v hv hn => ?_⟩
    rw [jac_line, ← grad_dot]
    exact pos v hv hn

lemma wave (s : Eikonal.Solution g φ p) : Wav (g p) (grad φ p) :=
  ⟨s.optical_near.self_of_nhds.1, s.optical_near.self_of_nhds.2⟩

lemma slice (s : Eikonal.Solution g φ p) : Sliced (g p) :=
  s.regular.sliced_near.self_of_nhds

lemma weak_time (s : Eikonal.Solution g φ p) : (Lor.ofSlice g).WTimeAt φ p := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr (s.cd.of_le (by decide)), fun v hv => ?_⟩
  rw [jac_line, ← grad_dot]
  exact (wave s).mono (slice s) v hv

lemma dir_time (s : Eikonal.Solution g φ p) : Eikonal.direction g φ p 0 = 1 :=
  inv_mul_cancel₀ (wave s).neg.ne

lemma dir_ne (s : Eikonal.Solution g φ p) : Eikonal.direction g φ p ≠ 0 :=
  fun e => one_ne_zero ((dir_time s).symm.trans (congrFun e 0))

lemma dir_causal (s : Eikonal.Solution g φ p) :
    (Lor.ofSlice g).causal p (Eikonal.direction g φ p) := by
  have h := (slice s).good.mono_iff.mp ((wave s).mono (slice s))
  unfold Eikonal.direction
  dsimp only
  rw [← neg_smul_neg]
  exact h.smul (neg_nonneg.mpr (inv_neg''.mpr (wave s).neg).le)

lemma dir_dot (s : Eikonal.Solution g φ p) :
    grad φ p ⬝ᵥ Eikonal.direction g φ p = 0 := by
  have e : grad φ p ⬝ᵥ (g p)⁻¹ *ᵥ grad φ p = 0 := (wave s).null
  rw [Eikonal.direction]
  rw [dotProduct_smul, e, smul_zero]

lemma Front.le (F : B.Front g φ) (h : (Lor.ofSlice g).Causal B.K p q) :
    φ p ≤ φ q :=
  h.test_le (fun x hx => weak_time (F.sol x hx))

/-- If a C¹ function has positive derivative in the characteristic
direction, it can be augmented locally to a temporal function. -/
private lemma boost (s : Eikonal.Solution g φ p) {f : V 4 → ℝ}
    (cd : ContDiffAt ℝ 1 f p) (pos : 0 < fderiv ℝ f p (Eikonal.direction g φ p)) :
    ∃ N : ℝ, (Lor.ofSlice g).TemporalAt (fun x => f x + N • φ x) p := by
  rw [← grad_dot] at pos
  have neg : bil (g p)⁻¹ (grad f p) (grad φ p) < 0 := by
    rw [Eikonal.direction, dotProduct_smul, smul_eq_mul] at pos
    exact ((mul_pos_iff.mp pos).resolve_left fun P =>
      (inv_neg''.mpr (wave s).neg).not_gt P.1).2
  obtain ⟨N, hN⟩ : ∃ N : ℝ,
      bil (g p)⁻¹ (grad f p) (grad f p) < N * (-2 * bil (g p)⁻¹ (grad f p) (grad φ p)) := by
    simp_rw [← div_lt_iff₀ (mul_pos_of_neg_of_neg (by norm_num : (-2:ℝ)<0) neg)]
    exact exists_gt _
  have c := (s.cd.of_le (by decide : (1:ℕ∞ω) ≤ 2)).const_smul N
  refine ⟨N, temporal_iff.mpr ⟨cd.add c, ?_⟩⟩
  rw [grad_add (cd.differentiableAt one_ne_zero) (c.differentiableAt one_ne_zero),
    grad_const_smul]
  have b : bil (g p)⁻¹ (grad f p + N • grad φ p) (grad f p + N • grad φ p) < 0 := by
    rw [bil_add_self (slice s).isSymm.inv, bil_smul_smul, (wave s).null, bil_smul_right]
    linarith only [hN]
  refine ((slice s).good.temporal_or_neg b).resolve_right fun alt => ?_
  have bad := alt _ (dir_causal s) (dir_ne s)
  rw [neg_dotProduct, neg_pos, add_dotProduct, smul_dotProduct, dir_dot s, smul_zero,
    add_zero] at bad
  exact pos.not_gt bad

lemma Front.le_of_eq [Lor.PathTheory] (F : B.Front g φ) (r : B.Ready g)
    {f : V 4 → ℝ} (cd : ∀ x ∈ B.K, ContDiffAt ℝ 1 f x)
    (pos : ∀ x ∈ B.K, 0 < fderiv ℝ f x (Eikonal.direction g φ x))
    (h : (Lor.ofSlice g).Causal B.K p q) (eq : φ p = φ q) :
    f p ≤ f q := by
  have both := h.of_local (fun a b => φ a ≤ φ b ∧ (φ a = φ b → f a ≤ f b))
  refine (both ?_ ?_).2 eq
  · rintro a b c ⟨l, u⟩ ⟨m, v⟩
    exact ⟨l.trans m, fun e =>
      (u (l.antisymm (m.trans e.ge))).trans (v (m.antisymm (e.ge.trans l)))⟩
  · intro x hx
    obtain ⟨N, t⟩ := boost (F.sol _ hx) (cd _ hx) (pos _ hx)
    obtain ⟨V, vx, vt⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (t.eventually r.good_K hx)
    refine ⟨V, vx, fun a b hc => ⟨F.le (hc.mono inter_subset_left), fun e => ?_⟩⟩
    have l : f a + N • φ a ≤ f b + N • φ b :=
      hc.temporal_le (fun _ hu => vt ⟨hu.2, hu.1⟩)
    rwa [e, add_le_add_iff_right] at l

private lemma Front.invariant [Lor.PathTheory] (F : B.Front g φ) (r : B.Ready g)
    {b : V 4 → V 3} (cd : ∀ x ∈ B.K, ContDiffAt ℝ 1 b x)
    (zero : ∀ x ∈ B.K, fderiv ℝ b x (Eikonal.direction g φ x) = 0)
    (h : (Lor.ofSlice g).Causal B.K p q) (eq : φ p = φ q) :
    b p = b q := by
  have test (L : V 3 →L[ℝ] ℝ) : p 0 + L (b p) ≤ q 0 + L (b q) := by
    let t : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    refine F.le_of_eq r (f := fun x => t x + (L ∘ b) x) (fun x hx =>
      t.contDiff.contDiffAt.add (L.contDiff.contDiffAt.comp x (cd x hx))) ?_ h eq
    intro x hx
    have d := (cd x hx).differentiableAt one_ne_zero
    rw [fderiv_fun_add t.differentiableAt (L.differentiableAt.comp x d),
      fderiv_comp _ L.differentiableAt d, L.fderiv, t.fderiv,
      add_apply, ContinuousLinearMap.comp_apply, zero x hx, map_zero,
      add_zero]
    exact zero_lt_one.trans_eq (dir_time (F.sol _ hx)).symm
  funext i
  by_contra ne
  let c := (q 0 - p 0 + 1) / (b p i - b q i)
  have e : c * (b p i - b q i) = _ := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have l : p 0 + c * b p i ≤ q 0 + c * b q i :=
    test (c • ContinuousLinearMap.proj i)
  linarith only [l, e]

/-- The characteristic to p, on the whole interval from the base. -/
structure Beam (B : Box) (g : Met) (φ : V 4 → ℝ) (p : V 4) (γ : ℝ → V 4) : Prop where
  front : B.Front g φ
  end_mem : p ∈ B.K
  here : γ (p 0) = p
  time {t} : t ∈ Icc 0 (p 0) → γ t 0 = t
  mem {t} : t ∈ Icc 0 (p 0) → γ t ∈ B.K
  value {t} : t ∈ Icc 0 (p 0) → φ (γ t) = φ p
  der {t} : t ∈ Icc 0 (p 0) → HasDerivAt γ (Eikonal.direction g φ (γ t)) t

private lemma left_pos {f : ℝ → ℝ} {a d : ℝ} (h : HasDerivAt f d a) (hd : 0 < d) :
    ∀ᶠ t in 𝓝 a, t ≤ a → f t ≤ f a := by
  have hp : ∀ᶠ t in 𝓝[≠] a, 0 < slope f a t :=
    h.tendsto_slope.eventually (lt_mem_nhds hd)
  filter_upwards [eventually_nhdsWithin_iff.mp hp] with t u ht
  rcases ht.eq_or_lt with rfl | l
  · exact le_rfl
  have e := u l.ne
  rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr l), zero_mul, sub_neg] at e
  exact e.le

lemma Front.beam [Eikonal.API] (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) :
    ∃ γ, B.Beam g φ p γ := by
  obtain ⟨γ, reach, all⟩ :=
    Eikonal.API.reach (a := 0) r.compact_K hp F.sol (by
      intro y hy _ _ _ c eq dc
      have d := (diff_depth _).hasFDerivAt.comp_hasDerivAt _ dc
      have b := (B.diff_beta _).hasFDerivAt.comp_hasDerivAt _ dc
      rw [eq, ← grad_dot] at d
      rw [eq, ← jac_line] at b
      have s := F.sol _ hy
      rw [uIcc_of_le hy.1]
      filter_upwards [left_pos d.neg (neg_pos.mpr (F.out y hy)),
        left_pos b ((r.beta_K y hy).pos _ (dir_causal s) (dir_ne s))] with t l u ht time _
      have l' : depth y ≤ depth (c t) := by rw [← eq]; exact neg_le_neg_iff.mp (l ht.2)
      have u' : B.beta (c t) ≤ B.beta y := by rw [← eq]; exact u ht.2
      exact ⟨ht.1.trans time.ge, hy.2.1.trans l', u'.trans hy.2.2⟩)
  have sub : Icc 0 (p 0) ⊆ uIcc 0 (p 0) := Icc_subset_uIcc
  exact ⟨γ, F, hp, reach.here, fun ht => reach.time _ (sub ht),
    fun ht => (all _ (sub ht)).1, fun ht => (all _ (sub ht)).2,
    fun ht => reach.deriv _ (sub ht)⟩

namespace Beam
variable {γ : ℝ → V 4} {t : ℝ} (b : B.Beam g φ p γ)
include b

lemma left : (0 : ℝ) ∈ Icc 0 (p 0) := ⟨le_rfl, b.end_mem.1⟩

lemma right : p 0 ∈ Icc 0 (p 0) := ⟨b.end_mem.1, le_rfl⟩

lemma cont : ContinuousOn γ (Icc 0 (p 0)) :=
  fun _ ht => (b.der ht).continuousAt.continuousWithinAt

lemma depth_anti : StrictAntiOn (depth ∘ γ) (Icc 0 (p 0)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc ..)
    (continuous_depth.comp_continuousOn b.cont) (fun t hi => ?_)
  have ht := interior_subset hi
  rw [((diff_depth _).hasFDerivAt.comp_hasDerivAt _ (b.der ht)).deriv, ← grad_dot]
  exact b.front.out _ (b.mem ht)

lemma depth_pos (ht : t ∈ Ico 0 (p 0)) : 0 < depth (γ t) :=
  (b.mem b.right).2.1.trans_lt (b.depth_anti ⟨ht.1, ht.2.le⟩ b.right ht.2)

lemma past [Lor.PathTheory] (ht : t ∈ Icc 0 (p 0)) : γ t ∈ B.Past g p := by
  have sub : Icc t (p 0) ⊆ Icc 0 (p 0) := Icc_subset_Icc_left ht.1
  change (Lor.ofSlice g).Causal _ _ _
  rw [← b.here]
  refine Lor.Causal.of_deriv ht.2 (fun _ hs => (b.der (sub hs)).differentiableAt)
    (fun _ hs => b.mem (sub hs)) (fun s hs => ?_)
  rw [(b.der (sub hs)).deriv]
  exact dir_causal (b.front.sol _ (b.mem (sub hs)))

lemma reach_of {s : ℝ} (hs : s ∈ Icc 0 (p 0)) (ht : t ∈ Icc 0 (p 0)) :
    Eikonal.Reach g φ s (γ t) γ := by
  have sub : uIcc s (γ t 0) ⊆ Icc 0 (p 0) := by
    rw [b.time ht]
    exact (ordConnected_Icc).uIcc_subset hs ht
  exact ⟨by rw [b.time ht], fun _ hu => b.front.sol _ (b.mem (sub hu)),
    fun _ hu => b.time (sub hu), fun _ hu => b.der (sub hu)⟩

lemma reach : Eikonal.Reach g φ 0 p γ := by
  have h := b.reach_of b.left b.right
  rwa [b.here] at h

variable [Eikonal.API]

lemma back_eq : Eikonal.back g φ 0 p = sp (γ 0) :=
  (Eikonal.API.back_info b.reach .rfl).1

lemma base : tx 0 (Eikonal.back g φ 0 p) = γ 0 := by
  rw [b.back_eq]
  exact (congrArg (fun t => tx t _) (b.time b.left).symm).trans (tx_sp _)

lemma position (ht : t ∈ Icc 0 (p 0)) :
    tx t (Eikonal.position g 0 (φ ∘ tx 0) t (Eikonal.back g φ 0 p)) = γ t := by
  rw [b.back_eq]
  exact (Eikonal.API.back_info b.reach .rfl).2.2.2 _ (Icc_subset_uIcc ht)

/-- A point of no later time with the same foot lies on the ray. -/
lemma on_of_back (r : B.Ready g) (hq : q ∈ B.K) (le : q 0 ≤ p 0)
    (eq : Eikonal.back g φ 0 q = Eikonal.back g φ 0 p) :
    γ (q 0) = q := by
  obtain ⟨_, d⟩ := b.front.beam r hq
  rw [← b.position ⟨hq.1, le⟩, ← eq, d.position d.right, d.here]

end Beam

namespace Front

variable [Eikonal.API]

lemma back_cd (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) :
    ContDiffAt ℝ 1 (Eikonal.back g φ 0) p := by
  obtain ⟨_, b⟩ := F.beam r hp
  exact (Eikonal.API.back_info b.reach .rfl).2.1.cd

lemma back_transport (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) :
    fderiv ℝ (Eikonal.back g φ 0) p (Eikonal.direction g φ p) = 0 := by
  obtain ⟨_, b⟩ := F.beam r hp
  obtain ⟨-, foot, eq, -⟩ := Eikonal.API.back_info b.reach .rfl
  have h := foot.transport
  rwa [Eikonal.direction, grad_congr eq] at h

lemma back_eq_bottom (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) (z : p 0 = 0) :
    tx 0 (Eikonal.back g φ 0 p) = p := by
  obtain ⟨_, b⟩ := F.beam r hp
  rw [b.base, ← z, b.here]

lemma back_inj_wall (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) (hq : q ∈ B.K)
    (wp : depth p = 0) (wq : depth q = 0)
    (eq : Eikonal.back g φ 0 p = Eikonal.back g φ 0 q) : p = q := by
  wlog le : p 0 ≤ q 0 generalizing p q
  · exact (this hq hp wq wp eq.symm (le_of_not_ge le)).symm
  obtain ⟨_, b⟩ := F.beam r hq
  have on := b.on_of_back r hp le eq
  rcases le.eq_or_lt with e|l
  · rw [← on, e, b.here]
  · exact ((b.depth_pos ⟨hp.1, l⟩).ne' (by rw [on, wp])).elim

variable [Lor.PathTheory]

lemma back_past (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) :
    tx 0 (Eikonal.back g φ 0 p) ∈ B.Past g p := by
  obtain ⟨_, b⟩ := F.beam r hp
  rw [b.base]; exact b.past b.left

lemma back_eq (F : B.Front g φ) (r : B.Ready g)
    (h : (Lor.ofSlice g).Causal B.K p q) (eq : φ p = φ q) :
    Eikonal.back g φ 0 p = Eikonal.back g φ 0 q :=
  F.invariant r (fun _ => F.back_cd r) (fun _ => F.back_transport r) h eq

end Front

lemma Beam.on_of_eq [Eikonal.API] [Lor.PathTheory] {γ : ℝ → V 4}
    (b : B.Beam g φ q γ) (r : B.Ready g)
    (h : (Lor.ofSlice g).Causal B.K p q) (eq : φ p = φ q) :
    γ (p 0) = p :=
  b.on_of_back r h.left_mem (h.temporal_le r.time_K) (b.front.back_eq r h eq)

lemma Ready.w_foot [Eikonal.API] (r : B.Ready g) (hp : p ∈ B.K) :
    B.w g p = B.A (B.foot g p) := by
  obtain ⟨_, b⟩ := r.front_w.beam r hp
  have eq : tx 0 (B.foot g p) = _ := b.base
  have bot := r.bottom r.fits (B.foot g p) (by rw [eq]; exact b.mem b.left)
  rwa [eq, b.value b.left] at bot

lemma Ready.foot_past [Eikonal.API] [Lor.PathTheory] (r : B.Ready g) (hp : p ∈ B.K) :
    (Lor.ofSlice g).Causal B.K (tx 0 (B.foot g p)) p :=
  r.front_w.back_past r hp

lemma Front.vertical (F : B.Front g φ) (r : B.Ready g) (hp : p ∈ B.K) :
    StrictMonoOn (fun t => φ (tx t (sp p))) (Icc 0 (p 0)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc ..) (fun t ht => ?_) (fun t hi => ?_)
  · exact (((F.sol _ (K_vertical hp ht)).cd.continuousAt).comp (f := fun u => tx u (sp p))
      (hasDerivAt_tx_left' t (sp p)).continuousAt).continuousWithinAt
  · have hk := K_vertical hp (interior_subset hi)
    have s := F.sol _ hk
    have d := (s.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_tx_left' t (sp p))
    change 0 < deriv (φ ∘ _) t
    rw [d.deriv, ← grad_dot, ←tx_single_zero]
    exact (slice s).good.mono_dot_pos ((wave s).mono (slice s))
      (wave s).ne (r.angles_K hk).time

lemma causal_congr {g' : Met} {S : Set (V 4)} (h : (Lor.ofSlice g).Causal S p q)
    (e : EqOn g g' S) : (Lor.ofSlice g').Causal S p q := by
  refine h.change (fun x hx v => ?_)
  change (Cone.ofSlice (g x)).causal v → (Cone.ofSlice (g' x)).causal v
  rw [e hx]; exact id

lemma Agrees.pre [Lor.PathTheory] (a : B.Agrees 3 g) (L : B.Layout)
    (h : (Lor.ofSlice g).Causal B.K p q) (neg : B.gap q < 0) :
    B.gap p < 0 := by
  let V := {x ∈ band B.R | B.gap x < 0}
  have o : IsOpen V :=
    isOpen_iff_mem_nhds.mpr fun _ hx => inter_mem (open_band.mem_nhds hx.1)
      ((L.cd_gap hx.1).continuousAt.eventually (gt_mem_nhds hx.2))
  have eq : EqOn g B.g₀ (B.K ∩ closure V) :=
    fun x hx => a.eq x hx.1 (le_of_tendsto_of_frequently (L.cont_gap hx.1)
      ((mem_closure_iff_frequently.mp hx.2).mono fun _ hy => hy.2.le))
  by_contra hn
  obtain ⟨x, hx, _, c⟩ := h.enter o (fun i => hn i.2) ⟨L.K_band h.right_mem, neg⟩
  rw [o.frontier_eq] at hx
  exact hx.2 ⟨L.K_band c.left_mem.1, L.past ((causal_congr c eq).mono inter_subset_left) neg⟩

namespace Agrees
variable [Lor.PathTheory] [Eikonal.API] (a : B.Agrees 3 g) (s : B.Safe)
include a s

lemma w_neg (hp : p ∈ B.K) (neg : B.gap p < 0) : B.w g p < 0 := by
  have r := s.ready a.toFits
  have e := a.pre s.toLayout (r.foot_past hp) neg
  rw [gap_tx, zero_add] at e
  rwa [r.w_foot hp]

/-- The outgoing optical function is zero exactly on the horizon;
its characteristic foot records the ruling tag. -/
lemma horizon (hp : p ∈ B.H) :
    B.w g p = 0 ∧ B.tag (tx 0 (B.foot g p)) = B.tag p := by
  have r := s.ready a.toFits
  have u : B.w g p ≤ 0 :=
    le_of_tendsto_of_frequently (r.front_w.sol _ hp.1).cd.continuousAt
      ((mem_closure_iff_frequently.mp (s.pre_dense hp.1 hp.2.le)).mono
        fun _ hx => (a.w_neg s hx.1 hx.2).le)
  obtain ⟨x, hx, z, t, c⟩ := s.born p hp
  have h : (Lor.ofSlice g).Causal B.K x p :=
    (causal_congr c (fun y hy => (a.eq y hy.1 hy.2.le).symm)).mono fun _ hy => hy.1
  have b : tx 0 (B.foot g x) = x := r.front_w.back_eq_bottom r hx.1 z
  have e : B.w g x = 0 := by
    rw [r.w_foot hx.1, ← zero_add (B.A _), ←gap_tx, b, hx.2]
  have zero := u.antisymm (e.ge.trans (r.front_w.le h))
  have f : B.foot g x = B.foot g p := r.front_w.back_eq r h (e.trans zero.symm)
  exact ⟨zero, by rw [← f, b, t]⟩

lemma w_pos (hp : p ∈ B.K) (pos : 0 < B.gap p) : 0 < B.w g p := by
  have r := s.ready a.toFits
  have v := r.front_w.vertical r hp
  have l : -B.A (sp p) < p 0 := by rw [gap] at pos; linarith only [pos]
  rw [← tx_sp p]
  rcases lt_or_ge (-B.A (sp p)) 0 with n|z
  · have i : (0 : ℝ) ∈ Icc 0 (p 0) := ⟨le_rfl, hp.1⟩
    refine lt_of_lt_of_le ?_ (v.monotoneOn i ⟨hp.1, le_rfl⟩ hp.1)
    rw [s.bottom r.fits _ (K_vertical hp i)]
    exact neg_neg_iff_pos.mp n
  · exact (a.horizon s ⟨K_vertical hp ⟨z, l.le⟩, by rw [gap_tx, neg_add_cancel]⟩).1.ge.trans_lt
      (v ⟨z, l.le⟩ ⟨hp.1, le_rfl⟩ l)

lemma past (h : (Lor.ofSlice g).Causal B.K p q) (u : B.gap q ≤ 0) :
    B.gap p < 0 ∨ B.gap p = 0 ∧ B.gap q = 0 ∧ B.tag p = B.tag q := by
  rcases u.lt_or_eq with l|eq
  · exact .inl (a.pre s.toLayout h l)
  have r := s.ready a.toFits
  obtain ⟨zq, tq⟩ := a.horizon s ⟨h.right_mem, eq⟩
  have v : B.gap p ≤ 0 := le_of_not_gt fun hp =>
    (a.w_pos s h.left_mem hp).not_ge ((r.front_w.le h).trans zq.le)
  rcases v.lt_or_eq with l|ep
  · exact .inl l
  obtain ⟨zp, tp⟩ := a.horizon s ⟨h.left_mem, ep⟩
  have f : B.foot g p = B.foot g q := r.front_w.back_eq r h (zp.trans zq.symm)
  exact .inr ⟨ep, eq, by rw [← tp, ←tq, f]⟩

end Agrees

end Box

end

/-!
## Limiting pasts and the usable part of a box

Even the closed relation `links` is realized by metrics, with loss of one derivative.
-/

section
open Cone.Extensions

namespace Box

variable {B : Box} {p q : V 4} {g : Met}

lemma Ready.reg_K (r : B.Ready g) (hp : p ∈ B.K) : Regular g p :=
  (r.front_w.sol p hp).regular

private lemma limit_agrees (s : B.Safe) {ι : Type} {u : Ultrafilter ι} {G : ι → Met}
    (ev : ∀ᶠ i in (u : Filter ι), B.Agrees 4 (G i)) :
    ∃ g, B.Agrees 3 g ∧ TendsCOn 3 u G g (band B.R) := by
  let D i := G i - B.g₀
  let d y := limUnder (u : Filter ι) (fun i => D i y)
  have td : TendsCOn 3 u D d (band B.R) := by
    intro x hx
    refine TendsCAt.ascoli (k := 3) (B := B.eps) ?_
    filter_upwards [tendsto_fst.eventually ev,
      tendsto_snd.eventually (open_band.eventually_mem hx)] with z a h
    exact ⟨(a.cd _ h).sub (s.cd _ h), a.close _ h⟩
  let g := d + B.g₀
  have tg : TendsCOn 3 u G g (band B.R) := by
    intro x hx
    have e : G = fun i => D i + B.g₀ := funext fun _ => (sub_add_cancel ..).symm
    rw [e]
    exact (td x hx).add ((s.cd x hx).of_le (by decide)).tendsCAt
  have pt : ∀ x ∈ band B.R, Tendsto (fun i => G i x) (u : Filter ι) (𝓝 (g x)) :=
    fun x hx => (tg x hx).tendsto.comp (tendsto_id.prodMk tendsto_const_nhds)
  refine ⟨g, ?_, tg⟩
  exact {
    cd := fun x hx => (tg x hx).contDiffAt
    symm := fun x hx => isClosed_isSymm.mem_of_tendsto (pt x hx)
      (ev.mono fun _ a => a.symm x hx)
    close := fun x hx => by
      have e : g - B.g₀ = d := add_sub_cancel_right ..
      rw [e]
      refine le_of_tendsto ((td x hx).tendsto_jnorm (k := 3) le_rfl) ?_
      filter_upwards [tendsto_fst.eventually ev,
        tendsto_snd.eventually (open_band.eventually_mem hx)] with z a h
      exact a.three.close _ h
    eq := fun x hx l =>
      tendsto_nhds_unique_of_eventuallyEq (pt x (s.K_band hx)) tendsto_const_nhds
        (ev.mono fun _ a => a.eq x hx l)
  }

lemma links_sub (B : Box) : B.links ⊆ (B.K ×ˢ B.K) :=
  closure_minimal (fun _ ⟨_, _, h⟩ => ⟨h.left_mem, h.right_mem⟩)
    (B.closed_K.prod B.closed_K)

lemma Sized.compact_links (s : B.Sized) : IsCompact B.links :=
  (s.compact_K.prod s.compact_K).of_isClosed_subset B.closed_links B.links_sub

variable [Geometry.TubeAPI]

lemma Ready.causal_limit (r : B.Ready g) {ι : Type} {l : Filter ι} [l.NeBot]
    {G : ι → Met} (ev : ∀ᶠ i in l, B.Fits 3 (G i))
    {n : ℕ∞ω} (tg : TendsCOn n l G g B.K)
    {x y : ι → V 4} (tx : Tendsto x l (𝓝 p)) (ty : Tendsto y l (𝓝 q))
    (hc : ∀ᶠ i in l, (Lor.ofSlice (G i)).Causal B.K (x i) (y i)) :
    (Lor.ofSlice g).Causal B.K p q :=
  Geometry.TubeAPI.causal_closed r.compact_K (fun _ => r.reg_K)
    (ev.mono fun _ f _ => (r.ready f).reg_K) tg.tendstoLocallyUniformlyOn hc tx ty

lemma Safe.realize (s : B.Safe) (h : (p, q) ∈ B.links) :
    ∃ g, B.Agrees 3 g ∧ (Lor.ofSlice g).Causal B.K p q := by
  obtain ⟨u, m, lim⟩ := mem_closure_iff_ultrafilter.mp h
  let P (z : V 4 × V 4) (g : Met) := B.Agrees 4 g ∧ (Lor.ofSlice g).Causal B.K z.1 z.2
  let G z := Classical.epsilon (P z)
  have ev : ∀ᶠ z in (u : Filter _), P z (G z) :=
    (eventually_mem_set.mpr m).mono fun _ hz => Classical.epsilon_spec hz
  obtain ⟨g, a, tg⟩ := limit_agrees s (ev.mono fun _ e => e.1)
  exact ⟨g, a, (s.ready a.toFits).causal_limit (ev.mono fun _ e => e.1.three.toFits)
    (tg.mono s.K_band) (continuous_fst.continuousAt.mono_left lim)
    (continuous_snd.continuousAt.mono_left lim) (ev.mono fun _ e => e.2)⟩

lemma Ready.closed_past (r : B.Ready g) :
    IsClosed {z : V 4 × V 4 | z.1 ∈ B.Past g z.2} := by
  refine isClosed_of_closure_subset (fun z hz => ?_)
  obtain ⟨u, m, lim⟩ := mem_closure_iff_ultrafilter.mp hz
  exact r.causal_limit (l := (u : Filter (V 4 × V 4))) (G := fun _ => g) (.of_forall fun _ => r.fits)
    (fun _ hx => (r.fits.cd _ (r.K_band hx)).tendsCAt)
    (continuous_fst.continuousAt.mono_left lim) (continuous_snd.continuousAt.mono_left lim) m

lemma Ready.compact_past (r : B.Ready g) (q : V 4) :
    IsCompact (B.Past g q) := by
  have cl : IsClosed (B.Past g q) :=
    r.closed_past.preimage (continuous_id.prodMk continuous_const)
  exact r.compact_K.of_isClosed_subset cl (fun _ h => Lor.Causal.left_mem h)

lemma Ready.past_limit (r : B.Ready g) {ι : Type} {l : Filter ι}
    {G : ι → Met} (ev : ∀ᶠ i in l, B.Fits 3 (G i))
    {n : ℕ∞ω} (tg : TendsCOn n l G g B.K)
    {y : ι → V 4} (ty : Tendsto y l (𝓝 q))
    {E : Set (V 4)} (op : IsOpen E) (sub : B.Past g q ⊆ E) :
    ∀ᶠ i in l, B.Past (G i) (y i) ⊆ E := by
  change ∀ᶠ i in l, ∀ x, (Lor.ofSlice (G i)).Causal B.K x (y i) → x ∈ E
  refine ev_all_ultra fun u hu x => Ultrafilter.eventually_imp.mpr fun h => ?_
  obtain ⟨p, _, tx⟩ := compact_lim r.compact_K (h.mono fun _ c => c.left_mem)
  exact tx.eventually (op.eventually_mem (sub (r.causal_limit (ev.filter_mono hu)
    (fun _ hx => (tg _ hx).filter_mono hu) tx (ty.mono_left hu) h)))

lemma Ready.past_eventually (r : B.Ready g)
    {E : Set (V 4)} (op : IsOpen E) (sub : B.Past g q ⊆ E) :
    ∀ᶠ y in 𝓝 q, B.Past g y ⊆ E :=
  r.past_limit (.of_forall fun _ => r.fits)
    (fun _ hp => (r.fits.cd _ (r.K_band hp)).tendsCAt) tendsto_id op sub

end Box

namespace Lens

variable {L : Lens} {g : Met} {E : Set (V 4)} {p q : V 4}

lemma inside_K (h : p ∈ L.inside) : p ∈ L.B.K := ⟨h.2.1.le, h.1, h.2.2.le⟩

lemma usable_sub : L.usable E g ⊆ E :=
  fun _ h => h.2 (Lor.Causal.refl (inside_K h.1))

lemma common_usable (a : L.B.Agrees 4 g) :
    L.common E ⊆ L.usable E g :=
  fun _ h => ⟨h.1, fun p c => h.2 p (a.link c)⟩

lemma Focus.common_sub (f : L.Focus) : L.common E ⊆ E :=
  (common_usable f.safe.agrees).trans usable_sub

lemma usable_past (r : L.B.Ready g) (hq : q ∈ L.usable E g)
    (h : (Lor.ofSlice g).Causal L.B.K p q) (hp : 0 < p 0) :
    p ∈ L.usable E g :=
  ⟨⟨h.left_mem.2.1, hp, (h.temporal_le r.beta_K).trans_lt hq.1.2.2⟩,
    fun _ c => hq.2 (Lor.Causal.trans c h)⟩

lemma open_inside (L : Lens) : RelOpen L.inside half where
  subset _ h := h.1
  mem _ h :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (inter_mem ((continuous_apply _).continuousAt.eventually (lt_mem_nhds h.2.1))
        (L.B.continuous_beta.continuousAt.eventually (gt_mem_nhds h.2.2))))

lemma open_usable [Geometry.TubeAPI] (r : L.B.Ready g) (op : IsOpen E) :
    RelOpen (L.usable E g) half where
  subset _ h := h.1.1
  mem _ h :=
    inter_mem (L.open_inside.mem _ h.1)
      (mem_nhdsWithin_of_mem_nhds (r.past_eventually op h.2))

lemma Focus.open_common (f : L.Focus) (op : IsOpen E) :
    RelOpen (L.common E) half where
  subset _ h := h.1.1
  mem q h := by
    let A := Prod.snd '' (L.B.links ∩ Prod.fst ⁻¹' Eᶜ)
    have cl : IsClosed A := ((f.safe.compact_links.inter_right
      (op.isClosed_compl.preimage continuous_fst)).image continuous_snd).isClosed
    have out : q ∉ A := by
      rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact hpq.2 (h.2 p hpq.1)
    refine mem_of_superset (inter_mem (L.open_inside.mem _ h.1)
      (mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds out))) ?_
    exact fun y hy => ⟨hy.1, fun p l => by_contra fun n => hy.2 ⟨(p, y), ⟨l, n⟩, rfl⟩⟩

lemma Focus.station_half (f : L.Focus) (x : cyl) :
    Tendsto L.station (𝓝 x) (𝓝[half] (L.station x)) :=
  tendsto_nhdsWithin_iff.mpr ⟨f.station_cd.continuous.continuousAt,
    .of_forall fun _ => (f.depth_zero _).ge⟩

lemma Focus.open_targets (f : L.Focus) (op : IsOpen E) :
    IsOpen (L.targets E) :=
  isOpen_iff_mem_nhds.mpr fun x hx => f.station_half x ((f.open_common op).mem _ hx)

lemma Focus.pre_common [Box.Optics] (f : L.Focus) (v : L.Vent E)
    (hq : q ∈ L.inside) (neg : L.B.gap q < 0) : q ∈ L.common E := by
  refine ⟨hq, fun p l => ?_⟩
  obtain ⟨hp, _, h⟩ := Box.Optics.link f.safe l
  have n := (h neg.le).resolve_right fun e => neg.ne e.2.1
  exact v.mem p hp n.le (fun _ => f.pre p hp n)

lemma Focus.seam_pre (f : L.Focus) (w : depth p = 0) (t : p 0 = L.seam) :
    p ∈ L.inside ∧ L.B.gap p < 0 := by
  have l := (f.safe.cut _ w).1
  refine ⟨⟨w.ge, ?_, ?_⟩, ?_⟩
  · rw [t, seam]; exact div_pos f.safe.T_pos (by norm_num)
  · rw [Box.beta, w, t, seam]; linarith only [f.safe.T_pos]
  · rw [Box.gap, t, seam]; linarith only [l, f.safe.T_pos]

end Lens

/-! ## Stability of the angle tests -/

variable {ι : Type*} {l : Filter ι}

lemma tends_grad {n : ℕ} {k m : ℕ∞ω} {x : V n}
    {f : ι → V n → ℝ} {g : V n → ℝ} (t : TendsCAt m l f g x) (h : k+1 ≤ m) :
    TendsCAt k l (fun i => grad (f i)) (grad g) x :=
  .pi fun _ => (t.fderiv_right h).clm_apply contDiffAt_const.tendsCAt

lemma continuous_grad_depth : Continuous (grad depth) :=
  continuous_iff_continuousAt.mpr fun _ =>
    ((contDiff_depth (k := 1)).contDiffAt.grad (k := 0) le_rfl).continuousAt

open Box

lemma Box.Angles.eventually {p : V 4} {g : Met} {ell : ℝ}
    (h : Angles ell g p) {x : ι → V 4} {G : ι → Met} {a : ι → ℝ}
    (tx' : Tendsto x l (𝓝 p)) (ta : Tendsto a l (𝓝 ell))
    (tg : Tendsto (fun i => G i (x i)) l (𝓝 (g p)))
    (sym : ∀ᶠ i in l, (G i (x i)).IsSymm) :
    ∀ᶠ i in l, Angles (a i) (G i) (x i) := by
  have cone := tg.cone_ofSlice h.sliced sym
  have clock {f : ι → V 4 → ℝ} {φ : V 4 → ℝ} (tf : TendsCAt 1 l f φ p)
      (hφ : (Lor.ofSlice g).TemporalAt φ p) :
      ∀ᶠ i in l, (Lor.ofSlice (G i)).TemporalAt (f i) (x i) := by
    filter_upwards [(tendsto_id.prodMk tx').eventually
      (tf.eventually_contDiffAt le_rfl (by decide)), cone.eventually_temporal
      ((tends_grad tf (k := 0) le_rfl).tendsto_apply tx') (temporal_iff.mp hφ).2]
      with i hi pos
    exact temporal_iff.mpr ⟨hi, pos⟩
  have t : TendsCAt 1 l (fun _ q => q 0) (fun q => q 0) p :=
    (contDiff_apply ℝ ℝ _).contDiffAt.tendsCAt
  have d : TendsCAt 1 l (fun i q => a i * depth q) (fun q => ell * depth q) p :=
    (tendsCAt_const ta).mul contDiff_depth.contDiffAt.tendsCAt
  have z := continuous_grad_depth.continuousAt.tendsto.comp tx'
  filter_upwards [tg.eventually_sliced h.sliced sym, cone.eventually_time_const h.time,
    ((tg.matrix_inv h.sliced.det_ne).bil z z).eventually (lt_mem_nhds h.normal),
    clock (t.add d) h.plus, clock (t.sub d) h.minus]
    with i s w n b c
  exact ⟨s, w, n, b, c⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Record
