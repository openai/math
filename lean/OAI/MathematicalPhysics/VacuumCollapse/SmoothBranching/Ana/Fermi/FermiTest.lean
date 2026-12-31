module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.Embed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Search.EncodeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuumIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated

/-!
# The search for a chart: tests

This file formulates the enrichment of the effective search in Im3
that gives computable chart metric jets.
`Test` is our semantic specification on top of weak candidates,
`Record` the joint specification including regularity. Here we also
verify effectiveness of the search (the corresponding
compactness/uniqueness principle `read`), and prove
the geometric consensus needed to use it.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi

set_option autoImplicit false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

sb_fix_matrix

open SmoothBranching.Extensions
open scoped EffTactic

open Search _root_.Set _root_.Filter
open scoped _root_.Matrix Matrix.Norms.Elementwise _root_.ContDiff Topology

@[expose] public section

abbrev FieldMap := V 5 → V 4

/-- Variables: `t` along a short geodesic, `q` log clock, `z` in the
unit ball. The central axis is t=0 (independent of z); the chart is
read at t=1. -/
def atPt (t q : ℝ) (z : V 3) : V 5 := tx t (tx q z)

def spanT : Set ℝ := Ioo (-2) 2
def spanQ (a : ℝ) : Set ℝ := Ioi (-a)
def disk : Set (V 3) := {z | ‖z‖ < 1}

def domain (a : ℝ) : Set (V 5) :=
  {y | y 0 ∈ spanT ∧ sp y ∈ fermiTube a}

def axis (H : FieldMap) (q : ℝ) := H (atPt 0 q 0)
def velocity (H : FieldMap) (q : ℝ) := pd 1 H (atPt 0 q 0)
def seed (H : FieldMap) (q : ℝ) (z : V 3) := pd 0 H (atPt 0 q z)

/-- Keep a Gaussian profile of shrinking width along the axis. -/
def width (D q : ℝ) := Real.exp (-D * (1 + q ^ 2))

/-- Derivative direction in the domain at t fixed,
q-speed one and fixed `width D q • z`. -/
def track (D q : ℝ) (z : V 3) : V 5 := atPt 0 1 ((2 * D * q) • z)

/-- Speed bound tested on timelike vectors. Used to get the
partial development with a common negative collar. -/
def Speed (g : G) (δ K : ℝ) : Prop :=
  ∀ x ∈ cyl δ, ∀ v : V 4, bil (g x) v v < 0 → 0 < v 0 →
    ‖v‖ ≤ K * v 0

/-- Target region with closed margins. -/
def region (ζ : ℝ) : Set (V 4) :=
  {x | -ζ ≤ x 0 ∧ rad (sp x) ≤ 0.12525}

open Coord (christApply)

/-- Equations on `domain a` for the new field H. -/
@[mk_iff]
structure Test (a D : ℝ) (c : Cand) (H : FieldMap) : Prop where
  pos : axis H 0 = c.p 0
  vel : velocity H 0 = c.L • c.v 0
  drift : ∀ q ∈ spanQ a,
    pd 1 (pd 1 H) (atPt 0 q 0) = - velocity H q -
      christApply c.g (axis H q) (velocity H q) (velocity H q)
  start : ∀ q ∈ spanQ a, ∀ z ∈ disk, H (atPt 0 q z) = axis H q
  shot : ∀ y ∈ domain a,
    pd 0 (pd 0 H) y = - christApply c.g (H y) (pd 0 H y) (pd 0 H y)
  mark : ∀ z ∈ disk, H (atPt 1 0 z) = tx 0 (c.base + width D 0 • z)
  center : seed H 0 0 = 0
  carry : ∀ q ∈ spanQ a, ∀ z ∈ disk,
    fderiv ℝ (pd 0 H) (atPt 0 q z) (track D q z) =
      - christApply c.g (axis H q) (velocity H q) (seed H q z)

structure Record (d : Data) (δ j C K ζ a D : ℝ) (c : Cand) (H : FieldMap) : Prop
    extends Weak d δ j C c, Test a D c H where
  speed : Speed c.g δ K
  smoothH : ContDiffOn ℝ 3 H (domain a)
  mapsH : MapsTo H (domain a) (region ζ)

/-- The chart map in cylinder coordinates. -/
def endMap (H : FieldMap) : V 4 → V 4 := H ∘ tx 1

variable {d : Data} {δ j C K ζ a D : ℝ} {c : Cand} {H : FieldMap}

/-! ## Domains -/

lemma open_disk : IsOpen disk :=
  isOpen_lt continuous_norm continuous_const

lemma convex_disk : Convex ℝ disk := by
  rw [show disk = Metric.ball 0 1 by ext; simp [disk]]
  exact convex_ball _ _

lemma open_tube (a) : IsOpen (fermiTube a) :=
  (isOpen_lt continuous_const (continuous_apply 0)).inter
    (open_disk.preimage continuous_sp)

lemma open_domain (a) : IsOpen (domain a) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter
    ((open_tube a).preimage continuous_sp)

lemma convex_tube (a) : Convex ℝ (fermiTube a) :=
  fun _ hx _ hy _ _ hu hv huv =>
    ⟨convex_Ioi (-a) (mem_Ioi.mpr hx.1) (mem_Ioi.mpr hy.1) hu hv huv,
      convex_disk hx.2 hy.2 hu hv huv⟩

lemma convex_domain (a) : Convex ℝ (domain a) :=
  fun _ hx _ hy _ _ hu hv huv =>
    ⟨convex_Ioo _ _ hx.1 hy.1 hu hv huv, convex_tube a hx.2 hy.2 hu hv huv⟩

lemma zero_spanT : 0 ∈ spanT := ⟨by norm_num, by norm_num⟩

lemma one_spanT : 1 ∈ spanT := ⟨by norm_num, by norm_num⟩

lemma zero_spanQ (ha : 0 < a) : 0 ∈ spanQ a := neg_neg_of_pos ha

lemma zero_disk : 0 ∈ disk := norm_zero.trans_lt zero_lt_one

lemma tx_tube {q : ℝ} {z : V 3} (hq : q ∈ spanQ a) (hz : z ∈ disk) : tx q z ∈ fermiTube a :=
  ⟨hq, (sp_tx ..).symm ▸ hz⟩

lemma tx_domain {t : ℝ} {x : V 4} (ht : t ∈ spanT) (hx : x ∈ fermiTube a) :
    tx t x ∈ domain a :=
  ⟨ht, (sp_tx ..).symm ▸ hx⟩

lemma atPt_mem {t q : ℝ} {z : V 3} (ht : t ∈ spanT) (hq : q ∈ spanQ a) (hz : z ∈ disk) :
    atPt t q z ∈ domain a :=
  tx_domain ht (tx_tube hq hz)

lemma region_sub (hζ : ζ < δ) : region ζ ⊆ cyl δ :=
  fun _ hx => ⟨(neg_lt_neg hζ).trans_le hx.1, hx.2.trans_lt (by norm_num)⟩

lemma width_pos (D q : ℝ) : 0 < width D q := Real.exp_pos _

lemma eff_width : Eff width := by unfold width; effective

/-! ## Effective tests

First impose the region condition so references to the metric at
values of H are always legitimate. All domains of quantifiers used
here are overt (effectively open). In each closed condition we test
*failure*: existence of a witness in the open set with strict
violation. The `effective` proofs instantiate effective access to
jets; what's then left to check is membership in their domains.
-/

section

open scoped Search.Query

attribute [local effective] Eff.norm_eff eff_width

@[local effective] lemma eff_track : Eff track := by unfold track atPt; effective

@[local effective] lemma eff_pt : Eff atPt := by unfold atPt; effective

lemma eff_domain (ea : Eff a) : Eff fun x => x ∈ domain a := by
  simp only [domain, fermiTube, spanT, mem_ofPred, mem_Ioo]
  effective

lemma overt_domain (ea : Eff a) : Overt (domain a) :=
  Overt.subtype (eff_domain ea)

lemma overt_spanQ (ea : Eff a) : Overt (spanQ a) :=
  Overt.subtype (show Eff (fun x => -a < x) by effective)

lemma overt_disk : Overt disk :=
  Overt.subtype (show Eff (fun z : V 3 => ‖z‖ < 1) by effective)

variable (s : CandBox d δ j C) {w : ℝ → ℝ}
variable (b : JetBox (V 4) 3 (domain a) w)

lemma eff_speed (eδ : Eff δ) (eK : Eff K) : Eff fun x => ¬ Speed (s.c x).g δ K := by
  have : Overt (cyl δ) := Overt.subtype (show Eff (fun x => x ∈ cyl δ) by
    simp only [cyl, mem_ofPred]
    effective)
  simp only [Speed, SetCoe.forall']
  effective
  exact fun z => z.1.2.2

lemma eff_region (ea : Eff a) (eζ : Eff ζ) :
    Eff fun x => ¬ MapsTo (b.f x) (domain a) (region ζ) := by
  have := overt_domain ea
  simp only [MapsTo, region, mem_ofPred, SetCoe.forall']
  effective
  exact fun z => z.2.2

variable {Z : Type} [Rep Z] {u : Z → s.X} {v : Z → b.X}

lemma eff_test (ea : Eff a) (eD : Eff D) (hu : Eff u) (hv : Eff v)
    (ha : 0 < a) (hm : ∀ x, MapsTo (b.f (v x)) (domain a) (cyl δ)) :
    Eff fun x => ¬ Test a D (s.c (u x)) (b.f (v x)) := by
  have := overt_domain ea
  have := overt_spanQ ea
  have := overt_disk
  simp only [test_iff, axis, velocity, seed, fderiv_apply_eq_sum_pd, SetCoe.forall']
  effective
  · exact fun _ => atPt_mem zero_spanT (zero_spanQ ha) zero_disk
  · exact fun _ => le_rfl
  · decide
  · decide
  · exact fun z => atPt_mem zero_spanT z.2.2 zero_disk
  · exact fun z => hm _ (atPt_mem zero_spanT z.2.2 zero_disk)
  · exact fun z => atPt_mem zero_spanT z.1.2.2 z.2.2
  · exact fun z => atPt_mem zero_spanT z.1.2.2 zero_disk
  · exact fun z => z.2.2
  · exact fun z => hm _ z.2.2
  · exact fun z => atPt_mem one_spanT (zero_spanQ ha) z.2.2
  · exact fun z => atPt_mem zero_spanT z.1.1.2.2 z.1.2.2
  · exact fun z => hm _ (atPt_mem zero_spanT z.1.2.2 zero_disk)

end

def Growth (a : ℝ) (H : FieldMap) : Prop :=
  ∃ B : ℕ, ∀ y ∈ domain a, jnorm 4 H y ≤ Real.exp (B * (1 + ‖y‖))

/-- Read the metric in the cylinder chart. Requires one record with
extra regularity and bounds; and consensus on the metric among
*all* records. -/
theorem read [EncodeTheory]
    (ed : Eff d) (eδ : Eff δ) (ej : Eff j) (eC : Eff C) (eK : Eff K)
    (eζ : Eff ζ) (ea : Eff a) (eD : Eff D)
    (hδ : 0 < δ) (hC : 1 < C) (hζ : ζ < δ) (ha : 0 < a)
    (hr : Record d δ j C K ζ a D c H)
    (hc : Strong d δ j C c) (hH : ContDiffOn ℝ 4 H (domain a)) (hg : Growth a H)
    {g : G}
    (agree : ∀ c' H', Record d δ j C K ζ a D c' H' →
      EqOn (Coord.pullback (endMap H') c'.g) g (fermiTube a)) :
    Eff fun (l : Words 4 2) (y : fermiTube a) => pds l.1 g y := by
  obtain ⟨B, hB⟩ := hg
  have ne : (domain a).Nonempty := ⟨_, atPt_mem zero_spanT (zero_spanQ ha) zero_disk⟩
  obtain ⟨s⟩ := EncodeTheory.cand ed eδ ej eC hδ hC
  obtain ⟨b⟩ := EncodeTheory.jets 3 (open_domain a) (convex_domain a) ne (eff_domain ea) B
  let X := {x // Speed (s.c x).g δ K}
  let Y := {y // MapsTo (b.f y) (domain a) (region ζ)}
  have : KC X := KC.subtype (eff_speed s eδ eK)
  have : KC Y := KC.subtype (eff_region b ea eζ)
  have hm (y : Y) : MapsTo (b.f y.val) (domain a) (cyl δ) :=
    fun _ hx => region_sub hζ (y.property hx)
  let Z := {p : X × Y // Test a D (s.c p.1.val) (b.f p.2.val)}
  have : KC Z := KC.subtype (eff_test s b ea eD
    (Eff.subtype_val.comp Eff.fst) (Eff.subtype_val.comp Eff.snd)
    ha (fun p => hm p.2))
  have : Nonempty Z := by
    obtain ⟨x, rfl⟩ := s.hit c hc
    obtain ⟨y, rfl⟩ := b.hit H hH hB
    exact ⟨⟨(⟨x, hr.speed⟩, ⟨y, hr.mapsH⟩), hr.toTest⟩⟩
  have hu : Eff fun z : Z => z.val.1.val := by effective
  have hv : Eff fun z : Z => z.val.2.val := by effective
  have htx : MapsTo (tx 1) (fermiTube a) (domain a) := fun _ => tx_domain one_spanT
  apply Eff.consensus (X := Z)
  refine (EncodeTheory.pull s b (open_domain a) 2 (by decide) (by decide) hu hv htx
    (fun z => hm z.val.2)).congr ?_
  rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ht⟩
  have e := agree (s.c x) (b.f y) ⟨s.weak x, ht, hx, b.reg y, hy⟩
  exact funext fun l => funext fun z => e.pds (open_tube a) l.1 z.2

/-! ## Calculus for interpreting the tests -/

lemma width_deriv (D q : ℝ) :
    HasDerivAt (width D) ((-2 * D * q) * width D q) q := by
  have h := ((((hasDerivAt_id' q).fun_pow 2).const_add 1).const_mul (-D)).exp
  unfold width
  convert h using 1
  ring

/-- For fixed transverse displacement w, its representative at q.
This traces out the characteristic for the seed equation
`carry`. It stays in the disk going back to q=0 (on either side). -/
def rep (D : ℝ) (w : V 3) (q : ℝ) := Real.exp (D * (1 + q ^ 2)) • w

lemma width_rep (D q : ℝ) (w : V 3) : width D q • rep D w q = w := by
  rw [rep, width, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_smul]

lemma rep_width (D q : ℝ) (z : V 3) : rep D (width D q • z) q = z := by
  rw [rep, smul_comm]
  exact width_rep D q z

lemma rep_deriv (D : ℝ) (w : V 3) (q : ℝ) :
    HasDerivAt (rep D w) ((2 * D * q) • rep D w q) q := by
  simpa only [width, neg_neg, neg_mul_neg, mul_smul, rep] using! (width_deriv (-D) q).smul_const w

lemma rep_mem (hD : 0 ≤ D) {w : V 3} {q q' : ℝ}
    (h : rep D w q ∈ disk) (hq : q' ∈ uIcc 0 q) : rep D w q' ∈ disk := by
  have hh : |q'| ≤ |q| := by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hq
  simp only [disk, mem_ofPred_eq, rep, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h ⊢
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (sq_le_sq.mpr hh)) hD)) (norm_nonneg _)

lemma axis_deriv {q : ℝ} (h : DifferentiableAt ℝ H (atPt 0 q 0)) :
    HasDerivAt (axis H) (velocity H q) q := by
  have hz : HasDerivAt (fun q' => atPt 0 q' 0) (Pi.single 1 1) q := by
    change HasDerivAt _ (Pi.single (0 : Fin 4).succ _) _
    rw [← tx_single_succ]
    exact (hasDerivAt_const q 0).tx (hasDerivAt_tx_left' _ _)
  exact h.hasFDerivAt.comp_hasDerivAt q hz

lemma shot_deriv {t q : ℝ} {z : V 3} (h : DifferentiableAt ℝ H (atPt t q z)) :
    HasDerivAt (fun t' => H (atPt t' q z)) (pd 0 H (atPt t q z)) t :=
  hasDerivAt_tx_left h

lemma seed_deriv {w : V 3} {q : ℝ}
    (h : DifferentiableAt ℝ (pd 0 H) (atPt 0 q (rep D w q))) :
    HasDerivAt (fun u => seed H u (rep D w u))
      (fderiv ℝ (pd 0 H) (atPt 0 q (rep D w q)) (track D q (rep D w q))) q :=
  h.hasFDerivAt.comp_hasDerivAt q
    ((hasDerivAt_const q 0).tx ((hasDerivAt_id' q).tx (rep_deriv D w q)))

lemma smooth_endMap {k : ℕ∞ω} (h : ContDiffOn ℝ k H (domain a)) :
    ContDiffOn ℝ k (endMap H) (fermiTube a) :=
  h.comp (contDiff_const.tx contDiff_id).contDiffOn (fun _ => tx_domain one_spanT)

/-! ## The interface between the estimates and the consensus argument -/

/-- What the actual example must supply in addition to being a
strong candidate with speed test `Speed`. -/
structure Witness (ζ a D : ℝ) (c : Cand) (H : FieldMap) : Prop extends Test a D c H where
  maps : MapsTo H (domain a) (region ζ)
  smooth : ContDiffOn ℝ ∞ H (domain a)
  growth : Growth a H
  inj : InjOn (endMap H) (fermiTube a)
  immersive : ∀ x ∈ fermiTube a, Function.Injective (fderiv ℝ (endMap H) x)
  seam_only : ∀ x ∈ fermiTube a, endMap H x 0 = 0 → x 0 = 0
  central : ∀ q ∈ spanQ a, endMap H (tx q 0) = axis H q
  spatial : ∀ y ∈ fermiTube a, ∀ w : V 3, w ≠ 0 →
    0 < bil (c.gL.first (flat 4) (endMap H) y) (tx 0 w) (tx 0 w)
  frame : ∀ w : V 3, (flat 4).ParallelOn c.g (axis H)
    (fun q => fderiv ℝ (endMap H) (tx q 0) (tx 0 ((width D q)⁻¹ • w))) (spanQ a)

/-- A collar of some (rational) width suffices and we may require the
tube arbitrarily thin (all sufficiently large D). -/
def Available (c : Cand) : Prop :=
  ∀ ζ > 0, ∃ a : ℚ, 0 < (a : ℝ) ∧ ∀ᶠ D in atTop, ∃ H, Witness ζ a D c H

end

/-!
# Consensus in the chart search

Why two records (metric + Fermi field) must give identical metrics
in the new coordinates. We don't require records to coincide in
their original cylinder coordinates — which just serve to have a
compact search space — nor do we require their new coordinates to
be good charts.

* A speed test lets us work with a common (small) collar across
  all candidates for the cylinder metric. As in `Embed`, we have
  isometric embeddings into M.
* All candidates place their axis on the same parametrized
  geodesic in M. This also covers small negative q.
* The short geodesics out of the axis then agree too. At q=0,
  their endpoint is marked on the data surface; working with a
  sufficiently small patch, this singles out their initial
  velocity (seed) by the logarithm. The parallel transport test
  then determines all seeds.
* Therefore the cylinder-to-M map in new coordinates is canonical.
  This gives computability of the pullback metric via effective
  compactness. Here we require a sufficiently good record (`Witness`,
  constructed later), which also ensures we really have a chart.
-/

variable {d : Data} {δ j C K ε ζ a D : ℝ} {c : Cand} {H : FieldMap}

/-! ### Uniform collar -/

open Search.Cut hiding D

public lemma speed_bound (h : Weak d δ j C c) (hs : Speed c.g δ K) {x v : V 4}
    (hx : x ∈ cyl δ) (hv : c.gL.causal x v) : ‖v‖ ≤ K * v 0 := by
  have hc : IsClosed {v : V 4 | ‖v‖ ≤ K * v 0} :=
    isClosed_le continuous_norm (continuous_const.mul (continuous_apply 0))
  have hcl : v ∈ closure {w | (c.gL.cone x).time w} := by
    rw [(h.ricciFlat.good _ hx).closure_time]
    exact hv
  exact closure_minimal (fun w hw => hs x hx w hw.1 hw.2) hc hcl

lemma collar (d : Data) (j C K : ℝ) (hδ : 0 < δ) :
    ∃ ε > 0, ∀ c : Cand, Weak d δ j C c → Speed c.g δ K →
      c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R) := by
  let F := fun x => R ^ 2 - r2 x
  have hd : ContDiff ℝ 1 F := contDiff_const.sub smooth_r2
  obtain ⟨B, hB⟩ := (compact_slab (-δ / 2) 0 R).exists_bound_of_continuousOn
    (hd.continuous_fderiv one_ne_zero).continuousOn
  have hs : ∀ᶠ ε in 𝓝 0, ε * B * K < 1 :=
    ((continuous_id.mul continuous_const).mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simp))
  obtain ⟨ε, he, hε⟩ := ((hs.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    eventually_mem_nhdsWithin).exists
  change 0 < ε at hε
  refine ⟨ε, hε, fun c h hs x hx => ⟨?_, fun v hv hv' => ?_⟩⟩
  · exact (cdAt_iff_contDiffAt (flat 4) line).mpr
      ((ContinuousLinearMap.proj 0).contDiff.add (contDiff_const.mul hd)).contDiffAt
  have hm : x ∈ cyl δ :=
    ⟨lt_of_lt_of_le (by linarith only [hδ]) hx.1.1, hx.2.trans_lt R_lt⟩
  have hp := (h.sliced hm).causal_pos hv hv'
  have hvb := speed_bound h hs hm hv
  have der := (hasFDerivAt_apply 0 x).add
    (((hd.differentiable one_ne_zero) x).hasFDerivAt.const_mul ε)
  rw [jac_mulVec, linChart_symm_flat, linChart_line]
  change 0 < fderiv ℝ (barrier ε) x v
  change HasFDerivAt (barrier ε) _ _ at der
  rw [der.fderiv]
  change 0 < v 0 + ε * fderiv ℝ F x v
  rw [← neg_lt_iff_pos_add]
  have hb := hB x hx
  calc
    -(ε * fderiv ℝ F x v) ≤ ‖ε * fderiv ℝ F x v‖ := neg_le_abs _
    _ ≤ ε * (B * (K * v 0)) := by
      rw [norm_mul, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_left (((fderiv ℝ F x).le_opNorm v).trans
        (mul_le_mul hb hvb (norm_nonneg _) ((norm_nonneg _).trans hb))) hε.le
    _ < v 0 := by rw [← mul_assoc, ← mul_assoc]; exact mul_lt_of_lt_one_left hp he

lemma collar_margin (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ ζ : ℚ, (ζ : ℝ) ∈ Ioo 0 δ ∧ region ζ ⊆ U δ ε := by
  have h : 0 < ε * (R ^ 2 - 0.12525 ^ 2) := mul_pos hε (by norm_num [R])
  obtain ⟨ζ, hp, hs⟩ := exists_rat_btwn (lt_min (half_pos hδ) h)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hs
  refine ⟨ζ, ⟨hp, h₁.trans (half_lt_self hδ)⟩, fun x hx =>
    ⟨?_, hx.2.trans_lt (by norm_num [R]), ?_⟩⟩
  · rw [neg_div]; exact (neg_lt_neg h₁).trans_le hx.1
  · refine neg_lt_iff_pos_add.mp ?_
    refine (neg_lt_neg (h₂.trans_le ?_)).trans_le hx.1
    exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (pow_le_pow_left₀ (r_nonneg x) hx.2 _)) hε.le

variable {N : Mfd 4} {g : Lor N} {M : Set N} {σ : V 3 → N}
  {x v : V 3} {L : ℝ} {γ : ℝ → Tangent N} {f : V 4 → N}

/-- Placement for a candidate and a launch. -/
structure Placement (g : Lor N) (M : Set N) (σ : V 3 → N) (x v : V 3)
    (L δ ε a D : ℝ) (c : Cand) (H : FieldMap) (f : V 4 → N) : Prop extends Test a D c H where
  a_pos : 0 < a
  L_pos : 0 < L
  smooth : ContDiffOn ℝ 3 H (domain a)
  maps : MapsTo H (domain a) (U δ ε)
  base : c.base = x
  length : c.L = L
  reg : c.gL.Regular 2 (U δ ε)
  cauchy : c.gL.Cauchy (U δ ε) (tx 0 '' Cut.D)
  g_reg : g.Regular 2 M
  emb : c.gL.IsoEmb g 2 (U δ ε) M f
  seam : EqOn (f ∘ tx 0) σ Cut.D
  start_phase : tangentMap (flat 4) N f ⟨c.p 0, c.v 0⟩ = launch g σ x v

lemma place [Lor.GeoAPI] [Screen.API] [Lor.PathTheory] [Lor.LimitAPI]
    [SecondAPI] [SurfaceAPI] [Cau.CBG40]
    (hM : g.MG M σ) (ht : Threshold g M γ j)
    (h : g.FinalNull M (launch g σ x v) L) (hs : g.SameTail M (launch g σ x v) L γ)
    (hδ : 0 < δ) (hC : 1 < C) (hε : 0 < ε) (ha : 0 < a)
    (hr : Record (g.data σ) δ j C K ζ a D c H)
    (hb : c.gL.TemporalOn (barrier ε) (slab (-δ / 2) 0 R))
    (hm : region ζ ⊆ U δ ε) :
    ∃ f, Placement g M σ x v L δ ε a D c H f := by
  have hw := hr.toWeak
  have hc := hw.certified hδ (zero_lt_one.trans hC) hM rfl ht
  obtain ⟨hL, hx, hv⟩ := tail_unique hM hc.finalNull hc.same h hs
  obtain ⟨f, reg, emb, seam, init⟩ := hw.embed hδ hM rfl hε hb
  rw [hx, hv] at init
  exact ⟨f, hr.toTest, ha, h.pos, hr.smoothH, hr.mapsH.mono_right hm, hx, hL,
    reg.of_le (by decide), Cut.cauchy hw hδ hε hb, hM.toRegular.of_le (by decide),
    emb.of_le (by decide), seam, init⟩

/-! ### Axis

Reparametrize the drift equation back into a geodesic. This
identifies the placed axis on both sides of the launch.
-/

def spanAff (L a : ℝ) := aff L '' spanQ a

lemma spanAff_conn (L a : ℝ) : (spanAff L a).OrdConnected :=
  (isPreconnected_Ioi.image _ (fun q _ => (aff_deriv L q).continuousAt.continuousWithinAt))
    |>.ordConnected

lemma spanAff_lt (hL : 0 < L) {s} (hs : s ∈ spanAff L a) : s < L := by
  obtain ⟨q, _, rfl⟩ := hs
  exact sub_lt_self _ (rem_pos hL q)

lemma aff_inv_mem (hL : 0 < L) {s} (hs : s ∈ spanAff L a) : fromAff L s ∈ spanQ a := by
  obtain ⟨q, hq, rfl⟩ := hs
  rwa [fromAff_aff hL]

def axisAff (H : FieldMap) (L s : ℝ) : Tangent (flat 4) :=
  ⟨axis H (fromAff L s), (L - s)⁻¹ • velocity H (fromAff L s)⟩

namespace Placement

variable (h : Placement g M σ x v L δ ε a D c H f)
include h

lemma diff {y} (hy : y ∈ domain a) : DifferentiableAt ℝ H y :=
  (h.smooth.contDiffAt ((open_domain _).mem_nhds hy)).differentiableAt (by decide)

lemma diff_pd (i) {y} (hy : y ∈ domain a) : DifferentiableAt ℝ (pd i H) y :=
  ((h.smooth.contDiffAt ((open_domain _).mem_nhds hy)).pd (m := 2) i (by decide))
    |>.differentiableAt (by decide)

lemma axis_mem {q} (hq : q ∈ spanQ a) : axis H q ∈ U δ ε :=
  h.maps (atPt_mem zero_spanT hq zero_disk)

lemma axis_vel {q} (hq : q ∈ spanQ a) : HasDerivAt (axis H) (velocity H q) q :=
  axis_deriv (h.diff (atPt_mem zero_spanT hq zero_disk))

lemma accel {q} (hq : q ∈ spanQ a) :
    HasDerivAt (velocity H) (- velocity H q -
      Coord.christApply c.g (axis H q) (velocity H q) (velocity H q)) q := by
  rw [← h.drift q hq]
  exact axis_deriv (h.diff_pd 1 (atPt_mem zero_spanT hq zero_disk))

lemma axis_geo [Lor.GeoCore] :
    c.gL.GeoOn (axisAff H L) (spanAff L a) := by
  refine (Lor.geoOn_flat_iff _).mpr fun s hs => ?_
  have hlt := spanAff_lt h.L_pos hs
  have hq := aff_inv_mem h.L_pos hs
  have hp := fromAff_deriv hlt
  refine ⟨((h.axis_vel hq).scomp s hp).hasDerivWithinAt, ?_⟩
  have dr : HasDerivAt (fun u => (L - u)⁻¹) ((L - s)⁻¹ ^ 2) s := by
    simpa only [neg_neg, one_div, inv_pow] using!
      (((hasDerivAt_id' s).const_sub L).inv (sub_pos.mpr hlt).ne')
  have dk := dr.smul ((h.accel hq).scomp s hp)
  apply HasDerivAt.hasDerivWithinAt
  change HasDerivAt _ (-Coord.christApply c.g (axis H (fromAff L s))
    ((L - s)⁻¹ • velocity H (fromAff L s)) ((L - s)⁻¹ • velocity H (fromAff L s))) s
  rw [Coord.christApply_smul_left, Coord.christApply_smul_right]
  simpa only [Function.comp_apply, smul_sub, smul_neg, sub_add_eq_add_sub,
    pow_two, mul_smul, neg_add_cancel, zero_sub] using! dk

lemma axis_place [Lor.GeoCore] {q} (hq : q ∈ spanQ a) :
    f (axis H q) = g.pos M (launch g σ x v) (aff L q) := by
  have hi := h.emb.toLocalIso.of_le (k' := 1) (by decide)
  have hm : MapsTo (fun s => (axisAff H L s).base) (spanAff L a) (U δ ε) :=
    fun _ hs => h.axis_mem (aff_inv_mem h.L_pos hs)
  have hz : (0 : ℝ) ∈ spanAff L a := ⟨_, zero_spanQ h.a_pos, aff_zero _⟩
  have he := (hi.geoOn h.reg h.g_reg h.axis_geo hm).flow_eq (p := launch g σ x v) h.g_reg
    (fun _ hs => hi.mapsTo (hm hs))
    ((spanAff_conn L a).uIcc_subset hz (mem_image_of_mem _ hq))
  rw [Lor.pos, he]
  · rw [axisAff, fromAff_aff h.L_pos]; rfl
  · rw [axisAff, fromAff_zero, sub_zero, h.pos, h.vel, h.length,
      inv_smul_smul₀ h.L_pos.ne', h.start_phase]

/-! ### Endpoints -/

lemma end_maps : MapsTo (endMap H) (fermiTube a) (U δ ε) :=
  fun _ hy => h.maps (tx_domain one_spanT hy)

lemma mark_place {z} (hz : z ∈ disk) :
    f (endMap H (tx 0 z)) = σ (x + width D 0 • z) := by
  have hr := (h.end_maps (tx_tube (zero_spanQ h.a_pos) hz)).2.1
  have he : endMap H (tx 0 z) = tx 0 (x + width D 0 • z) := by
    rw [← h.base]; exact h.mark z hz
  rw [he, r, sp_tx] at hr
  rw [he]
  exact h.seam hr

end Placement

/-- The seeds in M. -/
def placed (f : V 4 → N) (H : FieldMap) (q : ℝ) (z : V 3) : V 4 :=
  jac (flat 4) N f (axis H q) *ᵥ seed H q z

namespace Placement

variable (h : Placement g M σ x v L δ ε a D c H f)
include h

lemma end_place [Lor.GeoCore] {q z} (hq : q ∈ spanQ a) (hz : z ∈ disk) :
    f (endMap H (tx q z)) =
      g.exp M ⟨f (axis H q), placed f H q z⟩ := by
  let α (t : ℝ) : Tangent (flat 4) := ⟨H (atPt t q z), pd 0 H (atPt t q z)⟩
  have hg : c.gL.GeoOn α spanT := by
    refine (Lor.geoOn_flat_iff _).mpr fun t ht => ?_
    have hm := atPt_mem ht hq hz
    have hb := shot_deriv (h.diff_pd 0 hm)
    rw [h.shot _ hm] at hb
    exact ⟨(shot_deriv (h.diff hm)).hasDerivWithinAt, hb.hasDerivWithinAt⟩
  have hm : MapsTo (fun t => (α t).base) spanT (U δ ε) :=
    fun _ ht => h.maps (atPt_mem ht hq hz)
  have hs : uIcc (0 : ℝ) 1 ⊆ spanT := ordConnected_Ioo.uIcc_subset zero_spanT one_spanT
  have hz' : α 0 = ⟨axis H q, seed H q z⟩ := Tangent.ext (h.start q hq z hz) rfl
  have hi := h.emb.toLocalIso.of_le (k' := 1) (by decide)
  have he := (hi.geoOn h.reg h.g_reg hg hm).flow_eq h.g_reg
    (fun _ ht => hi.mapsTo (hm ht)) hs (congrArg (tangentMap _ _ f) hz')
  exact congrArg Tangent.base he.symm

lemma placed_cont {q} (hq : q ∈ spanQ a) : ContinuousOn (placed f H q) disk := by
  have ht : Continuous (atPt 0 q) :=
    continuous_const.tx (continuous_const.tx continuous_id)
  intro z hz
  have hs := ((h.diff_pd 0 (atPt_mem zero_spanT hq hz)).continuousAt.comp
    ht.continuousAt).continuousWithinAt (s := disk)
  exact continuousWithinAt_const.matrix_mulVec hs

lemma axis_place_zero : f (axis H 0) = σ x := by
  rw [h.pos]
  exact congrArg Tangent.base h.start_phase

end Placement

/-! ### Identifying the seeds by a normal neighborhood at launch

Choose D large, so the marked patch of the data slice fits in a
normal neighborhood. We show that any continuous family of
seeds shooting to that patch, with zero seed at the center,
must be given by the logarithm. Indeed, agreement is closed,
and also open: staying in the normal neighborhood is open
and forces agreement by uniqueness there.
-/

structure Patch (g : Lor N) (M : Set N) (σ : V 3 → N) (x : V 3) (D : ℝ) (Ω : Set N) :
    Prop where
  sub : Ω ⊆ M
  normal : g.Normal Ω
  center : σ x ∈ Ω
  disk_mem : ∀ z ∈ disk, σ (x + width D 0 • z) ∈ Ω
  cont : Continuous σ

lemma patch [Lor.GeoAPI] (hM : g.MG M σ) (x : V 3) :
    ∀ᶠ D in atTop, ∃ Ω, Patch g M σ x D Ω := by
  have hr : g.Regular 2 M := hM.toRegular.of_le (by decide)
  obtain ⟨Ω, ho, hx, hs⟩ := hr.exists_normal (hM.mem x) univ_mem
  have hc : Continuous σ := hM.embedding.continuous
  obtain ⟨b, hb, hn⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (ho.isOpen.mem_nhds hx))
  have ht : Tendsto (fun D => width D 0) atTop (𝓝 0) := by
    simpa [width] using Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with D hD
  refine ⟨Ω, hs.trans inter_subset_left, ho, hx, fun z hz => hn ?_, hc⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (width_pos ..).le]
  exact (mul_lt_of_lt_one_right (width_pos ..) hz).trans hD

lemma continuous_fiber (x : N) : Continuous (Tangent.mk (M := N) x) := by
  refine continuous_iff_continuousAt.mpr fun v =>
    (Tangent.tendsto_iff x (N.mem x)).mpr ⟨tendsto_const_nhds, ?_⟩
  exact (continuous_const.matrix_mulVec continuous_id).tendsto v

variable {Ω : Set N}

lemma Placement.placed_log [Lor.GeoCore] (h : Placement g M σ x v L δ ε a D c H f)
    (p : Patch g M σ x D Ω) {z} (hz : z ∈ disk) :
    placed f H 0 z = (g.log Ω (σ x) (σ (x + width D 0 • z))).vec := by
  have : PreconnectedSpace disk := Subtype.preconnectedSpace convex_disk.isPreconnected
  have h0 := zero_spanQ h.a_pos
  let b (w : disk) := σ (x + width D 0 • (w : V 3))
  let l (w : disk) := g.log Ω (σ x) (b w)
  let s (w : disk) : Tangent N := ⟨σ x, placed f H 0 w⟩
  have cb : Continuous b :=
    p.cont.comp (continuous_const.add (continuous_subtype_val.const_smul (width D 0)))
  have cl : Continuous l := continuous_iff_continuousAt.mpr fun w =>
    (p.normal.continuousAt_log p.center (p.disk_mem _ w.property)).comp
      (x := w) (f := fun w => (σ x, b w)) (continuous_const.prodMk cb).continuousAt
  have cs : Continuous s := (continuous_fiber _).comp (h.placed_cont h0).domRestrict
  have endpoint (w) : g.exp M (s w) = b w := by
    have he := h.end_place h0 w.property
    rw [h.axis_place_zero] at he
    exact he.symm.trans (h.mark_place w.property)
  have he : {w | s w = l w} = univ := by
    apply IsClopen.eq_univ
    · refine ⟨isClosed_eq cs cl, isOpen_iff_mem_nhds.mpr (fun w (hw : s w = l w) => ?_)⟩
      have hl : g.Lives Ω (s w) 1 := by
        rw [hw]; exact p.normal.lives_log p.center (p.disk_mem _ w.property)
      refine mem_of_superset
        ((cs.tendsto _).eventually (hl.eventually_phase p.normal.toRegular))
        (fun u (hu : g.Lives Ω (s u) 1) => ?_)
      have eb : b u = g.exp Ω (s u) :=
        (endpoint u).symm.trans (hu.pos_mono h.g_reg p.sub)
      change s u = g.log Ω (s u).base (b u)
      rw [eb, p.normal.log_exp hu]
    · refine ⟨⟨0, zero_disk⟩, ?_⟩
      change Tangent.mk _ (placed f H 0 0) = g.log Ω _ (σ (_ + _ • (0 : V 3)))
      rw [smul_zero, add_zero, p.normal.log_self p.center, placed, h.center, Matrix.mulVec_zero]
  exact congrArg Tangent.vec (show (⟨z, hz⟩ : disk) ∈ {w | s w = l w} by rw [he]; trivial)

/-! ### Comparing seeds along the axis -/

namespace Placement

variable (h : Placement g M σ x v L δ ε a D c H f)
include h

lemma cd_axis {q} (hq : q ∈ spanQ a) :
    CdAt line N 1 (f ∘ axis H) q := by
  refine (h.emb.toLocalIso.cdAt_one (h.axis_mem hq)).comp q
    ((cdAt_iff_contDiffAt line (flat 4)).mpr ?_)
  have hs := h.smooth.contDiffAt ((open_domain _).mem_nhds (atPt_mem zero_spanT hq zero_disk))
  exact (hs.of_le (by decide)).comp q (contDiff_const.tx (contDiff_id.tx contDiff_const)).contDiffAt

lemma axis_metric {q} (hq : q ∈ spanQ a) :
    N.IsMetricAt 1 g.mat (f (axis H q)) :=
  (h.g_reg.of_le (by decide)).isMetricAt (h.emb.mapsTo (h.axis_mem hq))

lemma push_parallel [ConnectAPI] {S : Set ℝ} {w z : ℝ → V 4} {α : ℝ → N}
    (hs : S ⊆ spanQ a) (hp : (flat 4).ParallelOn c.g (axis H) w S)
    (he : EqOn α (f ∘ axis H) S)
    (hz : EqOn z (fun q => jac (flat 4) N f (axis H q) *ᵥ w q) S) :
    N.ParallelOn g.mat α z S := by
  intro q hq
  obtain ⟨u, hc⟩ := hp q hq
  have hy := h.axis_mem (hs hq)
  have hi := h.emb.toLocalIso
  have hf := hc.map ((hi.cdAt hy).of_le (by decide)) (hi.det _ hy)
    (h.axis_metric (hs hq)) (hi.eventuallyEq_mat hy).symm
  rw [Matrix.mulVec_zero] at hf
  exact ⟨_, hf.congr he hz hq⟩

lemma parallel [ConnectAPI] {S : Set ℝ} {w} (hs : S ⊆ spanQ a)
    (hw : MapsTo (rep D w) S disk) {α : ℝ → N} (he : EqOn α (f ∘ axis H) S) :
    N.ParallelOn g.mat α (fun q => placed f H q (rep D w q)) S := by
  refine h.push_parallel (w := fun q => seed H q (rep D w q)) hs ?_ he (eqOn_refl ..)
  intro q hq
  have hm := hs hq
  refine ⟨_, Mfd.hasCov_flat_iff.mpr ⟨(h.axis_vel hm).hasDerivWithinAt, ?_⟩⟩
  have hd := seed_deriv (h.diff_pd 0 (atPt_mem zero_spanT hm (hw hq)))
  rw [h.carry q hm _ (hw hq)] at hd
  rw [zero_sub]
  exact hd.hasDerivWithinAt

lemma compare [ConnectAPI] [ParallelAPI] [Lor.GeoCore]
    {c' H' f'} (h' : Placement g M σ x v L δ ε a D c' H' f')
    (p : Patch g M σ x D Ω) (hD : 0 ≤ D) :
    EqOn (f ∘ endMap H) (f' ∘ endMap H') (fermiTube a) := by
  have axis_eq : EqOn (f ∘ axis H) (f' ∘ axis H') (spanQ a) :=
    fun _ hq => (h.axis_place hq).trans (h'.axis_place hq).symm
  suffices ∀ q ∈ spanQ a, ∀ z ∈ disk,
      f (endMap H (tx q z)) = f' (endMap H' (tx q z)) by
    intro y hy
    rw [← tx_sp y]
    exact this _ hy.1 _ hy.2
  intro q hq z hz
  let w := width D q • z
  have hw : rep D w q = z := rep_width ..
  have hr : MapsTo (rep D w) (uIcc 0 q) disk := fun _ => rep_mem hD (by rwa [hw])
  have hs : uIcc 0 q ⊆ spanQ a :=
    ordConnected_Ioi.uIcc_subset (zero_spanQ h.a_pos) hq
  have h0 := hr left_mem_uIcc
  have hi := (h.placed_log p h0).trans (h'.placed_log p h0).symm
  have he := (h.parallel hs hr (eqOn_refl ..)).unique
    (h'.parallel hs hr (axis_eq.mono hs)) h.g_reg.reg₂ (fun _ hu => h.axis_metric (hs hu))
    (fun _ hu => (h.cd_axis (hs hu)).cdWithinAt) isPreconnected_uIcc left_mem_uIcc hi
    right_mem_uIcc
  have hq' : f (axis H q) = f' (axis H' q) := axis_eq hq
  simp only [hw] at he
  rw [h.end_place hq hz, h'.end_place hq hz, hq', he]

lemma end_cd {y} (hy : y ∈ fermiTube a) :
    CdAt (flat 4) (flat 4) 1 (endMap H) y :=
  (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr
    (((smooth_endMap h.smooth).contDiffAt ((open_tube a).mem_nhds hy)).of_le (by decide))

lemma compare_metric [ConnectAPI] [ParallelAPI] [Lor.GeoCore] [SurfaceAPI]
    {c' H' f'} (h' : Placement g M σ x v L δ ε a D c' H' f')
    (p : Patch g M σ x D Ω) (hD : 0 ≤ D) :
    EqOn (Coord.pullback (endMap H) c.g) (g.first (flat 4) (f' ∘ endMap H')) (fermiTube a) := by
  intro y hy
  have hp := h.emb.toLocalIso.first_comp (h.end_cd hy) (h.end_maps hy)
  rw [Lor.flat_first] at hp
  exact hp.symm.trans (Lor.first_congr .rfl
    ((h.compare h' p hD).eventuallyEq_of_mem ((open_tube _).mem_nhds hy)))

/-! ### The chart -/

lemma slice [Lor.PathTheory] [Lor.LimitAPI] (hM : g.MG M σ) {y : V 4}
    (hy : y ∈ U δ ε) (hf : f y ∈ range σ) : y 0 = 0 := by
  -- A causal line through y meets the disk. Its image is causal and
  -- can't hit the data surface anywhere else.
  obtain ⟨p, hp, rfl⟩ := h.reg.toGoodOn.exists_line h.reg.isOpen hy
  obtain ⟨t, z, hz, he⟩ := h.cauchy.meets hp
  have hf' : f (p t) ∈ range σ := by
    rw [← he]
    exact ⟨z, (h.seam hz).symm⟩
  have same {a b : ℝ} (hab : a ≤ b)
      (ha : f (p a) ∈ range σ) (hb : f (p b) ∈ range σ) : p a = p b := by
    have hi := h.emb.toLocalIso
    have hc := (hp.causal hab).map hi.mapsTo (fun _ => hi.cdAt_one)
      (fun _ hx _ => (hi.causal_iff hx).mpr)
    exact h.emb.injOn (hp.mem _) (hp.mem _) (hM.cauchy.acausal ha hb hc (.refl hc.right_mem))
  have heq : p 0 = p t :=
    (le_total 0 t).elim (fun ht => same ht hf hf') (fun ht => (same ht hf' hf).symm)
  rw [heq, ← he]
  rfl

lemma chart [Lor.PathTheory] [Lor.LimitAPI] [Lor.GeoCore] [CurvatureAPI]
    [ConnectAPI] [SurfaceAPI]
    (hM : g.MG M σ) (hs : c.gL.Regular ∞ (U δ ε))
    (hw : Witness ζ a D c H)
    (ea : Eff a) (eD : Eff D)
    (ej : Eff (fun (l : Words 4 2) (y : fermiTube a) =>
      pds l.1 (g.first (flat 4) (f ∘ endMap H)) y)) :
    TubeChart g M σ x v L a (width D 0) (f ∘ endMap H) where
  collar := h.a_pos
  scale := width_pos ..
  maps := h.emb.mapsTo.comp h.end_maps
  inj := h.emb.injOn.comp hw.inj h.end_maps
  smooth := by
    have hi := (h.emb.of_le (by decide)).upgrade (by decide) hs hM.toRegular
    exact hi.cd.comp ((cdOn_iff_contDiffOn (flat 4) (flat 4)).mpr
      (smooth_endMap hw.smooth)) h.end_maps
  det y hy := by
    have hi := h.emb.toLocalIso
    rw [jac_comp _ (hi.cdAt_one (h.end_maps hy)) (h.end_cd hy), Matrix.det_mul]
    refine mul_ne_zero (hi.det _ (h.end_maps hy))
      (mulVec_injective_iff_det_ne.mp (fun _ _ he => hw.immersive y hy ?_))
    rwa [jac_mulVec, linChart_symm_flat, linChart_flat, jac_mulVec, linChart_symm_flat,
      linChart_flat] at he
  initial y hy := by
    refine ⟨fun hm => hw.seam_only y hy (h.slice hM (h.end_maps hy) hm), fun he => ?_⟩
    rw [← tx_sp y, he, Function.comp_apply, h.mark_place hy.2]
    exact mem_range_self _
  seam _ hz := h.mark_place hz
  axis q hq := by
    have hq' : q ∈ spanQ a := (neg_neg_of_pos h.a_pos).trans_le hq
    rw [Function.comp_apply, hw.central q hq']
    exact h.axis_place hq'
  ed := ea
  er := by unfold width; effective
  jet := ej
  spatial y hy w hn := by
    rw [h.emb.toLocalIso.first_comp (h.end_cd hy) (h.end_maps hy)]
    exact hw.spatial y hy w hn
  parallel := by
    refine ⟨fun q => (width D q)⁻¹, ?_, inv_mul_cancel₀ (width_pos ..).ne', fun w => ?_⟩
    · unfold width
      simp only [← Real.exp_neg]
      effective
    refine h.push_parallel (Subset.refl (spanQ a)) (hw.frame w) ?_ ?_
    · exact fun q hq => congrArg f (hw.central q hq)
    · intro q hq
      have hy := tx_tube hq zero_disk
      dsimp only
      rw [jac_comp _ (h.emb.toLocalIso.cdAt_one (h.end_maps hy)) (h.end_cd hy),
        ← Matrix.mulVec_mulVec, hw.central q hq]
      congr 1
      rw [jac_mulVec, linChart_symm_flat, linChart_flat]

end Placement

lemma rational_hit {p : ℝ → Prop} (h : ∀ᶠ D in atTop, p D) : ∃ r : ℚ, p r := by
  obtain ⟨d, hd⟩ := h.exists_forall_of_atTop
  obtain ⟨r, hr⟩ := exists_rat_gt d
  exact ⟨r, hd _ hr.le⟩

/-- The record search proves the chart claim, given an actual strong
candidate with speed bound, smoothness and availability of the
Fermi field. -/
public theorem chart [EncodeTheory] [Lor.GeoAPI] [Screen.API] [Lor.PathTheory] [Lor.LimitAPI]
    [SecondAPI] [SurfaceAPI] [Cau.CBG40] [ConnectAPI] [ParallelAPI] [CurvatureAPI]
    (hM : g.MG M σ) (ht : Threshold g M γ j)
    (hδ : 0 < δ) (hC : 1 < C) (eδ : Eff δ) (ej : Eff j) (eC : Eff C) (eK : Eff K)
    (hc : Strong (g.data σ) δ j C c)
    (hspeed : Speed c.g δ K) (hs : c.gL.Regular ∞ (cyl δ)) (hav : Available c)
    (ed : Eff (g.data σ))
    (hf : g.FinalNull M (launch g σ x v) L) (htail : g.SameTail M (launch g σ x v) L γ) :
    ∃ a r F, TubeChart g M σ x v L a r F := by
  obtain ⟨ε, hε, hb⟩ := collar (g.data σ) j C K hδ
  obtain ⟨ζ, ⟨hζ, hζ'⟩, hm⟩ := collar_margin hδ hε
  obtain ⟨a, ha, hav⟩ := hav ζ hζ
  obtain ⟨D, hD, ⟨H, hw⟩, Ω, hp⟩ :=
    rational_hit ((eventually_ge_atTop 0).and (hav.and (patch hM x)))
  have hr : Record (g.data σ) δ j C K ζ a D c H :=
    ⟨hc.toWeak, hw.toTest, hspeed, hw.smooth.of_le (by decide), hw.maps⟩
  have place_all {c' H'} (h : Record (g.data σ) δ j C K ζ a D c' H') :=
    place hM ht hf htail hδ hC hε ha h (hb _ h.toWeak h.speed) hm
  obtain ⟨f, h⟩ := place_all hr
  refine ⟨_, _, _, h.chart hM (hs.mono (isOpen_U _ _) (Cut.sub hδ))
    hw (eff_advise _) (eff_advise _) ?_⟩
  refine read ed eδ ej eC eK (eff_advise _) (eff_advise _) (eff_advise _)
    hδ hC hζ' ha hr hc (hw.smooth.of_le (by decide)) hw.growth ?_
  intro c' H' hr'
  obtain ⟨f', h'⟩ := place_all hr'
  exact h'.compare_metric h hp hD

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ana.Fermi
