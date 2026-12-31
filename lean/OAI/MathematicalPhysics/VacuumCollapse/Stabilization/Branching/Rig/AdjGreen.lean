module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.AdjLP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Integrals
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig

open scoped Names

open_stabilization_methods

/-!
# Gravity as a differential operator; localization

Ptor includes a left mask, so it is self-adjoint only when one argument
lies in the heart. We also need to move it by parts against global tests;
then the mask ends up on the right of the gravity operator. This is how we
can use weak tests on the cylinder.

We also set up the energy assumptions for our commutator problem
and show that small energy on a plateau of each patch implies
small energy everywhere (`Hall.restore`).
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Adj
open scoped Extensions.Matrix SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Adj

open SmoothBranching.Ultra Filter Set
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances.Elementwise SmoothBranching.Rig.Adj.Speed

sb_fix_matrix

open SmoothBranching.Rig.Zoom SmoothBranching.Render SmoothBranching.Render.Gravity SmoothBranching.Cyl SmoothBranching.WJ SmoothBranching.EAlg SmoothBranching.Micro MeasureTheory SmoothBranching.Rig.Spaces

/-- Use sheets as real and imaginary parts. -/
def partMap (j : Fin 2) : CV →L[ℝ] RV := if j = 0 then re else im

def sheet (j : Fin 2) (u : Adj.Vec) : Tensor := fun x => partMap j (u x)

lemma inner_eq (v w : CV) : ⟪v, w⟫ = ∑ j, partMap j v ⬝ᵥ partMap j w := by
  simp [cv_inner, Fin.sum_univ_two, partMap]

lemma part_cx (j : Fin 2) (A : RM) (v : CV) :
    partMap j (cx A v) = A *ᵥ partMap j v := by
  unfold partMap
  split <;> simp

lemma sheet_cd {u : Adj.Vec} {n : ℕ∞ω} (h : ContDiff ℝ n u) (j : Fin 2) :
    ContDiff ℝ n (sheet j u) :=
  (partMap j).contDiff.comp h

/-- Sufficient regularity for a differential operator. -/
structure Firm (v : Adj.Vec) : Prop where
  per : TPer v
  cd : ContDiff ℝ 2 v

lemma Firm.ok {v : Adj.Vec} (h : Firm v) : FieldOK v :=
  ⟨h.per, h.cd.continuous⟩

structure Solid (P : Adj.Op) : Prop where
  coeff (l : Wd) : FieldOK (P.c l)

lemma Solid.run {P : Adj.Op} (h : Solid P) {v : Adj.Vec} (hv : Firm v) :
    FieldOK (P.run v) where
  per x n := by simp only [Op.run, (h.coeff _).per x n, (hv.per.pds _) x n]
  cont := (P.cd_run (n := 0) (fun l => contDiff_zero.mpr (h.coeff l).cont)
    (by simpa using hv.cd)).continuous

structure GravityData (g : Tensor) (B : BlockField) : Prop extends Solid (Ptor g B) where
  good : Good g
  metric : IsCd 2 g
  block : IsCd 2 B

/-- Density factor that makes gravity self-adjoint in Lebesgue measure. -/
def den (x : X4) := (rad x)⁻¹ ^ 2
def innerDen (x : X4) := innerMask x * den x

section
variable [Gravity.API] {g : Tensor} {B : BlockField} {x : X4}
  (h : GravityData g B) {v : Adj.Vec}

include h in
open Matrix in
lemma runRaw_eq (hv : ContDiff ℝ 2 v) (j : Fin 2) :
    partMap j ((Op.mk (raw g B)).run v x) =
      innerDen x • lin g B (sheet j v) x := by
  unfold innerDen lin
  by_cases hx : x ∈ middle
  · have hp := middle_ann hx
    have e := ann_ne hp
    rw [Pi.add_apply, Gravity.API.lin_expand e (det_ne_of_good h.good e)
      (h.block.contDiffAt e) (sheet_cd hv j).contDiffAt]
    have eq (l : Wd) : partMap j (pds l.l v x) = pds l.l (sheet j v) x :=
      (pds_clm_comp _ (hv.contDiffAt.of_le l.ord_le)).symm
    simp only [Op.run, raw, pack, CM.smul_apply, map_neg, map_sum, map_smul, part_cx, eq]
    rw [Wd.sum]
    simp [Wd.co, Wd.len, Wd.l, pds_cons, gmatrix, rj2, scaleJet2, rj1, rpd, den,
      smul_sub, smul_neg, Finset.smul_sum, mulVec_smul, smul_smul]
    have rp := ann_rad hp
    simp only [show innerMask x * (rad x ^ 2)⁻¹ * rad x ^ 2 = innerMask x by field_simp,
      show innerMask x * (rad x ^ 2)⁻¹ * rad x = innerMask x * (rad x)⁻¹ by field_simp]
    rfl
  · simp [Op.run, raw, pack, (inner_cut.off hx).eq_of_nhds]

include h in
lemma run_eq (hv : Firm v) (j : Fin 2) :
    partMap j ((Ptor g B).run v x) =
      innerDen (wrap x) • lin g B (sheet j v) (wrap x) := by
  rw [← runRaw_eq h hv.cd j]
  simp only [Ptor, Op.run, wrapFun, tPer_wrap (hv.per.pds _) x]

end

lemma integrable_base {u : X4 → ℝ} (hs : Cyl.Short u) (hc : Continuous (wrapFun u)) :
    Integrable u := by
  refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun x => ?_) hs.compact
  by_cases hx : x ∈ tsupport u
  · have hn := (mem_closedBall_zero_iff.mp (hs.tsupp hx)).trans_lt
      (by norm_num : (1/4:ℝ) < 3/4)
    apply hc.continuousAt.congr
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn)] with y hy
    exact hs.wrap_eq hy
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

lemma mint_wrap {u : X4 → ℝ} (hs : Cyl.Short u) (hc : Continuous (wrapFun u)) :
    mint tvol (wrapFun u) = mint volume u := by
  have hi := integrable_base hs hc
  rw [mint_eq (integrable_tvol hc), mint_eq hi, ← hs.periodSum_eq]
  exact integral_periodSum hi

section

variable {g : Tensor} {B : BlockField} {u v : Adj.Vec}

/-- Pairing with the Euclidean field operator on the right. -/
def floorPair (g : Tensor) (B : BlockField) (u v : Tensor) :=
  mint volume fun x => den x * (u x ⬝ᵥ lin g B v x)

def mute (u : Tensor) : Tensor := fun x => innerMask x • u x

variable [Gravity.API] (h : GravityData g B)
include h

def floorFn (g : Tensor) (B : BlockField) (j : Fin 2) (u v : Adj.Vec) (x : X4) :=
  den x * (mute (sheet j u) x ⬝ᵥ lin g B (sheet j v) x)

lemma floor_aux (hu : FieldOK u) (hv : Firm v) (j : Fin 2) :
    Integrable (floorFn g B j u v) ∧
      mint tvol (fun x => partMap j (u x) ⬝ᵥ partMap j ((Ptor g B).run v x)) =
        floorPair g B (mute (sheet j u)) (sheet j v) := by
  let F := floorFn g B j u v
  have e : wrapFun F = fun x => partMap j (u x) ⬝ᵥ partMap j ((Ptor g B).run v x) := by
    ext x
    simp only [wrapFun, F, floorFn, run_eq h hv, mute, dotProduct_smul, smul_dotProduct,
      sheet, tPer_wrap hu.per, smul_eq_mul, innerDen]
    ring
  have hs : Cyl.Short F := by
    intro x hx
    by_cases hm : x ∈ middle
    · exact (ann_norm (middle_ann hm)).le
    · exact (hx (by simp [F, floorFn, mute, (inner_cut.off hm).eq_of_nhds])).elim
  have hc : Continuous (wrapFun F) :=
    e ▸ ((partMap j).continuous.comp hu.cont).dotProduct
      ((partMap j).continuous.comp (h.run hv).cont)
  rw [← e]
  exact ⟨integrable_base hs hc, mint_wrap hs hc⟩

lemma pair_run (hu : FieldOK u) (hv : Firm v) :
    tp u ((Ptor g B).run v) =
      ∑ j, floorPair g B (mute (sheet j u)) (sheet j v) := by
  simp only [tp_def, inner_eq, mint_sum, (floor_aux h hu hv _).2]

end

section
open SmoothBranching.Extensions
variable {g : Tensor} {B : BlockField} {u v : Tensor} {x : X4}

lemma mute_zero (hx : x ∉ middle) : mute u =ᶠ[𝓝 x] 0 := by
  filter_upwards [inner_cut.off hx] with y hy
  simp [mute, hy]

lemma mute_eq (hx : x ∈ heart) : mute u =ᶠ[𝓝 x] u := by
  filter_upwards [inner_cut.on_ hx] with y hy
  simp [mute, hy]

lemma mute_cd {n : ℕ∞ω} (hu : ContDiff ℝ n u) (hn : n ≤ ∞) :
    ContDiff ℝ n (mute u) :=
  (inner_cut.smooth.of_le hn).smul hu

lemma lin_congr (e : u =ᶠ[𝓝 x] v) : lin g B u x = lin g B v x := by
  simp only [lin, Pi.add_apply, gravLin_congr (.refl _ _) e, add_right_inj]
  exact gaugeZ_congr (.refl _ _) (e.eventuallyEq_nhds.mono fun _ h => gaugeC_congr (.refl _ _) h)

lemma lin_zero : lin g B 0 x = 0 := by
  rw [lin, (gravLin_linear g).zero, (gaugeC_linear B).zero, (gaugeZ_linear B).zero, add_zero]
  rfl

lemma lin_vanish (e : u =ᶠ[𝓝 x] 0) : lin g B u x = 0 :=
  (lin_congr e).trans lin_zero

lemma middle0 : (0:X4) ∉ middle := fun e => ann_ne (middle_ann e) rfl

lemma pd_mint {u : X4 → ℝ} (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) (i : Ix4) :
    mint volume (pd i u) = 0 := by
  rw [mint_eq, cyl_integral_pd i hu hs]
  exact (hu.pd i (m := 0) (by simp)).continuous.integrable_of_hasCompactSupport (hs.fderiv_apply ℝ _)

lemma floor_comm [Gravity.API] (h : GravityData g B)
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    floorPair g B (mute u) v = floorPair g B v (mute u) := by
  have hk : IsCd 2 (mute u) :=
    ⟨(mute_zero middle0).eq_of_nhds, fun _ => (mute_cd hu (by decide)).contDiffAt⟩
  have hj : IsCd 2 (puncture v) := isCd_puncture fun _ _ => hv.contDiffAt
  obtain ⟨F, hF, hZ, hE⟩ := Gravity.API.green h.good h.metric h.block hj hk
  have hz {x} (hx : x ∉ middle) (i) := hZ x (.inr (mute_zero hx)) i
  have ha (i) : Annular (F i) := ⟨_, ring_compact .., middle0, fun _ hn => by_contra fun e => hn (hz e i)⟩
  apply sub_eq_zero.mp
  rw [floorPair, floorPair, ← mint_sub]
  trans mint volume (fun x => ∑ i, pd i (F i) x)
  · refine mint_congr _ fun x => ?_
    by_cases hx : x = 0
    · subst x
      simp only [den, rad_zero, inv_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_self]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have e : F i =ᶠ[𝓝 0] fun _ => 0 :=
        (eventually_mem_set.mpr ((ring_compact ..).isClosed.isOpen_compl.mem_nhds middle0)).mono fun _ hy => hz hy i
      rw [e.pd_eq, pd_const]
    have e : puncture v =ᶠ[𝓝 x] v := (eventually_ne_nhds hx).mono fun _ hy => puncture_eq _ hy
    rw [← mul_sub, ← lin_congr e, ← puncture_eq v hx]
    simp only [lin, Pi.add_apply, hE x hx, den]
    have rp := rad_pos hx
    field_simp
  · rw [mint_sum]
    exact Finset.sum_eq_zero fun i _ => pd_mint ((ha i).contDiff (hF i)) (ha i).compact i

end

lemma move [Gravity.API] {g : Tensor} {B : BlockField} (h : GravityData g B)
    {u v : Adj.Vec} (hu : Firm u) (hv : Firm v)
    (hs : ∀ x, wrap x ∉ heart → u x = 0) :
    tp v ((Ptor g B).run u) = tp u ((Ptor g B).run v) := by
  rw [pair_run h hv.ok hu, pair_run h hu.ok hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [floor_comm h (sheet_cd hu.cd j) (sheet_cd hv.cd j)]
  refine mint_congr _ fun x => ?_
  by_cases hx : x ∈ heart
  · rw [lin_congr (mute_eq hx), (mute_eq hx).eq_of_nhds]
  by_cases hm : x ∈ middle
  · have hn : ‖x‖ < 1/2 := (ann_norm (middle_ann hm)).trans (by norm_num)
    have e : sheet j u =ᶠ[𝓝 x] 0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hn),
        (ring_compact ..).isClosed.isOpen_compl.mem_nhds hx] with y hy h'
      simp [sheet, hs y (by rwa [wrap_eq hy])]
    have f : mute (sheet j u) =ᶠ[𝓝 x] 0 := by
      filter_upwards [e] with y hy
      simp [mute, hy]
    simp [lin_vanish e, lin_vanish f]
  simp [lin_vanish (mute_zero hm), (mute_zero hm).eq_of_nhds]

lemma exists_core {x : X4} (hx : x ≠ 0) :
    ∃ j : ℤ, dy j x ∈ ring (1/32) (1/16) := by
  obtain ⟨m, hm⟩ := exists_dy_mem_band hx (shift (-5)) zero_lt_one
  rw [mul_one, ← shift_add, mem_band_iff, exp_shift, exp_shift] at hm
  refine ⟨m, ?_⟩
  rw [mem_ring]
  norm_num at hm ⊢
  exact hm

section
variable [Zoom] [Depth] {a : Atlas} {c : Adj.Mode} {d : Hy Profile}

lemma Valid.good [Early] (h : Valid a) : Ev (Good a.metField) := by
  have g : Ev (∀ j x, x ∈ ann → Lor (a.metField (dy j x))) :=
    ev_forall.mpr fun j => ev_forall.mpr fun _ => ev_imp.mpr fun hx => (h.sound j).lor_g hx
  filter_upwards [g] with _ g
  intro x hx
  obtain ⟨j, hj⟩ := exists_core hx
  have ha : dy j x ∈ ann := ring_mono (by norm_num) (by norm_num) hj
  simpa only [dy_neg_dy] using! g (-j) _ ha

variable [Early] [Slow] [Gravity.API]

lemma Sound.P_cd (h : Sound c d) :
    Ev (∀ l, ContDiff ℝ 202 (d.P.c l)) := by
  refine eventually_all.mpr fun l => ?_
  simp only [contDiff_iff_contDiffAt]
  apply ev_forall.mpr
  intro x
  filter_upwards [(h.delta_c l x).cd, (h.base_c l x 202).cd] with _ g f
  simpa only [sub_add_cancel] using! g.add f

lemma Valid.gravity (h : Valid a) (i : Hy ℤ) :
    Ev (GravityData (a.atIndex i).g (a.atIndex i).B) := by
  have hs := h.sound i
  filter_upwards [hs.P_cd, h.good, hs.metricCd, hs.cd_block 2] with _ hp hg hd hb
  refine ⟨⟨fun l => ⟨Ptor_period _ _ _, (hp l).continuous⟩⟩, ?_, hd, hb⟩
  intro x hx
  exact hg (dy i x) (by change dy i x ≠ 0; simpa using (show x ≠ 0 from hx))

end

/-! ## Test periodization -/

def outerDen (x : X4) := outerMask x * den x
def outerOpp (x : X4) := outerMask x * rad x ^ 2

lemma test_mul {η f : X4 → ℝ} (h : TestMask η) (hf : ∀ x, x ≠ 0 → ContDiffAt ℝ ∞ f x) :
    TestMask (fun x => η x * f x) :=
  ⟨h.mul_off hf, tsupport_mul_subset_left.trans h.supp⟩

lemma den_cd (x : X4) (hx : x ≠ 0) : ContDiffAt ℝ ∞ den x :=
  ((contDiffAt_rad hx).inv (rad_pos hx).ne').pow _

lemma outerDen_test : TestMask outerDen := test_mul outer_cut.testMask den_cd
lemma innerDen_test : TestMask innerDen := test_mul inner_cut.testMask den_cd
lemma outerOpp_test : TestMask outerOpp :=
  test_mul outer_cut.testMask (fun _ hx => (contDiffAt_rad hx).pow _)

/-- Merge sheets. -/
def mix (z : Sheets) : Adj.Vec := fun x => inc (z 0 x) + I • inc (z 1 x)

/-- Localized cylinder field. -/
def Z (z : Sheets) (i : ℤ) : Adj.Vec := Cyl.look i outerDen (mix z)

structure NiceTest (p : ℕ) (a : Circle) (z : Sheets) : Prop where
  cd (j) : IsCd ∞ (z j)
  twist : Twists p a z

section
variable {p : ℕ} {a : Circle} {z : Sheets} {x : X4}

@[simp] lemma part_mix (j : Fin 2) : partMap j (mix z x) = z j x := by
  fin_cases j <;> simp [mix, partMap]

lemma mix_cd (hz : ∀ j, IsCd ∞ (z j)) : IsCd ∞ (mix z) where
  at_zero := by simp [mix, (hz _).at_zero]
  contDiffAt hx :=
    (inc.contDiff.contDiffAt.comp _ ((hz 0).contDiffAt hx)).add
      ((inc.contDiff.contDiffAt.comp _ ((hz 1).contDiffAt hx)).const_smul _)

lemma Z_per (z : Sheets) (i : ℤ) : TPer (Z z i) := by
  rw [Z, Cyl.look_def]
  exact tPer_wrapFun _

lemma NiceTest.smooth (hz : NiceTest p a z) (i : ℤ) : ContDiff ℝ ∞ (Z z i) :=
  contDiff_look outerDen_test.toMask le_rfl i (mix_cd hz.cd)

lemma NiceTest.firm (hz : NiceTest p a z) (i : ℤ) : Firm (Z z i) :=
  ⟨Z_per _ _, (hz.smooth i).of_le (by decide)⟩

lemma Z_off (hx : wrap x ∉ shell) (i : ℤ) : Z z i x = 0 := by
  simp [Z, Cyl.look_def, wrapFun, outerDen, (outer_cut.off hx).eq_of_nhds]

lemma Z_eq (hx : x ∈ ann) (i : ℤ) : Z z i x = outerDen x • mix z (dy i x) := by
  simp [Z, Cyl.look_def, wrapFun, ann_wrap hx]

lemma Z_step (hz : NiceTest p a z) (i : ℤ) : Z z (i+p) = (a:ℂ) • Z z i := by
  have e (y : X4) : mix z (dy p y) = (a:ℂ) • mix z y := by
    simp only [mix, ← recenter_apply, hz.twist _, cscale_apply, Fin.sum_univ_two, Pi.add_apply]
    apply cv_ext <;> simp [re_smul, im_smul, cscaleMat, sub_eq_add_neg]
  ext x
  rw [add_comm]
  simp only [Z, Cyl.look_def, wrapFun, Pi.smul_apply, dy_add, e]
  exact smul_comm ..

end

def tuck (i : ℤ) (η : X4 → ℝ) (v : Adj.Vec) : Sheets :=
  fun j => patch i η (sheet j v)

def offer (p : ℕ) (a : Circle) (i : ℤ) (η : X4 → ℝ) (v : Adj.Vec) : Sheets :=
  twistSum p a (tuck i η v)

section
variable {p : ℕ} {a : Circle} {i : ℤ} {η : X4 → ℝ} {z : Sheets} {v : Adj.Vec}

lemma tuck_cd (h : TestMask η) {n : ℕ∞ω} (hn : n ≤ ∞) (hv : ContDiff ℝ n v) (j) :
    IsCd n (tuck i η v j) :=
  isCd_patch (h.isCd.of_le hn) _ (sheet_cd hv j)

lemma tuck_ann (h : TestMask η) (j) : Annular (tuck i η v j) :=
  h.annular.patch i _

lemma offer_test (hp : 0 < p) (h : TestMask η) (hv : ContDiff ℝ ∞ v) :
    NiceTest p a (offer p a i η v) :=
  ⟨isCd_twistSum hp _ (tuck_ann h) (tuck_cd h le_rfl hv),
    twists_twistSum hp _ (tuck_ann h)⟩

lemma unfold_test (hp : 0 < p) (hz : NiceTest p a z)
    {w : Sheets} (hw : ∀ j, CCpt (w j)) (i : ℤ) :
    testPair p z (twistSum p a w) =
      mint volume (fun x => ∑ j, cylDens x * (z j (dy i x) ⬝ᵥ w j (dy i x))) := by
  let F := fun x => ∑ j, z j x ⬝ᵥ w j x
  trans cInt F
  · unfold testPair F
    simpa only [dotProductB_apply] using pInt_pair_twistSum (v := w) hp dotProductB hz.twist (fun j => (hz.cd j).of_le (by decide))
      (fun j => (hw j).annular) (fun j => (hw j).isCd)
  have hF : CCpt F := by
    unfold F; rw [← Finset.sum_fn]
    exact .sum fun j _ => CCpt.bilin_right dotProductB (hz.cd j) (hw j)
  rw [← cInt_recenter i, cInt, ← mint_eq (hF.recenter i).dens.integrable]
  simp only [recenter_apply, F, smul_eq_mul, Finset.mul_sum]

lemma outerOpp_id (x : X4) : cylDens x * outerOpp x = outerDen x := by
  by_cases hx : x = 0
  · simp [hx, cylDens, outerDen, den]
  have rp := rad_pos hx
  unfold cylDens outerOpp outerDen den
  field_simp

lemma pair_low (hp : 0 < p) (hz : NiceTest p a z) (hv : Firm v) :
    tp (Z z i) v = testPair p z (offer p a i outerOpp v) := by
  let F := fun x => ⟪outerDen x • mix z (dy i x), v x⟫
  have hs : Cyl.Short F := by
    intro x hx
    by_cases h : x ∈ shell
    · exact (ann_norm (shell_ann h)).le
    · exact (hx (by simp [F, outerDen, (outer_cut.off h).eq_of_nhds])).elim
  have e : wrapFun F = fun x => ⟪Z z i x, v x⟫ := by
    funext x
    simp [F, Z, Cyl.look_def, wrapFun, tPer_wrap hv.per]
  have hc : Continuous (wrapFun F) := e ▸ (hz.smooth i).continuous.inner hv.ok.cont
  rw [tp_def, ← e, mint_wrap hs hc, offer, unfold_test hp hz _ i]
  · refine mint_congr _ fun x => ?_
    simp [F, inner_eq, tuck, patch_apply, dy_neg_dy, smul_dotProduct, dotProduct_smul,
      sheet, ← mul_assoc, outerOpp_id]
  · exact fun j => (tuck_ann outerOpp_test j).ccpt (tuck_cd outerOpp_test (by decide) hv.cd j)

variable {g : Tensor} {B : BlockField}

lemma lin_recenter (i : ℤ) (g : Tensor) (B : BlockField) (v : Tensor) :
    lin (recenter i g) (recenter i B) (recenter i v) = recenter i (lin g B v) := by
  let s := (2:ℝ)^i
  change lin (dilate s g) (dilate s B) (dilate s v) = dilate s (lin g B v)
  have hs : 0 < s := by unfold s; positivity
  rw [lin, lin, gravLin_dilate hs, gaugeC_dilate hs, gaugeZ_dilate hs, map_add]

lemma lin_smul (g : Tensor) (B : BlockField) (c : ℝ) (v : Tensor) :
    lin g B (c • v) = c • lin g B v := by
  rw [lin, lin, (gravLin_linear _).smul, (gaugeC_linear _).smul, (gaugeZ_linear _).smul, smul_add]

lemma period_lin (hb : IsCd 2 B) (he : Echo p g) (hf : Echo p B) :
    PeriodOp 2 p (lin g B) where
  at_zero _ := by simp [lin]
  congr _ _ _ e := lin_congr e
  map_add hu hv := by
    have h {u} (d : IsCd 2 u) : IsCd 1 (gaugeC B u) := gaugeC_isCd hb d
    simp only [lin, (gravLin_linear _).add hu hv,
      (gaugeC_linear _).add (hu.of_le (by decide)) (hv.of_le (by decide)),
      (gaugeZ_linear _).add (h hu) (h hv)]
    exact add_add_add_comm ..
  map_smul c _ := lin_smul ..
  comm _ := by
    rw [← lin_recenter, show recenter (p:ℤ) g = g from funext he,
      show recenter (p:ℤ) B = B from funext hf]

lemma lin_cd (hd : Good g) (hg : IsCd 2 g) (hb : IsCd 2 B) {u : Tensor} (hu : IsCd 2 u) :
    IsCd 0 (lin g B u) :=
  (gravLin_isCd hd hg hu).add (gaugeZ_isCd (hb.of_le (by decide)) (gaugeC_isCd hb hu))

lemma pair_lin [Gravity.API] (hp : 0 < p) (hz : NiceTest p a z) (hv : Firm v)
    (hd : Good g) (hg : IsCd 2 g) (hb : IsCd 2 B) (he : Echo p g) (hf : Echo p B)
    (h : GravityData (recenter i g) (recenter i B)) :
    tp v ((Ptor (recenter i g) (recenter i B)).run (Z z i)) =
      testPair p z (fun j => lin g B (offer p a i innerMask v j)) := by
  let w := tuck i innerMask v
  have hc : ∀ j, IsCd 2 (w j) := tuck_cd inner_cut.testMask (by decide) hv.cd
  have hs : ∀ j, Annular (w j) := tuck_ann inner_cut.testMask
  have ho := period_lin hb he hf
  have hw (j) : CCpt (lin g B (w j)) :=
    ⟨ho.annular (hc j) (hs j), lin_cd hd hg hb (hc j)⟩
  change _ = testPair p z (fun j => lin g B (twistSum p a w j))
  rw [funext (ho.map_twistSum hp a hs hc), unfold_test hp hz hw i, mint_sum,
    pair_run h hv.ok (hz.firm i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [floor_comm h (sheet_cd hv.cd j) (sheet_cd (hz.firm i).cd j)]
  refine mint_congr _ fun x => ?_
  have e : recenter i (w j) = mute (sheet j v) := by
    funext y
    simp [w, tuck, mute, recenter_apply, patch_apply, dy_neg_dy]
  rw [← recenter_apply i (lin _ _ _), ← lin_recenter, e]
  by_cases hx : x ∈ middle
  · simp [sheet, Z_eq (middle_ann hx), outerDen, (outer_cut.on_ hx).eq_of_nhds,
      smul_dotProduct, den, cylDens, ← mul_assoc, ← mul_inv, ← pow_add]
  · simp [lin_vanish (mute_zero hx)]

end

lemma pair_change [Gravity.API] {g g₀ : Tensor} {B : BlockField} {u v : Adj.Vec}
    (h : GravityData g B) (h₀ : GravityData g₀ B) (hu : FieldOK u) (hv : Firm v) :
    tp u ((Ptor g B).run v) - tp u ((Ptor g₀ B).run v) =
      ∑ j, changePair innerDen g₀ g (sheet j u) (sheet j v) := by
  rw [pair_run h hu hv, pair_run h₀ hu hv, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change mint volume (floorFn g B j u v) - mint volume (floorFn g₀ B j u v) = _
  rw [← mint_sub, mint_eq, changePair]
  · congr; ext
    simp only [floorFn, lin, Pi.add_apply, ← mul_sub, ← dotProduct_sub,
      add_sub_add_right_eq_sub, mute, smul_dotProduct, smul_eq_mul, innerDen]
    ring
  · exact (floor_aux h hu hv j).1.sub (floor_aux h₀ hu hv j).1

/-! ## Localization of window energies -/

lemma psi_band {u : Adj.Vec} (hu : FieldOK u) {k} (hk : 1 ≤ k) : Band 3 k (psi k u) := by
  rw [psi_filter hu hk]
  exact (psi_nice hk).band hu (fun _ => psi_supp hk)

lemma dyad_band {u : Adj.Vec} (hu : FieldOK u) {k} (hk : 1 ≤ k) : Band 3 k (dyad k u) := by
  rw [dyad_filter hu hk]
  exact (dyad_nice hk).band hu (fun _ => dyad_supp hk)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Spaces.Band.firm {u : Adj.Vec} {C k} (hu : Band C k u) :
    Firm u := ⟨hu.per, hu.smooth.of_le (by decide)⟩

def target (σ : ℝ → ℝ) (k : ℝ) := (√k * σ k)⁻¹

/-- Data on a single torus. -/
structure Seat where
  d : Profile
  u : Adj.Vec
  w : Window

def Seat.aim (s : Seat) := target s.w.σ

section

variable [Zoom] [Depth]

def row (a : Atlas) (w : Hy Window) (z : Hy Sheets) : Hy (ℤ → Seat) :=
  fun i => ⟨a.atIndex i, Z z i, w⟩

structure Quiet (c : Adj.Mode) (s : Hy Seat) : Prop where
  data : Sound c s.d
  window : LiveRange c s.w
  gravity : Ev (GravityData s.d.g s.d.B)
  room : Room s.aim s.u
  active {k : Hy ℝ} : Active s.w k →
    mass s.d.W (psi k s.u) ≲[subp] s.aim k
  border {k : Hy ℝ} : Border s.w k →
    mass s.d.W (psi k s.u) ≲[subp] s.aim k / (c.E + c.L k)

structure Hall (a : Atlas) (w : Hy Window) (z : Hy Sheets) : Prop where
  valid : Valid a
  window : LiveRange a.c w
  nice : Ev (NiceTest a.p a.twist z)
  quiet (i : Hy ℤ) : Quiet a.c (row a w z i)

variable {c : Adj.Mode} {s : Hy Seat} {k j : Hy ℝ}

structure Session (c : Adj.Mode) (s : Hy Seat) (k : Hy ℝ) : Prop extends Quiet c s where
  on_ : Active s.w k

namespace Session

variable (h : Session c s k)
include h

lemma stage : Stage c s.d s.w k := ⟨h.data, h.window, h.on_⟩
lemma kp : Ev (0 < k) := h.on_.pos

lemma high : c.High k := h.stage.high

lemma k1 : Ev (1 ≤ k) := h.high.one
lemma big (a : ℝ) : Ev (a < k) := by ugrow [h.kp, h.high.huge]
lemma sp : Ev (0 < s.w.σ k) := h.stage.sp
lemma ok : Ev (FieldOK s.u) := h.room.ok
lemma shift (hp : Ev (0 < j)) (he : j ≐ k) : Session c s j :=
  ⟨h.toQuiet, h.on_.shift hp he⟩

lemma aimSame (hp : Ev (0 < j)) (he : j ≐ k) : s.aim j ≐[subp] s.aim k :=
  h.room.rate.same (h.shift hp he).k1 h.k1 (by ugrow [he])

lemma psiBand : Ev (Band 3 k (psi k s.u)) :=
  (h.ok.and h.k1).mono fun p => psi_band p.1 p.2

lemma psiOK : Ev (FieldOK (psi k s.u)) := h.psiBand.mono Spaces.Band.ok

lemma dyadBand : Ev (Band 3 k (dyad k s.u)) :=
  (h.ok.and h.k1).mono fun p => dyad_band p.1 p.2

lemma dyadOK : Ev (FieldOK (dyad k s.u)) := h.dyadBand.mono Spaces.Band.ok

lemma QBand : Ev (Band (8*Qc) k (Q k s.u)) :=
  (h.ok.and h.k1).mono fun p => Q_band p.1 p.2

lemma QOK : Ev (FieldOK (Q k s.u)) := h.QBand.mono Spaces.Band.ok

lemma orbit_at (i : ℤ) : Session c s (orbit k i) :=
  h.shift (h.kp.mono fun _ => by unfold orbit; positivity) (orbit_same ..)

variable [Early] [Slow]

lemma Wk (x : Hy X4) : s.d.W x ≲[subp] k := by
  tempoB [h.data.Wsmall x, c.δpos, h.high.high]

variable [TorAPI]

lemma dya : mass s.d.W (dyad k s.u) ≲[subp] s.aim k :=
  (dya_mass h.k1 h.stage.temp_sub _).trans (h.active h.on_)

lemma wide : mass s.d.W (Q k s.u) ≲[subp] s.aim k := by
  obtain ⟨j, hj, he, hm⟩ := Q_mass (h.big _) h.stage.temp_sub h.ok
  have g := h.shift (by ugrow [hj]) he
  exact hm.trans ((g.active g.on_).trans (h.aimSame g.kp he).1)

lemma dya_edge (hb : Border s.w k) :
    mass s.d.W (dyad k s.u) ≲[subp] s.aim k / (c.E + c.L k) :=
  (dya_mass h.k1 h.stage.temp_sub _).trans (h.border hb)

lemma wide_edge (hb : Border s.w k) :
    mass s.d.W (Q k s.u) ≲[subp] s.aim k / (c.E + c.L k) := by
  obtain ⟨j, hj, he, hm⟩ := Q_mass (h.big _) h.stage.temp_sub h.ok
  have g := h.shift (by ugrow [hj]) he
  refine hm.trans ((g.border (hb.shift g.kp he)).trans ?_)
  ugrow [h.aimSame g.kp he, c.L_same g.kp h.kp (by ugrow [he]),
    c.Lpos g.kp, c.Lpos h.kp, c.E_tick]

end Session

end

/-! ## Dilation for short functions -/

section

def zoom (F : X4 → ℝ) : Weight := fun x => F ((4:ℝ) • x)

lemma zoom_short {F : Weight} (hs : Cyl.Short F) : Cyl.Short (zoom F) := by
  intro x hx
  have h := hs (x := (4:ℝ) • x) hx
  rw [norm_smul] at h
  norm_num at h
  linarith

lemma wrap_integral {F u : Weight} (hs : Cyl.Short F) (hc : Continuous u) (e : wrapFun F = u) :
    ∫ x, u x ∂tvol = ∫ x, F x := by
  subst u
  rw [← hs.periodSum_eq]
  exact integral_periodSum (integrable_base hs hc)

lemma zoom_integral {F u v : Weight} (hs : Cyl.Short F)
    (hc : Continuous u) (e : wrapFun F = u)
    (hd : Continuous v) (z : wrapFun (zoom F) = v) :
    ∫ x, u x ∂tvol = 4^4 * ∫ x, v x ∂tvol := by
  rw [wrap_integral hs hc e, wrap_integral (zoom_short hs) hd z]
  unfold zoom
  rw [Measure.integral_comp_smul_of_nonneg]
  · simp [X4]
  · norm_num

lemma cov1 : Covering 1 := ⟨one_pos, 1, by simp⟩
lemma cov4 : Covering 4 := ⟨by norm_num, 4, by norm_num⟩

variable {G : Type} {t : ℝ}

@[simp] lemma pull1 (u : X4 → G) : Adj.pull 1 0 u = u := by
  ext; simp [Adj.pull, cover]

lemma wrap_pull [TopologicalSpace G] {u : X4 → G} (hu : FieldOK u) (ht : Covering t) (x : X4) :
    u (t • wrap x) = Adj.pull t 0 u x := by
  rw [← tPer_wrap (hu.pull ht 0).per x]
  simp [Adj.pull, cover]

lemma FieldOK.veil {u : Adj.Vec} (hu : FieldOK u) {m} (hm : FieldOK m) :
    FieldOK (Adj.veil m u) := hm.smul hu

lemma zoom_mass {u : Adj.Vec} {m W : Weight}
    (hu : FieldOK u) (hw : FieldOK W) (hp : ∀ x, 0 ≤ W x)
    (hs : Cyl.Short m) (hc : FieldOK (wrapFun m)) (hd : FieldOK (wrapFun (zoom m))) :
    mass W (veil (wrapFun m) u) =
      16 * mass (Adj.pull 4 0 W) (veil (wrapFun (zoom m)) (Adj.pull 4 0 u)) := by
  apply (sq_eq_sq₀ (mass_nonneg ..) (mul_nonneg (by norm_num) (mass_nonneg ..))).mp
  have ha := hu.veil hc
  have hb := (hu.pull cov4 0).veil hd
  have hv := hw.pull cov4 0
  rw [mass_sq hw hp ha, mul_pow, mass_sq hv (fun _ => hp _) hb, show (16:ℝ)^2=4^4 by norm_num]
  let F := fun x => W x * ‖m x • u x‖ ^ 2
  apply zoom_integral (F := F) ?_ (hw.cont.mul (ha.cont.norm.pow _)) ?_
    (hv.cont.mul (hb.cont.norm.pow _))
  · ext
    simp [F, wrapFun, zoom, veil, wrap_pull hw cov4, wrap_pull hu cov4]
  · exact hs.of_vanish (fun _ h => by simp [F, h])
  · ext
    simp [F, wrapFun, veil, tPer_wrap hw.per, tPer_wrap hu.per]

end

/-! ## From restricted energy back to full energy

Use Part at three scales, then exhibit the localized fields at two
recenterings as equal after pulling by integer dilations and masking.
The same is then approximately true after band-pass, by the torus
localization lemma.
-/

namespace Local

def span (j : ℤ) := (2:ℝ)^j
def stride (j : ℤ) := 4 * span j
def label (j : ℤ) (x : X4) := farMask x * part (dy j x)
def alt (j : ℤ) (x : X4) := span j^2 * (outerMask x * label j x)

lemma stride_pos (j : ℤ) : 0 < stride j := by unfold stride span; positivity
lemma stride_cover (j : ℤ) (h : -2 ≤ j) : Covering (stride j) := by
  obtain ⟨m, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 2+j by omega)
  refine ⟨stride_pos _, 2^m, ?_⟩
  rw [stride, span, show (4:ℝ)=2^(2:ℤ) by norm_num, ← zpow_add₀ (by norm_num), e]
  simp

lemma stride_dy (j : ℤ) (x : X4) :
    dy j ((4:ℝ) • x) = stride j • x := by
  change span j • 4 • x = _
  rw [stride, mul_comm, smul_smul]

lemma label_short (j : ℤ) : Cyl.Short (label j) := by
  intro x hx
  by_cases h : x ∈ outer
  · exact (ann_norm (outer_ann h)).le
  · exact (hx (by simp [label, (far_cut.off h).eq_of_nhds])).elim

lemma label_smooth (j : ℤ) : ContDiff ℝ ∞ (label j) :=
  far_cut.smooth.mul (part_cut.smooth.comp (contDiff_id.const_smul (span j)))

lemma alt_short (j : ℤ) : Cyl.Short (alt j) :=
  (label_short j).of_vanish (fun _ h => by simp [alt, h])
lemma alt_smooth (j : ℤ) : ContDiff ℝ ∞ (alt j) :=
  contDiff_const.mul (outer_cut.smooth.mul (label_smooth j))

lemma wrapped_zoom {m : Weight} (hs : Cyl.Short m) (hc : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (wrapFun (zoom m)) :=
  (zoom_short hs).contDiff_wrap (hc.comp (contDiff_id.const_smul (4:ℝ)))

lemma rise_scale (x : X4) :
    rise 0.080 0.104 (dy 2 x) = rise 0.020 0.026 x := by
  rw [rise, rise, rad_dy]
  congr 1; ring

lemma part_three {x : X4} (hx : x ∈ outer) :
    part (dy (-2) x) + part x + part (dy 2 x) = 1 := by
  obtain ⟨h, g⟩ := hx
  have hlo : rad (dy (-2) x) < 0.080 := by rw [rad_dy]; norm_num; linarith
  have hhi : 0.026 < rad (dy 2 x) := by rw [rad_dy]; norm_num; linarith
  have e := rise_scale (dy (-2) x)
  rw [dy_dy_neg] at e
  unfold part mask
  rw [rise_scale, e, (rise_low (by norm_num) hlo).eq_of_nhds,
    (rise_high (by norm_num) hhi).eq_of_nhds]
  ring

lemma three :
    wrapFun farMask = wrapFun (label (-2)) + wrapFun (label 0) + wrapFun (label 2) := by
  ext x
  simp only [wrapFun, Pi.add_apply, label, dy_zero, ← mul_add]
  by_cases h : wrap x ∈ outer
  · rw [part_three h, mul_one]
  · rw [(far_cut.off h).eq_of_nhds, zero_mul]

lemma label_support {j : ℤ} {x : X4} (h : label j x ≠ 0) :
    x ∈ outer ∧ dy j x ∈ heart := by
  contrapose! h
  by_cases hx : x ∈ outer
  · simp [label, (part_cut.off (h hx)).eq_of_nhds]
  · simp [label, (far_cut.off hx).eq_of_nhds]

lemma den_dy (j : ℤ) (x : X4) : den (dy j x) = (span j)⁻¹ ^ 2 * den x := by
  rw [den, rad_dy, mul_inv, mul_pow]; rfl

lemma exchange (z : Sheets) (i j : ℤ) (x : X4) :
    label j x • Z z i x = alt j x • Z z (i-j) (dy j x) := by
  by_cases h : label j x = 0
  · simp [alt, h]
  obtain ⟨hx, hy⟩ := label_support h
  rw [Z_eq (outer_ann hx), Z_eq (heart_ann hy), ← dy_add, sub_add_cancel,
    smul_smul, smul_smul, alt, outerDen, outerDen, den_dy,
    (outer_cut.on_ (heart_inside hy)).eq_of_nhds]
  have hp : 0 < span j := by unfold span; positivity
  congr 1
  field_simp

def low (j : ℤ) := wrapFun (zoom (label j))
def top (j : ℤ) := wrapFun (zoom (alt j))

lemma exchange_pull {z : Sheets} {p : ℕ} {a} (hz : NiceTest p a z)
    (i j : ℤ) (hj : Covering (stride j)) :
    veil (low j) (Adj.pull 4 0 (Z z i)) = veil (top j) (Adj.pull (stride j) 0 (Z z (i-j))) := by
  ext x
  simp only [veil, low, top, wrapFun, zoom]
  rw [← wrap_pull (hz.firm i).ok cov4, exchange, stride_dy, wrap_pull (hz.firm _).ok hj]

lemma top_weight (d : Profile) (j : ℤ) (x : X4) :
    √(d.W x) * |alt j x| ≤ span j ^ 2 * √(pad (d.move (-j)) part (dy j x)) := by
  by_cases h : alt j x = 0
  · rw [h, abs_zero, mul_zero]; positivity
  have hs : x ∈ shell := by
    by_contra e
    simp [alt, (outer_cut.off e).eq_of_nhds] at h
  have hl : label j x ≠ 0 := fun e => h (by simp [alt, e])
  have hy := (label_support hl).2
  have wp := (part_cut.bounds (dy j x))
  rw [pad_val, ann_wrap (heart_ann hy), (W_eq hs).eq_of_nhds,
    (W_eq (middle_inside (heart_inside hy))).eq_of_nhds,
    show (d.move (-j)).w = recenter (-j) d.w from rfl, recenter_apply, dy_neg_dy, Real.sqrt_mul wp.1,
    alt, label, (far_cut.on_ hs).eq_of_nhds, one_mul]
  have ho := outer_cut.bounds x
  have p := mul_nonneg ho.1 wp.1
  have q := mul_nonneg (sq_nonneg (span j)) p
  rw [abs_of_nonneg q, mul_comm, ← mul_assoc _ _ √(d.w x)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_of_le_one_left wp.1 ho.2).trans (Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_left wp.1 wp.2))

variable {d d' : Hy Profile} {v : Hy Adj.Vec} {j : ℤ}

lemma shift_mass (b : Budget) (hj : Covering (stride j))
    (hd : Ev (FieldOK d.W)) (hd' : Ev (FieldOK d'.W))
    (e : Ev (d' = d.move (-j))) (hv : Ev (FieldOK v)) :
    mass (Adj.pull 4 0 d.W) (veil (top j) (Adj.pull (stride j) 0 v)) ≲[b] mass (pad d' part) v := by
  have hp := hd'.mono (pad_ok part_cut)
  have hm : Ev (mass (Adj.pull (stride j) 0 (pad d' part)) (Adj.pull (stride j) 0 v) =
      mass (pad d' part) v) :=
    (hp.and hv).mono fun p => mass_pull p.1 p.2 hj _
  refine (Mass.scale (r := span j ^ 2) (hp.mono fun h => h.pull hj 0)
    (hv.mono fun h => h.pull hj 0) ?_).trans (by ugrow [hm])
  intro x
  apply b.of_bound
  refine Bound.of_le (.of_forall (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) ?_
  filter_upwards [hd, hp, e] with _ hd hp e
  rw [← wrap_pull hd cov4, veil, norm_smul, Real.norm_eq_abs,
    ← wrap_pull hp hj, e, ← stride_dy, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (top_weight ..) (norm_nonneg _)

end Local

lemma mass_strict {b : Budget} {u v w : Hy Adj.Vec} {W : Hy Weight} {r : Hy ℝ}
    (hW : Ev (FieldOK W)) (hu : Ev (FieldOK u)) (hv : Ev (FieldOK v))
    (h : mass W u ≺[b] r) (g : mass W v ≺[b] r) (e : Ev (w = u+v)) :
    mass W w ≺[b] r := by
  have p : mass W w ≲ mass W u + mass W v := by
    apply Bound.of_le (.of_forall (mass_nonneg ..))
    filter_upwards [hW, hu, hv, e] with _ a b c d
    rw [d]
    exact mass_add a b c
  ugrow [p, h, g]

section

variable [Zoom]

lemma stock {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X4 → E}
    (hp : TPer f) (hc : ContDiff ℝ ∞ f) :
    MacField f := by
  refine ⟨.of_forall hp, fun x n => SJ.unit.mp (SJ.of_period (.of_forall hp) (SJ.unit.mpr ?_))⟩
  exact .of_compact (isCompact_closedBall 0 (1/2))
    (fun _ _ => hc.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    (.of_forall (mem_closedBall_zero_iff.mpr (norm_wrap _)))

lemma far_stock : MacField (wrapFun farMask) :=
  stock (tPer_wrapFun _) far_cut.wrapped
lemma one_stock : MacField (1 : Hy Weight) :=
  stock (fun _ _ => rfl) contDiff_const

namespace Local

lemma label_stock (j) : MacField (wrapFun (label j)) :=
  stock (tPer_wrapFun _) ((label_short j).contDiff_wrap (label_smooth j))
lemma low_stock (j) : MacField (low j) :=
  stock (tPer_wrapFun _) (wrapped_zoom (label_short j) (label_smooth j))

lemma top_stock (j) : MacField (top j) :=
  stock (tPer_wrapFun _) (wrapped_zoom (alt_short j) (alt_smooth j))
end Local

variable [Depth]

def PartialEnergy (a : Atlas) (w : Hy Window) (z : Hy Sheets) : Prop :=
  ∀ {k : Hy ℝ}, Bulk w k → ∀ i : Hy ℤ,
    mass (pad (a.atIndex i) part) (psi k (Z z i)) ≺[subp] target w.σ k

namespace Hall

variable {a : Atlas} {w : Hy Window} {z : Hy Sheets} (h : Hall a w z) {k : Hy ℝ}
include h

lemma session (g : Active w k) (i : Hy ℤ) : Session a.c (row a w z i) k :=
  ⟨h.quiet i, g⟩

variable [Early] [Slow] [TorAPI]

lemma transmit {k' : Hy ℝ} {i i' : Hy ℤ}
    (hk : Active w k) (hk' : Active w k')
    {t t' : ℝ} (ht : Covering t) (ht' : Covering t') (e : Ev (t*k = t'*k'))
    {m m' : Hy Weight} (hm : MacField m) (hm' : MacField m')
    (eq : Ev (veil m (Adj.pull t 0 (Z z i)) = veil m' (Adj.pull t' 0 (Z z i'))))
    (hv : mass (Adj.pull t 0 (a.atIndex i).W) (veil m' (Adj.pull t' 0 (psi k' (Z z i'))))
      ≺[subp] target w.σ k) :
    mass (Adj.pull t 0 (a.atIndex i).W) (veil m (Adj.pull t 0 (psi k (Z z i))))
      ≺[subp] target w.σ k := by
  have f := h.session hk i
  have g := h.session hk' i'
  have pk : Ev (0 < t*k) := f.kp.mono (mul_pos ht.1)
  have same : t*k ≐ k := by ugrow [ht.1]
  have tk := (f.shift pk same).big 1
  have ex : Exhibit (target w.σ) (t*k) k m t (Z z i) :=
    ⟨f.room, tk, f.kp, hm, ht, .of_forall rfl⟩
  have ey : Exhibit (target w.σ) (t*k) k' m' t' (Z z i') :=
    ⟨g.room, tk, g.kp, hm', ht', e⟩
  let u : Hy Adj.Vec := veil m (Adj.pull t 0 (psi k (Z z i)))
  let v : Hy Adj.Vec := veil m' (Adj.pull t' 0 (psi k' (Z z i')))
  have ou : Ev (FieldOK u) :=
    (f.psiOK.and (mac_ok hm)).mono fun p => (p.1.pull ht _).veil p.2
  have ov : Ev (FieldOK v) :=
    (g.psiOK.and (mac_ok hm')).mono fun p => (p.1.pull ht' _).veil p.2
  have os := (ou.and ov).mono fun p => p.1.sub p.2
  have cheap : mass 1 (u-v) ≲[subp] target w.σ (t*k) / (t*k) := by
    apply (Mass.plain os).mp
    refine (ex.compare ey eq root_cuff).congr ?_
    filter_upwards [f.ok, g.ok, f.big 1, g.big 1] with _ x y p q
    change FieldOK (Z z i) at x
    change FieldOK (Z z i') at y
    simp only [u, v, psi_root x p, psi_root y q]
  have pay : mass (Adj.pull t 0 (a.atIndex i).W) (u-v) ≲[subp] √k * mass 1 (u-v) := by
    refine Mass.scale (.of_forall (.const _)) os fun x => ?_
    simp only [Pi.one_apply, Adj.pull, Function.comp_apply]
    have p : (a.atIndex i).W (cover t 0 x) ≲[subp] k := f.Wk _
    ugrow [p, f.kp]
  have rate : target w.σ (t*k) ≐[subp] target w.σ k := f.aimSame pk same
  have ok : Ev (FieldOK (a.atIndex i).W) := f.data.positive.ok
  refine mass_strict (ok.mono fun g => g.pull ht _) os ov ?_ hv
    (.of_forall (sub_add_cancel u v).symm)
  ugrow [pay, cheap, f.high.huge, f.kp, same, rate, hv.nz, subp_poly]

open Local

lemma tap (ha : PartialEnergy a w z) (hk : Bulk w k) (i : Hy ℤ) {j : ℤ} (hj : -2 ≤ j) :
    mass (a.atIndex i).W (veil (wrapFun (label j)) (psi k (Z z i))) ≺[subp] target w.σ k := by
  have f := h.session hk.active i
  have wt : PositiveWeight (a.atIndex i).W := f.data.positive
  have ou : Ev (FieldOK (psi k (Z z i))) := f.psiOK
  have e : Ev (mass (a.atIndex i).W (veil (wrapFun (label j)) (psi k (Z z i))) =
      16 * mass (Adj.pull 4 0 (a.atIndex i).W) (veil (low j) (Adj.pull 4 0 (psi k (Z z i))))) := by
    filter_upwards [ou, wt.ok, wt.positive, mac_ok (label_stock j), mac_ok (low_stock j)]
      with _ u wt p l m
    exact zoom_mass u wt (fun x => (p x).le) (label_short j) l m
  suffices mass (Adj.pull 4 0 (a.atIndex i).W) (veil (low j) (Adj.pull 4 0 (psi k (Z z i))))
      ≺[subp] target w.σ k by ugrow [this, e]
  let k' : Hy ℝ := 4 * k / stride j
  have pk : Ev (0 < k') := by unfold k'; ugrow [stride_pos j, f.kp]
  have same : k' ≐ k := by unfold k'; ugrow [stride_pos j]
  have cov := stride_cover j hj
  have hb := hk.shift pk same
  refine h.transmit hk.active hb.active cov4 cov
    (.of_forall (by intro; unfold k'; have := cov.1; field_simp))
    (low_stock j) (top_stock j) (h.nice.mono fun g => exchange_pull g i j cov) ?_
  have g := h.session hb.active (i-j)
  have wt' : PositiveWeight (a.atIndex (i-j)).W := g.data.positive
  have ov : Ev (FieldOK (psi k' (Z z (i-j)))) := g.psiOK
  have mv : Ev (a.atIndex (i-j) = (a.atIndex i).move (-j)) :=
    .of_forall (by intro; rw [sub_eq_add_neg]; exact move_add a.source i (-j))
  have rate : target w.σ k' ≐[subp] target w.σ k := f.aimSame pk same
  ugrow [shift_mass subp cov wt.ok wt'.ok mv ov, ha hb (i-j), rate]

lemma restore (ha : PartialEnergy a w z) (hk : Bulk w k) (i : Hy ℤ) :
    mass (a.atIndex i).W (psi k (Z z i)) ≺[subp] target w.σ k := by
  have f := h.session hk.active i
  have wt : Ev (FieldOK (a.atIndex i).W) := f.data.positive.ok
  have ou : Ev (FieldOK (psi k (Z z i))) := f.psiOK
  have o (j : ℤ) := (ou.and (mac_ok (label_stock j))).mono fun p => p.1.veil p.2
  have t : mass (a.atIndex i).W (veil (wrapFun farMask) (psi k (Z z i))) ≺[subp] target w.σ k := by
    refine mass_strict wt (((o (-2)).and (o 0)).mono fun p => p.1.add p.2)
      (o 2) (mass_strict wt (o (-2)) (o 0) (h.tap ha hk i le_rfl) (h.tap ha hk i (by decide))
        (.of_forall rfl)) (h.tap ha hk i (by decide)) (.of_forall ?_)
    intro; ext
    simp [three, veil, add_smul]
  have eq : Ev (veil 1 (Adj.pull 1 0 (Z z i)) = veil (wrapFun farMask) (Adj.pull 1 0 (Z z i))) := by
    refine .of_forall ?_
    intro; ext x
    by_cases hx : wrap x ∈ shell
    · simp [veil, wrapFun, (far_cut.on_ hx).eq_of_nhds]
    · simp [veil, Z_off hx]
  have e (u : Adj.Vec) : veil 1 u = u := by ext; simp [veil]
  simpa only [pull1, e] using h.transmit hk.active hk.active cov1 cov1 (.of_forall rfl)
    one_stock far_stock eq (by simpa only [pull1])

end Hall

end

end Adj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig
