module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonNorthSouth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleStatic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJac
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Change of stationary clock

Link between two stationary clocks on a calibrated shell. We give
the correspondence of rays (including projective multiplier), and
of pin statuses at a stationary ray. Also the independence of
edge regimes (strict and north–south) from this slicing.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Clock

set_option autoImplicit false

section
namespace Link
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {ν a b : ℝ} {φ : V 3 → ℝ} {g g' : Met} (L : Link ν φ g g' a b)
variable {z v : V 4} {x : V 3}

local notation "F" => read ν φ
local notation "S" => shell a b

private lemma mem_tx (t : ℝ) : tx t x ∈ S ↔ rad x ∈ Icc a b := by
  simp only [shell, mem_ofPred, sp_tx]

private lemma mapsTo : MapsTo F S S := by
  intro _ hz
  simpa only [shell, mem_ofPred, read_sp]

include L

private lemma diff (hx : rad x ∈ Icc a b) : DifferentiableAt ℝ φ x :=
  (L.cd x hx).differentiableAt (by norm_num)

private lemma cd3 (hz : z ∈ S) : ContDiffAt ℝ 3 F z :=
  cd_read _ (L.cd _ hz)

private lemma src (hz : z ∈ S) : Regular g z := L.setup.regular _ hz

private lemma dst (hz : z ∈ S) : Regular g' (F z) := L.setup'.regular _ (mapsTo hz)

/-! ## Time orientation

First test sliced future using the outer radial face. As this test is
clopen on the shell, the orientation is forced throughout.
-/

private lemma scale (hz : z ∈ S) (v) :
    ∃ c : ℝ, 0 < c ∧ bil (g z) v v =
      c * bil (g' (F z)) (fderiv ℝ F z v) (fderiv ℝ F z v) := by
  obtain ⟨c, hc, he⟩ := (L.metric z hz).self_of_nhds
  exact ⟨c, hc, by rw [he, smul_bil, bil_back]⟩

private lemma neg (hz : z ∈ S) (hv : bil (g z) v v < 0) :
    bil (g' (F z)) (fderiv ℝ F z v) (fderiv ℝ F z v) < 0 := by
  obtain ⟨c, hc, he⟩ := L.scale hz v
  rw [← mul_lt_mul_iff_right₀ hc, mul_zero, ← he]
  exact hv

private lemma face (hz : z ∈ S) (hr : rad (sp z) = b)
    (hv : (Cone.ofSlice (g z)).time v) : 0 < fderiv ℝ F z v 0 := by
  have h := (L.dst hz).sliced.good
  rcases h.time_or_neg (L.neg hz hv.1) with ht|ht
  · exact ht.2
  have hp := (L.src hz).sliced.good.temporal_dot_pos (L.setup.outer z hr) hv
  have hr' : rad (sp (F z)) = b := by rwa [read_sp]
  have hp' := h.temporal_dot_pos (L.setup'.outer _ hr') ht
  let r := fun y : V 4 => rad (sp y)
  have hd : DifferentiableAt ℝ r (F z) :=
    (differentiableAt_rad (rad_pos_iff.mp (by
      rw [hr']; exact L.setup.inner_nonneg.trans_lt L.setup.lt))).comp _ (differentiable_sp _)
  have he : r ∘ F = r := funext fun _ => congrArg rad (read_sp ..)
  rw [dotProduct_neg, neg_pos, grad_dot] at hp'
  rw [grad_dot] at hp
  change 0 < fderiv ℝ r z v at hp
  rw [← he, fderiv_comp _ hd (diff_read _ (L.diff hz))] at hp
  exact absurd hp hp'.not_gt

private lemma plus (hz : z ∈ S) : 0 < fderiv ℝ F z (sliceFlow (g z)) 0 := by
  let f := fun y => fderiv ℝ F y (sliceFlow (g y)) 0
  have hc {y} (hy : y ∈ S) : ContinuousAt f y :=
    (continuous_apply 0).continuousAt.comp
      (((L.cd3 hy).continuousAt_fderiv (by norm_num)).clm_apply
        ((L.src hy).cd.continuousAt.tendsto.sliceFlow (L.src hy).sliced))
  let r := rad (sp z)
  let p : ℝ → V 4 := fun t => tx (z 0) (t • angle (sp z))
  have hp : Continuous p := continuous_const.tx (continuous_id'.smul continuous_const)
  have hs : p r = z := by rw [show p r = tx _ (rad (sp z) • _) from rfl, rad_smul_angle, tx_sp]
  have hr {t} (ht : t ∈ Icc r b) : rad (sp (p t)) = t := by
    rw [show p t = tx _ _ from rfl, sp_tx, rad_smul, rad_angle, mul_one,
      abs_of_nonneg ((rad_nonneg _).trans ht.1)]
  have hm : MapsTo p (Icc r b) S := fun t ht =>
    ⟨(hz.1.trans ht.1).trans (hr ht).ge, (hr ht).le.trans ht.2⟩
  have hc' : ContinuousOn (f ∘ p) (Icc r b) :=
    ContinuousOn.comp (fun _ hy => (hc hy).continuousWithinAt) hp.continuousOn hm
  by_contra! hf
  have hf' : f (p r) ≤ 0 := hs.symm ▸ hf
  have hb := right_mem_Icc.mpr hz.2
  have he : 0 < f (p b) :=
    L.face (hm hb) (hr hb) (L.src (hm hb)).sliced.sliceFlow_time
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc hz.2 hc' ⟨hf', he.le⟩
  rcases (L.dst (hm ht)).sliced.good.time_or_neg
      (L.neg (hm ht) (L.src (hm ht)).sliced.sliceFlow_time.1) with h | h
  · exact h.2.ne' he
  · exact (neg_pos.mp h.2).ne he

/-! ## As conformal change -/

def testVec : V 4 := Pi.single 1 1

def change (_ : Link ν φ g g' a b) : Change where
  f := F
  w z := √(bil (g z) testVec testVec / bil (back ν φ g' z) testVec testVec)
  σ := 1

lemma good (hz : z ∈ S) : L.change.At g g' z := by
  let a₀ := fun y => bil (g y) testVec testVec
  let a₁ := fun y => bil (back ν φ g' y) testVec testVec
  have src := L.src hz
  have dst := L.dst hz
  have hd := (L.cd3 hz).of_le (show 2 ≤ _ by norm_num)
  have h₀ : ContDiffAt ℝ 1 a₀ z :=
    (src.cd.of_le (by norm_num)).bil contDiffAt_const contDiffAt_const
  have h₁ : ContDiffAt ℝ 1 a₁ z := by
    have du := (hd.fderiv_right (show 1+1 ≤ _ by norm_num)).clm_apply
      (contDiffAt_const (c := testVec))
    simp only [a₁, bil_back]
    exact ((dst.cd.comp z hd).of_le (by norm_num)).bil du du
  have hp₀ : 0 < a₀ z :=
    src.sliced.bil_pos (by simp [testVec]) (by simp [testVec])
  have he : ∀ᶠ y in 𝓝 z, 0 < a₁ y ∧ g y = L.change.metric g' y := by
    filter_upwards [L.metric z hz, h₀.continuousAt.eventually (lt_mem_nhds hp₀)]
      with y ⟨c, hc, h⟩ hp
    have he : a₀ y = c * a₁ y := by unfold a₀ a₁; rw [h, smul_bil]
    have hp₁ : 0 < a₁ y := (mul_pos_iff_of_pos_left hc).mp (he ▸ hp)
    refine ⟨hp₁, ?_⟩
    have hw : L.change.w y ^ 2 = c := by
      change √(a₀ y / a₁ y) ^ 2 = _
      rw [he, mul_div_cancel_right₀ _ hp₁.ne', Real.sq_sqrt hc.le]
    rw [Change.metric, Change.frame, pull_smul, hw]
    exact h
  have hp₁ := he.self_of_nhds.1
  have hp := div_pos hp₀ hp₁
  refine ⟨src, dst, hd, (h₀.div h₁ hp₁.ne').sqrt hp.ne', Real.sqrt_pos.mpr hp,
    one_pow _, he.mono (fun _ => And.right), ⟨_, src.sliced.sliceFlow_time, ?_⟩⟩
  rw [Change.jac, jacmat_mulVec, show L.change.σ = 1 from rfl, one_mul]
  exact L.plus hz

variable [ChangeAPI]

lemma orient (hz : z ∈ S) (hv : bil (g z) v v ≤ 0) (ht : 0 < v 0) :
    0 < fderiv ℝ F z v 0 := by
  have h := (L.good hz).oriented hv ht
  rw [Change.jac, jacmat_mulVec, show L.change.σ = 1 from rfl, one_mul] at h
  exact h

lemma time_read (hz : z ∈ S) (hv : (Lor.ofSlice g).time z v) :
    (Lor.ofSlice g').time (F z) (fderiv ℝ F z v) :=
  ⟨L.neg hz hv.1, L.orient hz hv.1.le hv.2⟩

lemma causal_read (hz : z ∈ S) (hv : (Lor.ofSlice g).causal z v) :
    (Lor.ofSlice g').causal (F z) (fderiv ℝ F z v) := by
  by_cases h : v = 0
  · rw [h, map_zero]
    exact Cone.causal_zero _
  have sl := (L.src hz).sliced
  have hn := (sl.causal_iff.mp hv).1
  obtain ⟨c, hc, he⟩ := L.scale hz v
  refine (L.dst hz).sliced.causal_iff.mpr ⟨?_, (L.orient hz hn (sl.causal_pos hv h)).le⟩
  rwa [← mul_le_mul_iff_right₀ hc, mul_zero, ← he]

lemma time_vertical (hx : rad x ∈ Icc a b)
    (h : ∀ t, (Lor.ofSlice g).time (tx t x) (tx 1 0)) (t : ℝ) :
    (Lor.ofSlice g').time (tx t x) (tx 1 0) := by
  let s := (t - φ x) / ν
  have he : F (tx s x) = tx t x := by
    rw [read, sp_tx, tx_zero, mul_div_cancel₀ _ L.pos.ne', sub_add_cancel]
  have hz := (mem_tx s).mpr hx
  rw [← he]
  apply ((L.dst hz).sliced.good.time_smul_iff L.pos).mp
  have hh := L.time_read hz (h s)
  rw [fderiv_read _ (L.diff hz), tx_zero, sp_tx, sp_tx, map_zero, add_zero] at hh
  rw [← tx_smul, smul_zero]
  exact hh

lemma chron [Lor.PathCalc] {y} (h : (Lor.ofSlice g).Chron S z y) :
    (Lor.ofSlice g').Chron S (F z) (F y) :=
  h.map mapsTo
    (fun _ hu => cdAt_flat_iff.mpr ((L.cd3 hu).of_le (by norm_num)))
    (fun _ hu _ hv => by rw [jac_flat_mulVec]; exact L.time_read hu hv)

lemma causal [Lor.PathCalc] {y} (h : (Lor.ofSlice g).Causal S z y) :
    (Lor.ofSlice g').Causal S (F z) (F y) :=
  h.map mapsTo
    (fun _ hu => cdAt_flat_iff.mpr ((L.cd3 hu).of_le (by norm_num)))
    (fun _ hu _ hv => by rw [jac_flat_mulVec]; exact L.causal_read hu hv)

/-! ## Phase-space transformation

Doesn't preserve unit momentum. Rescaled version `proj` includes this
normalization. `ratio` is homogeneous of degree zero and accounts for
the resulting multiplier discrepancy.
-/

variable {e : Phase} {t : ℝ}

def push (e : Phase) : Phase :=
  (e.1, L.change.push g (tx 0 e.1) e.2)

def proj (e : Phase) : Phase :=
  normed (L.push e)

def ratio (e : Phase) : ℝ :=
  rad (L.push e).2 / rad e.2

omit [ChangeAPI] in
private lemma phase (t : ℝ) (e : Phase) : L.change.phase g t e = L.push e := by
  have h (z) : L.change.jac (z + tx t 0) = L.change.jac z := by
    change jacmat F _ = jacmat F _
    ext i j
    rw [jacmat_apply, jacmat_apply, pd, pd, ← fderiv_comp_add_right,
      show (fun y => F (y + tx t 0)) = _ from funext (read_shift ν φ t), fderiv_add_const]
  rw [Change.phase, push, show L.change.f = F from rfl, read_sp, sp_tx]
  have hg := congrFun (L.steady t) (tx 0 e.1)
  rw [shift] at hg
  rw [Change.push, show tx t e.1 = tx 0 e.1 + tx t 0 by rw [tx_shift, zero_add], h, hg]
  rfl

omit [ChangeAPI] in
private lemma push_snd (t : ℝ) (e : Phase) :
    (L.push e).2 = L.change.push g (tx t e.1) e.2 := by
  rw [← L.phase t]
  rfl

local notation "OK" => L.change.At g g'

private lemma homogeneous (ha : OK (tx t e.1)) {r : ℝ} (hr : 0 < r) :
    L.push (rescale r e) = rescale r (L.push e) := by
  refine Prod.ext rfl ?_
  rw [rescale_snd, L.push_snd t, L.push_snd t, rescale_fst, rescale_snd, ha.push_smul hr.le]

private lemma proj_normed (ha : OK (tx t e.1)) :
    L.proj (normed e) = L.proj e := by
  obtain ⟨r, hr, he⟩ := exists_rescale e
  rw [proj, he, L.homogeneous ha hr, normed_rescale hr, proj]

private lemma ratio_normed (ha : OK (tx t e.1)) :
    L.ratio (normed e) = L.ratio e := by
  obtain ⟨r, hr, he⟩ := exists_rescale e
  rw [ratio, he, L.homogeneous ha hr, rescale_snd, rescale_snd,
    rad_smul, rad_smul, abs_of_pos hr, mul_div_mul_left _ _ hr.ne', ratio]

section
variable (hx : rad e.1 ∈ Icc a b) (he : e.2 ≠ 0)
include hx he

private lemma push_ne : (L.push e).2 ≠ 0 :=
  (L.good ((mem_tx 0).mpr hx)).push_ne he

lemma proj_unit : rad (L.proj e).2 = 1 :=
  rad_normed (L.push_ne hx he)

private lemma diff_push : DifferentiableAt ℝ L.push e :=
  let h := L.good ((mem_tx 0).mpr hx)
  differentiableAt_fst.prodMk (((h.cd_push (k := 1) h.cd
    (h.source.cd.of_le (by norm_num)) he).differentiableAt one_ne_zero).comp
    (f := fun x : Phase => (tx 0 x.1, x.2)) e
      (((differentiableAt_const 0).tx differentiableAt_fst).prodMk differentiableAt_snd))

lemma diff_proj : DifferentiableAt ℝ L.proj e :=
  ((cd_normed (L.push_ne hx he)).differentiableAt one_ne_zero).comp e
    (L.diff_push hx he)

private lemma diff_ratio : DifferentiableAt ℝ L.ratio e := by
  unfold ratio
  simp only [div_eq_mul_inv]
  exact ((differentiableAt_rad (L.push_ne hx he)).comp e (L.diff_push hx he).snd).mul
    (((differentiableAt_rad he).comp e differentiableAt_snd).inv (rad_pos_iff.mpr he).ne')

end

lemma inverse (hx : rad e.1 ∈ Icc a b) :
    L.symm.proj ∘ L.proj =ᶠ[𝓝 e] normed := by
  let f := fun y : Phase => tx 0 y.1
  have hc : ContinuousAt f e := continuousAt_const.tx continuousAt_fst
  have h := L.good (show f e ∈ S from (mem_tx _).mpr hx)
  filter_upwards [hc.eventually h.eventually, (h.cd.continuousAt.comp hc).eventually
      (L.symm.good (mapsTo ((mem_tx _).mpr hx))).eventually] with y ha hb
  have hi := ha.push_inverse hb.cd
    (Eventually.of_forall (read_inv_left L.pos.ne' φ))
  let t := L.change.f (f y) 0
  have ht : L.change.f (f y) = tx t (L.push y).1 :=
    (tx_sp _).symm.trans (by rw [show L.change.f = F from rfl, read_sp]; exact congrArg (tx t) (sp_tx ..))
  rw [Function.comp_apply, ht] at hb
  have he : L.symm.push (L.push y) = y := by
    refine Prod.ext rfl ?_
    rw [L.symm.push_snd t, ← ht]
    exact (congrFun hi _).trans (ha.back_push y.2)
  change L.symm.proj (normed _) = _
  rw [L.symm.proj_normed hb, proj, he]

lemma horizontal (hx : rad e.1 ∈ Icc a b) (hh : ham (g (tx 0 e.1)) e.2 = 0) :
    L.push e = e ∧ ham (g' (tx 0 e.1)) e.2 = 0 := by
  let z := tx 0 e.1
  have hz := (mem_tx 0).mpr hx
  have h := L.good hz
  let w := wav (g' (L.change.f z)) (L.push e).2
  have hp (s) (x : V 3) :
      w 0 * (ν * s + fderiv ℝ φ e.1 x) + sp w ⬝ᵥ x = e.2 ⬝ᵥ x := by
    have he : w ⬝ᵥ (L.change.jac z *ᵥ tx s x) = wav (g z) e.2 ⬝ᵥ tx s x := by
      unfold w
      rw [L.push_snd 0, h.wav_push, show L.change.σ = 1 from rfl, one_smul,
        Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ h.jac_unit, Matrix.one_mulVec]
    rwa [Change.jac, jacmat_mulVec, show L.change.f = F from rfl,
      fderiv_read _ (L.diff hz), tx_zero, sp_tx, sp_tx, dot_tx, dot_tx, wav_time, hh,
      neg_zero, zero_mul, zero_add, sp_wav] at he
  have ht : w 0 = 0 := by simpa [L.pos.ne'] using hp 1 0
  have hs : sp w = e.2 := by
    ext i
    simpa [ht] using hp 0 (Pi.single i 1)
  rw [show sp w = _ from sp_wav ..] at hs
  have he : L.push e = e := Prod.ext rfl hs
  have hg : g' (L.change.f z) = g' z := by
    have hr := congrFun (L.steady' (φ e.1)) z
    change g' (F (tx 0 e.1)) = _
    rwa [read, tx_zero, sp_tx, mul_zero, ← shift_tx _ g']
  refine ⟨he, ?_⟩
  unfold w at ht
  rwa [wav_time, hg, he, neg_eq_zero] at ht

/-! ## Correspondence of rays -/

def dur (_ : Link ν φ g g' a b) (e : Phase) (t : ℝ) : ℝ :=
  ν*t + φ (pRay g 0 e t).1 - φ e.1

structure Matches (e : Phase) (t : ℝ) : Prop where
  lives : Lives g' 0 (L.proj e) (L.dur e t)
  eq : pRay g' 0 (L.proj e) (L.dur e t) = L.proj (pRay g 0 e t)
  factor : mult g' 0 (L.proj e) (L.dur e t) * L.ratio (pRay g 0 e t) =
    mult g 0 e t * L.ratio e

private lemma matches_aux {U} (h : Through g U 0 e t)
    (ha : ∀ z ∈ U, OK z) : L.Matches e t := by
  have h₀ : 0 + φ e.1 = L.change.time (tx 0 e.1) := by
    rw [Change.time, show L.change.f = F from rfl, read_zero, tx_zero, sp_tx, mul_zero]
  have h₁ : L.dur e t + φ e.1 = L.change.time (tx t (ray g 0 e t).1) := by
    rw [Change.time, show L.change.f = F from rfl, read_zero, tx_zero, sp_tx, dur,
      pRay_fst, sub_add_cancel]
  have hl : Lives g' 0 (L.push e) (L.dur e t) := by
    rw (occs := .pos [1]) [← L.steady' (φ e.1)]
    rw [lives_shift, h₀, h₁, ← L.phase 0]
    exact (h.map ha).lives
  have he : ray g' 0 (L.push e) (L.dur e t) = L.push (ray g 0 e t) := by
    rw (occs := .pos [1]) [← L.steady' (φ e.1)]
    rw [ray_shift, h₀, h₁, ← L.phase 0, h.ray_map ha, L.phase]
  have hf := ha _ h.finish
  refine ⟨lives_normed.mpr hl, ?_, ?_⟩
  · rw [proj, pRay_normed, pRay, he, pRay, L.proj_normed hf, proj]
  · have hp := hl.rad_pos
    rw [he] at hp
    have hp₀ := rad_pos_iff.mpr h.lives.start.2
    rw [proj, mult_normed, pRay, L.ratio_normed hf, mult, mult, he, ratio, ratio,
      div_mul_div_cancel₀ hp.ne', mul_comm _ (rad _ / rad e.2), div_mul_div_cancel₀ hp₀.ne']

lemma correspond (h : Through g S 0 e t) : L.Matches e t :=
  L.matches_aux h (fun _ => L.good)

private lemma correspond_near (h : Through g S 0 e t) :
    ∀ᶠ y in 𝓝 e, L.Matches y t := by
  have hc : ContinuousAt (fun y => ((0:ℝ), y, t)) e :=
    continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
  filter_upwards [hc.eventually (h.eventually_of_mem (W := {z | OK z})
    (fun u hu => (L.good (h.mem u hu)).eventually))] with y hy
  exact L.matches_aux hy (fun _ hy => hy)

omit [ChangeAPI] in
lemma offset_bound : ∃ C, ∀ x, rad x ∈ Icc a b → |φ x| ≤ C := by
  have hc : IsCompact {x : V 3 | rad x ∈ Icc a b} :=
    (isCompact_rad_le b).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ hx => hx.2)
  exact hc.exists_bound_of_continuousOn
    (fun _ hx => (L.cd _ hx).continuousAt.continuousWithinAt)

omit [ChangeAPI] in
lemma dur_bound : ∃ C, ∀ e t, Through g S 0 e t → |L.dur e t - ν*t| ≤ C := by
  obtain ⟨C, hC⟩ := L.offset_bound
  refine ⟨C+C, fun e t h => ?_⟩
  rw [dur, pRay_fst, sub_right_comm, add_sub_cancel_left]
  exact (abs_sub _ _).trans (add_le_add
    (hC _ ((mem_tx t).mp h.finish)) (hC _ ((mem_tx _).mp h.start)))

omit [ChangeAPI] in
lemma dur_onto (h : ∀ t, Through g S 0 e t) : Function.Surjective (L.dur e) := by
  have hc : Continuous (L.dur e) := continuous_iff_continuousAt.mpr fun t =>
    ((continuousAt_const.mul continuousAt_id).add
      ((L.cd _ ((mem_tx _).mp (h t).finish)).continuousAt.comp
        (f := fun s => (ray g 0 e s).1) (h t).lives.deriv.continuousAt.fst)).sub continuousAt_const
  obtain ⟨C, hC⟩ := L.dur_bound
  have hh (t : ℝ) : |L.dur e (t/ν) - t| ≤ C := by
    simpa only [mul_div_cancel₀ _ L.pos.ne'] using hC _ _ (h (t/ν))
  intro t
  refine intermediate_value_univ ((t-C)/ν) ((t+C)/ν) hc ⟨?_, ?_⟩
  · linarith only [(abs_le.mp (hh (t-C))).2]
  · linarith only [(abs_le.mp (hh (t+C))).1]

variable {K : Set (V 3)}

lemma trapped (hK : ∀ x ∈ K, rad x ∈ Icc a b) (ht : Pin.Trapped g K e) :
    Pin.Trapped g' K (L.proj e) := by
  have h (t) : Through g S 0 e t := (ht.stays t).mono (fun _ => hK _)
  refine ⟨L.proj_unit ((mem_tx _).mp (h 0).start) (h 0).lives.start.2, fun t => ⟨?_, ?_⟩⟩
  · obtain ⟨u, rfl⟩ := L.dur_onto h t
    exact (L.correspond (h u)).lives
  · intro r _
    obtain ⟨u, rfl⟩ := L.dur_onto h r
    rw [← pRay_fst, (L.correspond (h u)).eq]
    have hm := (ht.stays u).finish
    simp only [Pin.cage, mem_preimage, sp_tx] at hm ⊢
    exact hm

lemma not_trapped (hK : ∀ x ∈ K, rad x ∈ Icc a b) (h : ∀ e, ¬Pin.Trapped g K e) : ¬Pin.Trapped g' K e :=
  fun ht => h _ (L.symm.trapped hK ht)

/-! ## Equilibrium and linearization -/

structure Equilibrium (a b : ℝ) (g : Met) (e : Phase) : Prop where
  fixed : Fixed g e
  stays (t : ℝ) : Through g (shell a b) 0 e t

section
omit L [ChangeAPI]

lemma equilibrium (hK : ∀ x ∈ K, rad x ∈ Icc a b)
    (hf : Fixed g e) (ht : Pin.Trapped g K e) : Equilibrium a b g e :=
  ⟨hf, fun t => (ht.stays t).mono (fun _ => hK _)⟩

namespace Equilibrium

variable (h : Equilibrium a b g e)
include h

lemma ne : e.2 ≠ 0 := (h.stays 0).lives.start.2

lemma unit : rad e.2 = 1 := h.fixed 0 ▸ (h.stays 0).lives.rad_pRay

lemma mem : rad e.1 ∈ Icc a b := (mem_tx 0).mp (h.stays 0).start

lemma horizontal : ham (g (tx 0 e.1)) e.2 = 0 := by
  have hl := (h.stays 0).lives
  have he : (fun t => (ray g 0 e t).1) = fun _ => e.1 :=
    funext fun t => by rw [← pRay_fst, h.fixed]
  have hd := deriv_fst hl.deriv
  rw [ray_self, he] at hd
  have hv : Bichar.vel (g (tx 0 e.1)) e.2 = 0 := hd.unique (hasDerivAt_const ..)
  rw [← dot_vel hl.start.1.sliced h.ne, hv, dotProduct_zero]

end Equilibrium

private lemma variation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → Phase → ℝ → E}
    (hc : ContDiffAt ℝ 1 (inputs G) (0, e, t))
    {p : ℝ → Phase} {τ : ℝ → ℝ} {u : Phase} {d : ℝ}
    (hp : HasDerivAt p u 0) (hp₀ : p 0 = e) (hτ : HasDerivAt τ d 0) (hτ₀ : τ 0 = t) :
    HasDerivAt (fun r => G 0 (p r) (τ r))
      (fderiv ℝ (fun y => G 0 y t) e u + fderiv ℝ (G 0 e) t d) 0 := by
  subst e t
  have hd : DifferentiableAt ℝ (fun z => G 0 z.1 z.2) (p 0, τ 0) :=
    (hc.differentiableAt one_ne_zero).comp _ ((differentiableAt_const _).prodMk differentiableAt_id)
  exact prod_split hd u d ▸ hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hp.prodMk hτ) rfl

end

section
variable (h : Equilibrium a b g e)
include h

lemma proj_eq : L.proj e = e := by
  rw [proj, (L.horizontal h.mem h.horizontal).1, normed_eq h.unit]

lemma ratio_eq : L.ratio e = 1 := by
  rw [ratio, (L.horizontal h.mem h.horizontal).1, h.unit, div_one]

omit [ChangeAPI] in
lemma dur_eq (t : ℝ) : L.dur e t = ν*t := by
  rw [dur, h.fixed, add_sub_cancel_right]

lemma mult_eq (t : ℝ) : mult g' 0 e (ν*t) = mult g 0 e t := by
  have hf := (L.correspond (h.stays t)).factor
  rwa [L.proj_eq h, L.dur_eq h, h.fixed, L.ratio_eq h, mul_one, mul_one] at hf

lemma transfer : Equilibrium a b g' e := by
  have hf (t) : Lives g' 0 e t ∧ pRay g' 0 e t = e := by
    have hc := L.correspond (h.stays (t/ν))
    have hp := And.intro hc.lives hc.eq
    rwa [L.dur_eq h, mul_div_cancel₀ _ L.pos.ne', h.fixed, L.proj_eq h] at hp
  refine ⟨fun t => (hf t).2, fun t => ⟨(hf t).1, fun u _ => ?_⟩⟩
  rw [← pRay_fst, (hf u).2]
  exact (mem_tx u).mpr h.mem

local notation "B" => (fderiv ℝ L.proj e)

/-- At equilibrium, the two (fixed-duration) returns are intertwined by
the projective phase derivative. The first-order end-time correction drops
out since it multiplies zero velocity. On vectors fixed by the derivative
that end-time correction itself vanishes; so does the derivative of
the relative (`ratio`) multiplier factor. -/
lemma linearize (P : ℝ) (u : Phase) :
    phaseD (pRay g') 0 e (ν*P) (B u) = B (phaseD (pRay g) 0 e P u) ∧
    (phaseD (pRay g) 0 e P u = u →
      fderiv ℝ (fun y => mult g' 0 y (ν*P)) e (B u) =
        fderiv ℝ (fun y => mult g 0 y P) e u) := by
  let hl := (h.stays P).lives
  let h' := L.transfer h
  let hl' := (h'.stays (ν*P)).lives
  let w := phaseD (pRay g) 0 e P u
  let d := fderiv ℝ φ e.1 w.1 - fderiv ℝ φ e.1 u.1
  obtain ⟨p, hp₀, hp⟩ := exists_curve e u
  let p₁ := fun r => pRay g 0 (p r) P
  let τ := fun r => L.dur (p r) P
  have h₁ : HasDerivAt p₁ w 0 :=
    (phaseD_deriv hl.p_cd1).comp_hasDerivAt_of_eq _ hp hp₀
  have h₀ : e = p₁ 0 := by rw [show p₁ 0 = pRay _ _ _ _ from rfl, ← hp₀, h.fixed]
  have hτ : HasDerivAt τ d 0 := by
    have hd := (L.diff h.mem).hasFDerivAt
    exact ((hd.comp_hasDerivAt_of_eq _ (deriv_fst h₁) (congrArg Prod.fst h₀)).const_add _).sub
      (hd.comp_hasDerivAt_of_eq _ (deriv_fst hp) (congrArg Prod.fst hp₀))
  have hτ₀ : τ 0 = ν*P := by unfold τ; rw [← hp₀, L.dur_eq h]
  have hd := (L.diff_proj h.mem h.ne).hasFDerivAt
  have hq := hd.comp_hasDerivAt_of_eq _ hp hp₀
  have hq₀ : (L.proj ∘ p) 0 = e := by rw [Function.comp_apply, ← hp₀, L.proj_eq h]
  have hc : ∀ᶠ r in 𝓝 0, L.Matches (p r) P :=
    hp.continuousAt.eventually (hp₀ ▸ L.correspond_near (h.stays P))
  constructor
  · have hder := variation hl'.p_cd1 hq hq₀ hτ hτ₀
    rw [show pRay g' 0 e = Function.const ℝ e from funext h'.fixed, fderiv_const,
      Pi.zero_apply, zero_apply, add_zero] at hder
    exact hder.unique ((hd.comp_hasDerivAt_of_eq _ h₁ h₀).congr_of_eventuallyEq
      (hc.mono fun _ hr => hr.eq))
  · intro hu
    change w = u at hu
    have hder := variation hl'.mult_cd1 hq hq₀ hτ hτ₀
    rw [show d = 0 by unfold d; rw [hu, sub_self], map_zero, add_zero] at hder
    have hder' := ((cd_phase hl.mult_cd1).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq _ hp hp₀
    have hr := (L.diff_ratio h.mem h.ne).hasFDerivAt
    have hlhs := hder.mul (hr.comp_hasDerivAt_of_eq _ h₁ h₀)
    have hrhs := hder'.mul (hr.comp_hasDerivAt_of_eq _ hp hp₀)
    have he := hlhs.unique (hrhs.congr_of_eventuallyEq (hc.mono fun _ hy => hy.factor))
    rw [hτ₀, hq₀] at he
    simp only [Function.comp_apply, ← h₀, ← hp₀, L.ratio_eq h, L.mult_eq h,
      hu, mul_one, add_left_inj] at he
    exact he

lemma kernel (P : ℝ) (u : Phase) (hu : B u = 0) :
    phaseD (pRay g) 0 e P u = 0 := by
  have hd : DifferentiableAt ℝ L.symm.proj (L.proj e) := by
    rw [L.proj_eq h]
    exact L.symm.diff_proj h.mem h.ne
  have hn : fderiv ℝ normed e u = 0 := by
    rw [← (L.inverse h.mem).fderiv_eq, fderiv_comp _ hd (L.diff_proj h.mem h.ne),
      ContinuousLinearMap.comp_apply, hu, map_zero]
  have he := (h.stays 0).lives.p_comp_phaseD (h.stays P).lives
  rw [← he, phaseD_p_self, ContinuousLinearMap.comp_apply, hn, map_zero]

lemma pair (u : Phase) : taut e (B u) = taut e u := by
  have he : (B u).1 = u.1 :=
    congrArg (fun D => D u)
      ((L.diff_proj h.mem h.ne).hasFDerivAt.fst.unique hasFDerivAt_fst)
  rw [taut, he, taut]

variable {P : ℝ}

lemma hyper_left (hh : Pin.HyperSide g' (ν*P) e) :
    Pin.HyperSide g P e := by
  rintro u step hp ⟨C, hC⟩
  have he := hh (fun i => B (u i))
    (fun i => by rw [step, (L.linearize h P (u i)).1])
    (fun i => (L.pair h _).trans (hp i))
    ⟨‖B‖*C, fun i => ((B).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg _))⟩
  funext i
  rw [← sub_add_cancel i 1, step]
  exact L.kernel h _ _ (congrFun he _)

lemma hyper (hh : Pin.HyperSide g P e) :
    Pin.HyperSide g' (ν*P) e :=
  L.symm.hyper_left (L.transfer h) (by rwa [inv_mul_cancel_left₀ L.pos.ne'])

lemma center {u : Phase} (hc : Pin.Center g P e u) :
    Pin.Center g' (ν*P) e (B u) where
  pair := (L.pair h u).trans hc.pair
  fixed := by rw [(L.linearize h P u).1, hc.fixed]
  sign := ((L.linearize h P u).2 hc.fixed).trans_lt hc.sign

end

variable {P : ℝ} (hK : ∀ x ∈ K, rad x ∈ Icc a b) (hf : Fixed g e)
include hK hf

lemma up (hu : Pin.Up g P K e) :
    Fixed g' e ∧ Pin.Up g' (ν*P) K e ∧
      mult g' 0 e (ν*P) = mult g 0 e P ∧
      (Pin.HyperSide g P e → Pin.HyperSide g' (ν*P) e) ∧
      (Pin.Trapped g (interior K) e → Pin.Trapped g' (interior K) e) := by
  have h := equilibrium hK hf hu.toTrapped
  have hf' := (L.transfer h).fixed
  have hm := L.mult_eq h P
  refine ⟨hf', ⟨⟨?_, hf' _⟩, hm.trans_le hu.le⟩, hm, L.hyper h, ?_⟩
  · exact L.proj_eq h ▸ L.trapped hK hu.toTrapped
  · exact fun ht => L.proj_eq h ▸ L.trapped (fun x hx => hK x (interior_subset hx)) ht

lemma tangency (ht : Pin.Tangency g P K e) :
    Fixed g' e ∧ Pin.Tangency g' (ν*P) K e := by
  have h := equilibrium hK hf ht.toTrapped
  obtain ⟨hf', hu, hm, hh, he⟩ := L.up hK hf ht.toUp
  obtain ⟨u, hc⟩ := ht.center
  refine ⟨hf', hu, he ht.enclosed, hm.trans ht.neutral, hh ht.side, ⟨_, L.center h hc⟩, ?_⟩
  intro e' ht'
  have hp := ht.uniq _ (L.symm.trapped hK ht')
  have hx : rad e'.1 ∈ Icc a b := hK _ (by simpa [Pin.cage] using (ht'.stays 0).start)
  have hi := (L.symm.inverse hx).eq_of_nhds
  rwa [Function.comp_apply, hp, L.symm.symm.proj_eq h, normed_eq ht'.unit, eq_comm] at hi

end Link
end

section
namespace Link
open scoped RealArith

open Set Filter Bichar
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

/-! ## Edge correspondence

First, the sheet itself and its geometric data. A sheet acquired by
the intrinsic criterion is steady by uniqueness. On such a sheet,
the phase is unchanged at matched events.
-/

variable {ν a b : ℝ} {φ : V 3 → ℝ} {g g' : Met} (L : Link ν φ g g' a b)
variable {h : Sheet} {x : V 3} {s t : ℝ}

section
variable [EdgeFacts] (H : h.Edge g a b)
include L H

private lemma css : h.CSS g where
  valid := H.toValid
  steady := L.steady
  static t := by
    rcases lt_trichotomy 0 t with hp|rfl|hp
    · exact (H.periodic hp (L.steady _)).sheet
    · exact h.shift_zero
    · have he := h.shift_add (-t) t
      rw [(H.periodic (neg_pos.mpr hp) (L.steady _)).sheet, neg_add_cancel,
        Sheet.shift_zero] at he
      exact he.symm

omit L [EdgeFacts] in
private lemma within (s : ℝ) (x : V 3) : rad (h.phase s x).1 ∈ Icc a b :=
  H.rad_phase s x ▸ Ioo_subset_Icc_self (H.bounds s x)

omit L [EdgeFacts] in
private lemma through (x : V 3) (t : ℝ) :
    Through g (shell a b) 0 (h.phase 0 x) t := by
  refine ⟨H.lives _ _ _, fun u _ => ?_⟩
  rw [mem_tx, ← pRay_fst, H.invariant]
  exact within H _ _

variable [ChangeAPI]

private lemma image_phase (s : ℝ) (x : V 3) :
    L.proj (h.phase s x) = h.phase s x ∧
    L.ratio (h.phase s x) = 1 ∧
    h.cov g' s x = h.cov g s x := by
  have hi := L.css H
  have hz : ham (g (tx 0 (h.phase s x).1)) (h.phase s x).2 = 0 := by
    have he := congrFun (hi.cov_rest s x) 0
    rwa [Sheet.cov, cov, wav_time, L.steady.atTime, tx_zero, neg_eq_zero] at he
  obtain ⟨hp, hz'⟩ := L.horizontal (within H s x) hz
  have hu : rad (h.phase s x).2 = 1 := H.unit _ _
  rw [proj, ratio, hp, normed_eq hu, hu, div_one]
  refine ⟨rfl, rfl, ?_⟩
  rw [hi.cov_rest, Sheet.cov, cov, wav, L.steady'.atTime, hz', neg_zero]
  rfl

private lemma step_data (x : V 3) (t : ℝ) :
    let u := L.dur (h.phase 0 x) t
    let y := h.step g 0 x t
    h.step g' 0 x u = y ∧ h.m g' 0 x u = h.m g 0 x t ∧
      Lives g' 0 (h.phase 0 x) u ∧ pRay g' 0 (h.phase 0 x) u = h.phase t y := by
  obtain ⟨hp, hr, _⟩ := L.image_phase H 0 x
  obtain ⟨hl, he, hf⟩ := L.correspond (through H x t)
  rw [hp] at hl he hf
  intro u y
  obtain ⟨hp', hr', _⟩ := L.image_phase H t y
  rw [H.invariant, hp'] at he
  rw [H.invariant, hr', hr, mul_one, mul_one] at hf
  refine ⟨?_, hf, hl, he⟩
  rw [Sheet.step, he, H.angle_phase, angle_eq (h.rad_step ..)]

private lemma invariant_aux (s : ℝ) (x : V 3) (t : ℝ) :
    Lives g' s (h.phase s x) t ∧
    pRay g' s (h.phase s x) t = h.phase t (h.step g' s x t) := by
  obtain ⟨r, hr⟩ := L.dur_onto (through H x) (t-s)
  obtain ⟨he, _, hl, hp⟩ := L.step_data H x r
  rw [hr] at he hl hp
  rw [← he, Sheet.step] at hp
  have hs := (L.css H).phase_rest
  rw [Sheet.step, hs s, hs t, ← L.steady' (-s), lives_shift, pRay_shift,
    add_neg_cancel, ← sub_eq_add_neg]
  exact ⟨hl, by rwa [hs r] at hp⟩

lemma transport [Lor.PathCalc] : h.Edge g' a b where
  toValid := { H.toValid with
    conormal := fun s x v => by rw [(L.image_phase H s x).2.2, H.conormal]
    lives := fun s x t => (L.invariant_aux H s x t).1
    invariant := fun s x t => (L.invariant_aux H s x t).2 }
  toInShell := H.toInShell
  finite := by
    intro y hy
    let ψ := fun x => -ν⁻¹ * φ x
    have he : h.gap (read ν⁻¹ ψ y) = h.gap y := by
      rw [read]
      generalize ν⁻¹ * y 0 + ψ (sp y) = t
      let u := t - y 0
      have hc := congrFun (h.shift_gap u) y
      rw [(L.css H).static] at hc
      rw [hc]
      congr 1
      conv => rhs; lhs; rw [← tx_sp y]
      rw [tx_shift, show y 0 + u = t by rw [add_sub_cancel]]
    obtain ⟨T, hT⟩ := H.finite _ (he.trans_lt hy)
    obtain ⟨C, hC⟩ := L.symm.offset_bound
    refine ⟨(T-C) / ν⁻¹, fun x hx => (div_le_iff₀' L.symm.pos).mpr (sub_le_iff_le_add.mpr ?_)⟩
    refine (hT _ (L.symm.causal hx)).trans ?_
    rw [read_zero]
    gcongr
    exact (abs_le.mp (hC _ hx.left_mem)).2

end

/-! ## Angular Jacobians

An old segment corresponds to a new segment (durations differ). To
compare their angular derivatives, insert changes of slice at both
endpoints. Such a change, `slice`, only needs a short segment and has
uniformly bounded Jacobian.
-/

variable [Sheet.RayAPI]

private lemma zero_base (hc : h.CSS g) (s : ℝ) (x : V 3) (t : ℝ) :
    h.step g s x t = h.step g 0 x (t-s) ∧
    h.m g s x t = h.m g 0 x (t-s) ∧
    h.b g s x t = h.b g 0 x (t-s) ∧
    h.a g s x t = h.a g 0 x (t-s) := by
  have hr := hc.valid.raw
  simpa only [hc.static, hc.steady (-s), add_neg_cancel, sub_eq_add_neg] using
    And.intro (hr.shift_step (-s) s x t) (And.intro (hr.shift_m (-s) s x t)
      (And.intro (hr.shift_b (-s) s x t) (hr.shift_a (-s) s x t)))

private lemma step_add (hc : h.CSS g) (x : V 3) (u v : ℝ) :
    h.step g 0 (h.step g 0 x u) v = h.step g 0 x (u+v) := by
  rw [← hc.valid.raw.step_comp 0 x u (u+v), (zero_base hc u _ _).1, add_sub_cancel_left]

private def delay (_ : Link ν φ g g' a b) (h : Sheet) (x : V 3) : ℝ :=
  φ (h.phase 0 x).1

private def slice (h : Sheet) (x z : V 3) : V 3 :=
  h.step g' 0 z (L.delay h x - L.delay h z)

variable [EdgeFacts] [ChangeAPI] [Lor.PathCalc] (H : h.Edge g a b)
include L H

private lemma slice_bound :
    ∃ C > 0, ∀ x, rad x = 1 →
      L.slice h x x = x ∧
      DifferentiableAt ℝ (L.slice h x) x ∧ ‖fderiv ℝ (L.slice h x) x‖ ≤ C := by
  have hr := (L.transport H).toValid.raw
  have hc {x} (hx : rad x = 1) :
      ContDiffAt ℝ 1 (Function.uncurry (L.slice h)) (x, x) := by
    have hd : ContDiffAt ℝ 1 (L.delay h) x :=
      ((L.cd _ (within H 0 x)).of_le (by norm_num)).comp x
        (((H.reg.phase 0 hx).of_le (by norm_num)).comp x
          (contDiffAt_const.prodMk contDiffAt_id)).fst
    exact (hr.cd_step 0 hx _).comp (x, x)
      (f := fun y => (0, y.2, L.delay h y.1 - L.delay h y.2))
      (contDiffAt_const.prodMk (contDiffAt_snd.prodMk
        ((hd.comp (x, x) contDiffAt_fst).sub (hd.comp (x, x) contDiffAt_snd))))
  have hk : IsCompact {x : V 3 | rad x = 1} :=
    (isCompact_rad_le 1).of_isClosed_subset
      (isClosed_eq continuous_rad continuous_const) (fun _ hx => le_of_eq hx)
  have hf : ContinuousOn (fun x => fderiv ℝ (L.slice h x) x) {x | rad x = 1} :=
    fun _ hx => (ContDiffAt.fderiv (m := 0) (hc hx) contDiffAt_id
      (zero_add _).le).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuousOn hf
  refine ⟨max C 1, lt_max_of_lt_right zero_lt_one, fun x hx =>
    ⟨?_, ?_, le_max_of_le_left (hC x hx)⟩⟩
  · rw [slice, sub_self, hr.step_self, angle_eq hx]
  · exact ((hc hx).differentiableAt one_ne_zero).comp x
      (f := fun z => (x, z)) ((differentiableAt_const x).prodMk differentiableAt_id)

omit [Sheet.RayAPI] in
private lemma css' : h.CSS g' := L.symm.css (L.transport H)

omit [Sheet.RayAPI] [Lor.PathCalc] [ChangeAPI] in
private lemma dur_step (x : V 3) (t : ℝ) :
    L.dur (h.phase 0 x) t = ν*t + L.delay h (h.step g 0 x t) - L.delay h x := by
  rw [dur, H.invariant]
  conv => lhs; rw [(L.css H).phase_rest t]
  rfl

private lemma sandwich (x : V 3) (t : ℝ) :
    (fun z => h.step g' 0 z (L.dur (h.phase 0 x) t)) =
      L.slice h (h.step g 0 x t) ∘ (fun z => h.step g 0 z t) ∘ L.symm.slice h x := by
  funext z
  let s := L.symm.delay h x - L.symm.delay h z
  let y := h.step g 0 z (s+t)
  let u := L.dur (h.phase 0 z) (s+t)
  let d := L.delay h (h.step g 0 x t) - L.delay h y
  have hν : ν*s = L.delay h z - L.delay h x := by
    change ν * (-ν⁻¹ * L.delay h x - -ν⁻¹ * L.delay h z) = _
    rw [neg_mul, neg_mul, neg_sub_neg, mul_sub, mul_inv_cancel_left₀ L.pos.ne',
      mul_inv_cancel_left₀ L.pos.ne']
  have he : L.dur (h.phase 0 x) t = u+d := by
    unfold u d y
    rw [L.dur_step H, L.dur_step H, mul_add, hν]
    ring
  have hp : h.step g' 0 z u = y := (L.step_data H z (s+t)).1
  change _ = L.slice h _ (h.step g 0 (h.step g 0 z s) t)
  rw [step_add (L.css H), he, ← step_add (L.css' H), hp]
  rfl

private lemma bound_b :
    ∃ C > 0, ∀ x, rad x = 1 → ∀ t,
      h.b g' 0 x (L.dur (h.phase 0 x) t) ≤ C * h.b g 0 x t := by
  obtain ⟨M, hM, hm⟩ := L.symm.slice_bound (L.transport H)
  obtain ⟨N, hN, hn⟩ := L.slice_bound H
  refine ⟨N*M, mul_pos hN hM, fun x hx t => ?_⟩
  let f := L.symm.slice h x
  let p := fun z => h.step g 0 z t
  let q := L.slice h (p x)
  obtain ⟨he, df, hf⟩ := hm x hx
  obtain ⟨_, dq, hq⟩ := hn (p x) (h.rad_step ..)
  change f x = x at he
  have dp : DifferentiableAt ℝ p (f x) := by
    rw [he]
    exact H.toValid.raw.diff_step _ hx _
  have dq' : DifferentiableAt ℝ q ((p ∘ f) x) := by rwa [Function.comp_apply, he]
  rw [Sheet.b, Sheet.jac, L.sandwich H]
  change ‖fderiv ℝ (q ∘ p ∘ f) x‖ ≤ _
  rw [fderiv_comp _ dq' (dp.comp _ df), fderiv_comp _ dp df, Function.comp_apply, he,
    mul_right_comm, mul_assoc]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  exact mul_le_mul hq ((ContinuousLinearMap.opNorm_comp_le ..).trans
    (mul_le_mul_of_nonneg_left hf (norm_nonneg _))) (norm_nonneg _) hN.le

private structure Compared (h : Sheet) (g g' : Met) (C : ℝ) (x : V 3) (s t r : ℝ) : Prop where
  step : h.step g' s x t = h.step g 0 x r
  m : h.m g' s x t = h.m g 0 x r
  a : h.a g' s x t ≤ C * h.a g 0 x r
  b : h.b g' s x t ≤ C * h.b g 0 x r

private lemma compare :
    ∃ C > 0, ∀ x, rad x = 1 → ∀ s t r, L.dur (h.phase 0 x) r = t-s →
      Compared h g g' C x s t r := by
  obtain ⟨C, hC, hb⟩ := L.bound_b H
  refine ⟨C, hC, fun x hx s t r he => ?_⟩
  have hv := H.toValid.raw
  have hrev : L.dur (h.phase 0 (h.step g 0 x r)) (-r) = -(t-s) := by
    rw [← he, L.dur_step H, L.dur_step H, step_add (L.css H), add_neg_cancel,
      hv.step_self, angle_eq hx]
    ring
  obtain ⟨h₁, h₂, h₃, h₄⟩ := zero_base (L.css' H) s x t
  obtain ⟨hp, hm, -⟩ := L.step_data H x r
  rw [he] at hp hm
  refine ⟨h₁.trans hp, h₂.trans hm, ?_, by rw [h₃, ← he]; exact hb x hx r⟩
  rw [h₄, Sheet.a, Sheet.a, hp, (zero_base (L.css' H) _ _ _).2.2.1,
    (zero_base (L.css H) _ _ _).2.2.1, zero_sub, zero_sub, ← hrev]
  exact hb _ (h.rad_step ..) _

omit L [EdgeFacts] [Lor.PathCalc] [ChangeAPI] in
private lemma compared_ma {C r : ℝ} (hc : Compared h g g' C x s t r) (i : ℕ) :
    (h.m g' * h.a g' ^ i) s x t ≤ C^i * (h.m g * h.a g ^ i) 0 x r := by
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [hc.m, mul_left_comm, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h.a_nonneg ..) hc.a i)
    (H.toValid.raw.m_pos ..).le

variable {σ : ℝ}

omit [Lor.PathCalc] [Sheet.RayAPI] [ChangeAPI] [EdgeFacts] in
private lemma long (hσ : |σ| = 1) (T : ℝ) :
    ∃ T', ∀ s x t, T' ≤ σ * (t-s) →
      ∃ r, L.dur (h.phase 0 x) r = t-s ∧ T ≤ σ * (r-0) := by
  obtain ⟨D, hD⟩ := L.dur_bound
  refine ⟨ν*T+D, fun s x t ht => ?_⟩
  obtain ⟨r, hr⟩ := L.dur_onto (through H x) (t-s)
  refine ⟨r, hr, (mul_le_mul_iff_right₀ L.pos).mp ?_⟩
  have he : σ * (t-s-ν*r) ≤ D := le_trans (le_abs_self _) (by
    rw [abs_mul, hσ, one_mul, ← hr]
    exact hD _ _ (through H x r))
  rarith [ht, he]

/-! ## Dynamical conclusions -/

lemma strict_sheet {j : ℕ} (hσ : |σ| = 1) (hd : h.Strict g σ j) :
    h.Strict g' σ j := by
  obtain ⟨C, hC, hc⟩ := L.compare H
  intro i hi ε hε
  obtain ⟨T, hT⟩ := hd i hi _ (div_pos hε (pow_pos hC i))
  obtain ⟨T', hT'⟩ := L.long H hσ T
  refine ⟨T', fun s x t hx ht => ?_⟩
  obtain ⟨r, hr, htr⟩ := hT' s x t ht
  exact (compared_ma H (hc _ hx _ _ _ hr) i).trans
    ((le_div_iff₀' (pow_pos hC i)).mp (hT 0 x r hx htr))

private lemma attractor (hσ : |σ| = 1) (ha : h.Attractor g σ (fun _ => x)) :
    h.Attractor g' σ (fun _ => x) := by
  obtain ⟨C, hC, hc⟩ := L.compare H
  have hx := ha.orbit.rad 0
  refine ⟨⟨fun _ => hx, ?_⟩, ?_⟩
  · intro s t
    obtain ⟨r, hr⟩ := L.dur_onto (through H x) (t-s)
    exact (hc _ hx _ _ _ hr).step.trans (ha.orbit.step 0 r)
  · intro ε hε
    obtain ⟨T, hT⟩ := ha.decays _ (div_pos hε hC)
    obtain ⟨T', hT'⟩ := L.long H hσ T
    refine ⟨T', fun s t ht => ?_⟩
    obtain ⟨r, hr, htr⟩ := hT' s x t ht
    exact (hc _ hx _ _ _ hr).b.trans ((le_div_iff₀' hC).mp (hT 0 r htr))

private lemma basin {y : V 3} (hσ : |σ| = 1)
    (hb : h.Basin g σ (fun _ => y) 0 x) (hx : rad x = 1) :
    h.Basin g' σ (fun _ => y) s x := by
  obtain ⟨_, _, hc⟩ := L.compare H
  intro ε hε
  obtain ⟨T, hT⟩ := hb ε hε
  obtain ⟨T', hT'⟩ := L.long H hσ T
  refine ⟨T', fun t ht => ?_⟩
  obtain ⟨r, hr, htr⟩ := hT' s x t ht
  rw [(hc _ hx _ _ _ hr).step]
  exact hT r htr

variable {J : ℕ}

private lemma north_const {y : V 3} (hn : h.North g J (fun _ => x) (fun _ => y)) :
    h.North g' J (fun _ => x) (fun _ => y) where
  sourcePole := L.attractor H (by simp) hn.sourcePole
  sinkPole := L.attractor H (by simp) hn.sinkPole
  ne := hn.ne
  backward _ _ hx he := L.basin H (by simp) (hn.backward hx he) hx
  forward _ _ hx he := L.basin H (by simp) (hn.forward hx he) hx
  decay i hi := by
    obtain ⟨C, hC, hc⟩ := L.compare H
    intro ε hε
    obtain ⟨T, hT⟩ := hn.decay i hi _ (div_pos hε (pow_pos hC i))
    obtain ⟨T', hT'⟩ := L.long H (abs_one) T
    refine ⟨T', fun s t ht => ?_⟩
    obtain ⟨r, hr, htr⟩ := hT' s y t ht
    exact (compared_ma H (hc _ (hn.sinkPole.orbit.rad 0) _ _ _ hr) i).trans
      ((le_div_iff₀' (pow_pos hC i)).mp (hT 0 r htr))

lemma north_sheet {src sink : ℝ → V 3} (hn : h.North g J src sink) :
    h.North g' J src sink := by
  have hu (t) : src t = src 0 ∧ sink t = sink 0 := by
    have hp := hn.toNS.shift H.toValid.raw t
    rw [(L.css H).static, L.steady] at hp
    have hper := H.periodic zero_lt_one (L.steady _)
    obtain ⟨ha, hb⟩ := hn.toNS.unique H.toValid hper abs_one hp
    simpa only [zero_add] using And.intro (congrFun ha 0) (congrFun hb 0)
  rw [funext (fun t => (hu t).1), funext (fun t => (hu t).2)] at hn ⊢
  exact L.north_const H hn

omit H

lemma strict (hs : StrictEdge g a b J) : StrictEdge g' a b J := by
  have ht := L.transport hs.toEdge
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [← ht.eq_edge]
  · exact ht
  · exact hs.high
  · exact L.strict_sheet hs.toEdge abs_one hs.strict

lemma north {e : Phase} (hn : NorthEdge g a b J e) : NorthEdge g' a b J e := by
  have ht := L.transport hn.toEdge
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> rw [← ht.eq_edge]
  · exact ht
  · exact hn.high
  · obtain ⟨_, _, h₁, h₂⟩ := hn.north
    exact ⟨_, _, L.north_sheet hn.toEdge h₁, h₂⟩

lemma makeLaws : Laws ν φ g g' a b where
  chron := L.chron
  time := L.time_vertical
  up := L.up
  tangency := L.tangency
  not_trapped hK h _ := L.not_trapped hK h
  strict := L.strict
  north := L.north

end Link
end

theorem makeAPI [Bichar.ChangeAPI] [Lor.PathCalc] [Sheet.RayAPI] [EdgeFacts] : API :=
  ⟨fun L => Link.makeLaws L⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Clock.makeAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Clock
