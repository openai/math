module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spin.CalcSphereMode -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereIBP -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereHarmonic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive.DriveGeometry -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Mat.GeoTensorNorm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic -- internal
import Mathlib.MeasureTheory.SpecificCodomains.Pi -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# High-mode horizon response

This is the final implication in the joint harmonic surjectivity
argument ([V], C7.2–4; also target manuscript's Swing).

* `Boost.drives`: a Ricci response pairing lower bound,
  with jet estimates, implies controllability.
* `cAt_response`: joint regularity for averages of mode families.

We package the geometric results into two linear factorizations at the
fixed pole, for a base metric g as in `Drive`.

* On nice variations in the kernel of an output, horizontal dRic factors
  through the snapshot (values of metric and twist variations).
* The negative angular Laplacian of the snapshot of rotations of a nice variation
  factors through error jets (tapes of the variation and its dRic).

We also provide uniform bounds for rotation of these jets.

Combined with averaging and mode estimates, we reach the desired
surjectivity (`Boost.drives`). Indeed if a given mode fails to be fully
actuated by the average of a linear assignment, there is a unit input
mode in the kernel of the resulting output (since finite dimensional
and mode-preserving). The factorizations relate horizontal dRic of
the averaged variation to its error jets with a gain of inverse
eigenvalue. This contradicts a pairing bound, even though the bounds
are on the *unaveraged* variation: we exploit them in the form of an
integrated scalar inequality on each rotation of this input.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive

set_option autoImplicit false

-- begin internal

section
namespace Engine
open Extensions
open scoped Est TensRing

open _root_.Filter Topology Cyl
open scoped Accelerate FastAdditive

open Similarity (P R)
open Spin (act actT)

variable {g h : Met} {x q : X 4} {s : Side} {n : X 3}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Rotations -/

def U (q : X 4) := P (R q)

lemma U_mv (q x : X 4) : (U q).mv x = actT q x := Similarity.P_R_mv q x

lemma U_reg {k : ℕ∞} (q : X 4) : CAt k U q := by
  refine CAt.pi_iff.mpr fun i => CAt.pi_iff.mpr fun j => ?_
  simp_rw [← Mat.mv_axis_apply _ j i, U_mv]
  unfold CAt
  fun_prop

lemma U_mul (p q : X 4) : U (Spin.mul p q) = (U p).mm (U q) := by
  unfold U
  rw [Similarity.R_mul, Similarity.P_mm]

lemma U_one : U Spin.one = Mat.one 4 := by
  unfold U
  rw [Similarity.R_one, Similarity.P_one]

lemma U_det (hq : q ∈ shell 4) : (U q).det ≠ 0 :=
  (Similarity.spin hq).det_p

lemma actT_ne (hq : q ∈ shell 4) (hx : x ≠ 0) : actT q x ≠ 0 := by
  rw [← len_ne_zero, Spin.len_actT_of_mem hq, len_ne_zero]
  exact hx

def roll (q : X 4) (h : Met) := Similarity.pullG (R q) h

lemma roll_eq (q : X 4) (h : Met) (x : X 4) :
    roll q h x = (h (actT q x)).pull (U q) := by
  rw [← U_mv]; rfl

lemma roll_mul (p q : X 4) (h : Met) :
    roll (Spin.mul p q) h = roll q (roll p h) := by
  funext x
  simp only [roll_eq, U_mul, Spin.actT_mul, Mat.pull_mm]

lemma roll_one (h : Met) : roll Spin.one h = h := by
  funext x
  rw [roll_eq, U_one, Spin.actT_one, Mat.pull_one]

lemma roll_add (q : X 4) (g h : Met) : roll q (g+h) = roll q g + roll q h := by
  funext x
  simp only [roll_eq, Pi.add_apply, Mat.add_pull]

lemma roll_smul (q : X 4) (a : ℝ) (h : Met) : roll q (a • h) = a • roll q h := by
  funext x
  simp only [roll_eq, Pi.smul_apply, Mat.smul_pull]

lemma roll_reg {k : ℕ∞} (hh : CAt k h (actT q x)) :
    CAt k (fun p => roll p.1 h p.2) (q, x) := by
  simp_rw [roll_eq]
  have hx := hh.chain (f := fun p : X 4 × X 4 => actT p.1 p.2) (x := (q, x))
    Spin.smooth_actT.contDiffAt
  exact hx.pull ((U_reg _).chain contDiffAt_fst)

lemma roll_nice (hq : q ∈ shell 4) (hh : Nice h) : Nice (roll q h) :=
  hh.pull (Similarity.spin hq)

def pullL (q : X 4) : Mat 4 →L[ℝ] Mat 4 :=
  LinearMap.toContinuousLinearMap {
    toFun M := M.pull (U q)
    map_add' _ _ := Mat.add_pull ..
    map_smul' _ _ := Mat.smul_pull ..
  }

lemma pd_roll (hh : DifferentiableAt ℝ h (actT q x)) (i : Fin 4) :
    pd i (roll q h) x = ∑ a, U q a i • roll q (pd a h) x := by
  have hd : DifferentiableAt ℝ (actT q) x := (Spin.actTL q).differentiableAt
  rw [show roll q h = fun y => pullL q (h (actT q y)) from funext (roll_eq q h)]
  rw [pd_clm _ _ (show DifferentiableAt ℝ (fun y => h (actT q y)) x from hh.comp x hd),
    pd_comp i hh hd, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : fderiv ℝ (actT q) x = Spin.actTL q := (Spin.actTL q).fderiv
  rw [map_smul, Axes.coord_pi, pd, e, Spin.actTL_apply]
  rw [← U_mv q (axis _ i), Mat.mv_axis_apply, roll_eq]
  rfl

lemma T_act (s : Side) (q x : X 4) :
    T s (actT q x) = (U q).mv (T s x) := by
  rw [U_mv]; unfold T; rw [Spin.actT_smul]

lemma twist_roll (s : Side) (hh : DifferentiableAt ℝ h (actT q x)) :
    twist s (roll q h) x = roll q (twist s h) x := by
  funext i j
  rw [roll_eq]
  simp only [twist, pd_roll hh, roll_eq, T_act, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Mat.pull, Mat.mm, Mat.tp, Mat.mv]
  tens_ring

lemma ric_roll (hq : q ∈ shell 4) (hg : MetricAt 2 g (actT q x)) :
    ric (roll q g) x = roll q (ric g) x := by
  have e y : jac (actT q) y = U q := Mat.ext_mv fun v => by
    rw [jac_mv, U_mv]
    exact (Spin.actTL q).hasFDerivAt.fderiv_apply v
  have p : pullMetric (actT q) g = roll q g := by
    funext y; rw [pullMetric, roll_eq, e]
  have hf : CAt 3 (actT q) x := (Spin.actTL q).contDiff.contDiffAt
  rw [← p, ric_pull hg hf (by rw [e]; exact U_det hq), e, roll_eq]

lemma collar_ev (hx : x 0 < 5 * len x.tail) :
    ∀ᶠ y in 𝓝 x, y 0 < 5 * len y.tail :=
  (isOpen_lt (continuous_apply _) (by fun_prop)).mem_nhds hx

lemma dRic_roll (hg : Base g) (hh : Nice h) (hq : q ∈ shell 4)
    (hx : x ≠ 0) (hc : x 0 < 5 * len x.tail) :
    dRic g (roll q h) x = roll q (dRic g h) x := by
  have h₁ := ric_variation ((hg.metric hx).lower (by decide))
    (((roll_nice hq hh).reg _ hx).lower (by decide))
  have hy := actT_ne hq hx
  have h₂ := (pullL q).hasFDerivAt.comp_hasDerivAt _ <|
    ric_variation ((hg.metric hy).lower (by decide)) ((hh.reg _ hy).lower (by decide))
  rw [roll_eq]
  apply h₁.unique
  apply h₂.congr_of_eventuallyEq
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), ((g + t • h) (actT q x)).det ≠ 0 := by
    have he : Continuous (fun t : ℝ => ((g + t • h) (actT q x)).det) :=
      Mat.continuous_det.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact he.continuousAt.eventually_ne (by simpa using (hg.metric hy).det)
  filter_upwards [hd] with t ht
  have HM := (hg.toNice.plus (hh.scale t)).metric hy ht
  have H := ric_roll hq (HM.lower (by decide))
  rw [roll_add, roll_smul, roll_eq q (ric _)] at H
  have e : roll q g =ᶠ[𝓝 x] g :=
    (collar_ev hc).mono fun _ hz => hg.rot _ (Similarity.spin hq) _ hz
  exact (ric_congr (e.symm.add (EventuallyEq.refl _ _))).trans H

lemma act_loc (hq : q ∈ shell 4) (s : Side) (n : X 3) :
    actT q (loc s n) = loc s (act q n) := by
  simp [Spin.actT, loc, event, round, ang, Spin.len_act_of_mem hq, Spin.act_smul]

lemma act_section (hq : q ∈ shell 4) (s : Side) (hn : n ≠ 0) (w : X 4) :
    actT q (sectionTarget s n w) = sectionTarget s (act q n) (actT q w) := by
  have hne : act q n ≠ 0 := by
    rw [← len_ne_zero, Spin.len_act_of_mem hq, len_ne_zero]; exact hn
  have e : (fun y => Spin.actTL q (loc s y)) = (fun y => loc s (Spin.actL q y)) :=
    funext (act_loc hq s)
  have h : actT q (edge s n w.tail) = edge s (act q n) (act q w.tail) := by
    have hD : DifferentiableAt ℝ (loc s) (Spin.actL q n) := (loc_reg s hne).diff1
    have d := (fderiv_clm (Spin.actTL q) (loc_reg s hn).diff1 w.tail).symm
    rw [e, fderiv_chain hD (Spin.actL q).differentiableAt, (Spin.actL q).fderiv] at d
    exact d
  change actT q (_ • T s (loc s n) + edge s n w.tail) =
    _ • T s (loc s (act q n)) + edge s (act q n) _
  rw [Spin.actT_add, Spin.actT_smul, h, Spin.actT_head, Spin.actT_tail,
    ← act_loc hq, T_act, U_mv]

/-! ## Tape bounds for rotation -/

lemma U_bound (hq : q ∈ shell 4) : ‖U q‖ ≤ 1 := by
  apply Mat.norm_le zero_le_one
  intro i j
  rw [← Mat.mv_axis_apply (U q), U_mv]
  exact (norm_apply_le_len _ _).trans (by rw [Spin.len_actT_of_mem hq, len_axis])

lemma roll_bound (hq : q ∈ shell 4) (h : Met) (x : X 4) :
    ‖roll q h x‖ ≤ 16 * ‖h (actT q x)‖ := by
  rw [roll_eq, Mat.pull]
  refine (Mat.norm_mm_le _ _).trans ?_
  rw [Mat.norm_tp]
  calc
    _ ≤ 4 * (1 * (4 * (‖h (actT q x)‖ * 1))) := by
      gcongr
      · norm_num
      · exact U_bound hq
      refine (Mat.norm_mm_le _ _).trans ?_
      gcongr
      · norm_num
      · exact U_bound hq
    _ = _ := by ring

lemma pds_scale (c : ℝ) (w : List (Fin 4)) (hh : CAt w.length h x) :
    pds w (fun y => c • h y) x = c • pds w h x :=
  pds_clm (c • ContinuousLinearMap.id ℝ (Mat 4)) w hh

lemma pds_roll_bound (hq : q ∈ shell 4) (w : List (Fin 4))
    (hh : CAt w.length h (actT q x)) {R : ℝ}
    (hb : ∀ v : List (Fin 4), v.length = w.length → ‖pds v h (actT q x)‖ ≤ R) :
    ‖pds w (roll q h) x‖ ≤ 4 ^ w.length * (16 * R) := by
  induction w using List.reverseRecOn generalizing h with
  | nil =>
    simpa using (roll_bound hq h x).trans
      (mul_le_mul_of_nonneg_left (hb [] rfl) (by norm_num))
  | append_singleton w i ih =>
    have d j : CAt w.length (pd j h) (actT q x) := hh.pd j (by simp)
    have r j := (roll_reg (d j)).right
    have e : pd i (roll q h) =ᶠ[𝓝 x] (fun y => ∑ j, U q j i • roll q (pd j h) y) := by
      have t : ContinuousAt (actT q) x := (Spin.actTL q).continuous.continuousAt
      exact (t.eventually hh.ev_nat).mono fun _ hy => pd_roll (hy.diff (by simp)) i
    rw [pds_snoc, pds_congr w e,
      pds_sum w (fun j _ => contDiffAt_const.fun_smul (r j))]
    apply (norm_sum_le_of_le _ (n := fun _ => 1 * (4 ^ w.length * (16 * R))) ?_).trans
    · simp [pow_succ', mul_assoc]
    intro j _
    rw [pds_scale _ _ (r j), norm_smul]
    refine mul_le_mul ((Mat.norm_entry_le ..).trans (U_bound hq)) (ih (d j) ?_)
      (norm_nonneg _) zero_le_one
    intro v hv
    rw [← pds_snoc]
    exact hb _ (by simp [hv])

lemma tape_roll_bound (hq : q ∈ shell 4) {k : ℕ}
    (hh : CAt k h (actT q x)) (hk : k ≤ 2) :
    ‖tape k (roll q h) x‖ ≤ 256 * ‖tape k h (actT q x)‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  rintro ⟨w, hw⟩
  refine (pds_roll_bound hq w (hh.lower (by exact_mod_cast hw))
    (fun v hv => norm_le_pi_norm (tape k h _) ⟨v, hv.symm ▸ hw⟩)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have : w.length ≤ 2 := hw.trans hk
  interval_cases w.length <;> norm_num

abbrev Pack (k : ℕ) := Tape (Fin 4) (Mat 4) k
abbrev Errors := Pack 2 × Pack 1

/-- Error jets to be estimated on the **unaveraged** assignment. -/
def errors (g h : Met) (x : X 4) : Errors :=
  (tape 2 h x, tape 1 (dRic g h) x)

lemma dr_reg (hg : Base g) (hh : Nice h) (hx : x ≠ 0) : CAt 10 (dRic g h) x :=
  dRic_reg (hg.reg _ hx) (hg.metric hx).det (hh.reg _ hx)

lemma errors_roll (hg : Base g) (hh : Nice h) (hq : q ∈ shell 4)
    (hx : x ≠ 0) (hc : x 0 < 5 * len x.tail) :
    ‖errors g (roll q h) x‖ ≤ 256 * ‖errors g h (actT q x)‖ := by
  have e : dRic g (roll q h) =ᶠ[𝓝 x] roll q (dRic g h) := by
    filter_upwards [eventually_ne_nhds hx, collar_ev hc] with _ hy hcy
    exact dRic_roll hg hh hq hy hcy
  simp only [errors, Prod.norm_def, tape_congr e]
  have hy := actT_ne hq hx
  refine max_le ((tape_roll_bound hq ((hh.reg _ hy).lower (by decide)) le_rfl).trans ?_)
    ((tape_roll_bound hq ((dr_reg hg hh hy).lower (by decide)) (by decide)).trans ?_)
  · exact mul_le_mul_of_nonneg_left (le_max_left ..) (by norm_num)
  · exact mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num)

/-! ## Turning angular ellipticity into a Casimir statement -/

/-- vanishing through order one, also vanishing angular Laplacian. -/
structure Thin (f : X 4 → E) : Prop where
  reg : CAt 2 f Spin.one
  zero : f Spin.one = 0
  deriv : fderiv ℝ f Spin.one = 0
  lap : angLap f Spin.one = 0

lemma Thin.map {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : X 4 → E}
    (hf : Thin f) (A : E →L[ℝ] F) : Thin (fun p => A (f p)) where
  reg := hf.reg.clm A
  zero := by rw [hf.zero, map_zero]
  deriv := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_clm A (hf.reg.diff (by decide)), hf.deriv,
      zero_apply, map_zero]
    rfl
  lap := by rw [angLap_clm A hf.reg, hf.lap, map_zero]

lemma Thin.get {f : X 4 → Fin 4 → E} (hf : Thin f) (i : Fin 4) :
    Thin (fun p => f p i) :=
  hf.map (ContinuousLinearMap.proj i)

lemma Thin.mul_lap {a f : X 4 → ℝ} (hf : Thin f) (ha : CAt 2 a Spin.one) :
    angLap (fun p => a p * f p) Spin.one = 0 := by
  refine (angLap_smul ha hf.reg).trans ?_
  simp [hf.zero, hf.lap, rot, pd, hf.deriv]

lemma lap_entry {f : X 4 → Fin 4 → E} (hf : CAt 2 f Spin.one) (i : Fin 4) :
    angLap f Spin.one i = angLap (fun p => f p i) Spin.one :=
  (angLap_clm (ContinuousLinearMap.proj i) hf).symm

lemma Thin.pull_lap {f : Met} (hf : Thin f) :
    angLap (fun p => (f p).pull (U p)) Spin.one = 0 := by
  funext i j
  have h := hf.reg.pull (U_reg _)
  rw [lap_entry h i, lap_entry (CAt.pi_iff.mp h i) j]
  let a k l p := U p k i * U p l j
  have ha k l : CAt 2 (a k l) Spin.one := by
    unfold a; est [U_reg (k := 2) Spin.one]
  have e p : (f p).pull (U p) i j = ∑ k, ∑ l, a k l p * f p k l := by
    unfold Mat.pull Mat.mm Mat.tp a
    tens_ring
  simp_rw [e]
  have hab k l : CAt 2 (fun p => a k l p * f p k l) Spin.one :=
    (ha k l).mul ((hf.get k).get l).reg
  rw [angLap_sum (fun k _ => ContDiffAt.sum (fun l _ => hab k l))]
  apply Finset.sum_eq_zero
  intro k _
  rw [angLap_sum (fun l _ => hab k l)]
  exact Finset.sum_eq_zero fun l _ => ((hf.get k).get l).mul_lap (ha k l)

lemma pp_slice {f : X 4 → E} {t : ℝ} (hf : CAt 2 f (X.cons t n)) (i : Fin 3) :
    pd i (pd i (fun y => f (X.cons t y))) n =
      pd i.succ (pd i.succ f) (X.cons t n) := by
  rw [← pd_slice i ((hf.pd i.succ le_rfl).diff1)]
  apply pd_congr
  have h : ContinuousAt (fun y => X.cons t y) n := by fun_prop
  exact (h.eventually (hf.ev (by decide))).mono fun _ hy =>
    pd_slice i (hy.diff (by decide))

def tip := (0.25 : ℝ) • pole

lemma loc_tip (s : Side) : loc s pole = X.cons s.sign tip := by
  rw [loc, event, ang_of_mem pole_mem]; rfl

lemma angLap_tip {f : X 3 → E} (hf : CAt 2 f tip)
    (hd : fderiv ℝ f tip = 0) (ht : pd 1 (pd 1 f) tip + pd 2 (pd 2 f) tip = 0) :
    angLap f tip = 0 := by
  rw [angLap_eq hf, hd, zero_apply, smul_zero, sub_zero, Fin.sum_univ_three,
    add_assoc, ht, add_zero, pd_pd_eq_fderiv _ _ hf]
  let D := fderiv ℝ (fderiv ℝ f) tip
  change len tip ^ 2 • D pole pole - D tip tip = 0
  simp only [tip, map_smul, smul_apply, smul_smul, len_smul, len_of_mem_shell pole_mem]
  rw [mul_one, sq_abs, sq, sub_self]

lemma thin_actT {f : X 4 → E} {a : E}
    (hf : Lead (loc s pole) [2, 2] f a)
    (ht : pds [2, 2] f (loc s pole) + pds [3, 3] f (loc s pole) = 0) :
    Thin (fun p => f (actT p (loc s pole))) := by
  have hr : CAt 2 f (loc s pole) := hf.reg
  have hd : fderiv ℝ f (loc s pole) = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_eq_sum]
    exact Finset.sum_eq_zero fun i _ =>
      smul_eq_zero_of_right _ (hf.vanish [i] (by simp))
  have ha : CAt 2 (fun p => actT p (loc s pole)) Spin.one := by
    clear hf ht hr hd f
    unfold CAt; fun_prop
  refine ⟨CAt.chain ?_ ha, ?_, ?_, ?_⟩
  · rwa [Spin.actT_one]
  · rw [Spin.actT_one]
    exact hf.vanish [] (by decide)
  · refine ContinuousLinearMap.ext fun v => ?_
    have h : DifferentiableAt ℝ f (actT Spin.one (loc s pole)) := by
      rw [Spin.actT_one]; exact hr.diff (by decide)
    rw [fderiv_chain (a := fun p => actT p (loc s pole)) h (ha.diff (by decide)), Spin.actT_one, hd]
    rfl
  · rw [loc_tip] at hr hd ht ⊢
    let F y := f (X.cons s.sign y)
    have ha : angLap F tip = 0 := angLap_tip hr.slice
      (ContinuousLinearMap.ext fun v => by
        unfold F
        rw [fderiv_slice (hr.diff (by decide)), hd]
        rfl)
      (by rw [pp_slice hr, pp_slice hr]; exact ht)
    simp only [Spin.actT, X.tail_cons, X.cons_zero]
    change angLap (fun p => F (act p tip)) Spin.one = 0
    rw [Spin.angLap_act Spin.one_mem, Spin.act_one, ha, smul_zero]
    rw [Spin.act_one]
    exact hr.slice

abbrev Snapshot := Mat 4 × Mat 4

/-- Values at the pole, after rotation (or no rotation if q=1). -/
def look (s : Side) (h : Met) (q : X 4) : Snapshot :=
  (roll q h (loc s pole), roll q (twist s h) (loc s pole))

/-- Negative Casimir of the moving snapshot. -/
def cas (s : Side) (h : Met) : Snapshot := -angLap (look s h) Spin.one

lemma look_one (s : Side) (h : Met) :
    look s h Spin.one = (h (loc s pole), twist s h (loc s pole)) := by
  rw [look, roll_one, roll_one]

lemma look_reg (s : Side) (hh : Nice h) (hq : q ∈ shell 4) :
    CAt 2 (look s h) q :=
  have hx := actT_ne hq (loc_ne s pole)
  (roll_reg ((hh.reg _ hx).lower (by decide))).left.prodMk
    (roll_reg ((hh.twist_reg s hx).lower (by decide))).left

lemma look_roll (s : Side) (hh : Nice h) (hq : q ∈ shell 4) :
    look s h q = look s (roll q h) Spin.one := by
  rw [look_one, twist_roll s ((hh.reg _ (actT_ne hq (loc_ne s pole))).diff (by decide))]
  rfl

lemma cas_zero (hh : Clean h (loc s pole)) (hg : Base g)
    (hr : ∀ i, pd i (dRic g h) (loc s pole) = 0) : cas s h = 0 := by
  have a := thin_actT (hh.lead2 2 2)
    (by rw [hh.vanish _ le_rfl, hh.vanish _ le_rfl, add_zero])
  have b := thin_actT (hh.lead_twist s 2 2) (hh.pole_sum hg hr)
  have d := look_reg s hh.toNice Spin.one_mem
  rw [cas, neg_eq_zero]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ _ _) (angLap (look s h) Spin.one) = 0
    rw [← angLap_clm _ d]
    change angLap (fun p => roll p h (loc s pole)) Spin.one = 0
    simp_rw [roll_eq]
    exact a.pull_lap
  · change (ContinuousLinearMap.snd ℝ _ _) (angLap (look s h) Spin.one) = 0
    rw [← angLap_clm _ d]
    change angLap (fun p => roll p (twist s h) (loc s pole)) Spin.one = 0
    simp_rw [roll_eq]
    exact b.pull_lap

lemma look_smul (s : Side) (h : Met) (a : ℝ) (q : X 4) :
    look s (a • h) q = a • look s h q := by
  simp only [look, roll_eq, Pi.smul_apply, twist_smul, Mat.smul_pull]
  rfl

/-! ## Linear factorizations -/

def niceSpace : Submodule ℝ Met where
  carrier := {h | Nice h}
  zero_mem' := Nice.zero
  add_mem' := Nice.plus
  smul_mem' a _ hh := Nice.scale hh a

section

variable {Y Z : Type} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

structure OnNice (f : Met → Y) : Prop where
  add : ∀ g h, Nice g → Nice h → f (g+h) = f g + f h
  smul : ∀ h, Nice h → ∀ a : ℝ, f (a • h) = a • f h

def OnNice.lin {f : Met → Y} (hf : OnNice f) : niceSpace →ₗ[ℝ] Y where
  toFun v := f v.val
  map_add' v w := hf.add _ _ v.property w.property
  map_smul' a v := hf.smul _ v.property a

lemma OnNice.prod {f : Met → Y} {g : Met → Z} (hf : OnNice f) (hg : OnNice g) :
    OnNice (fun h => (f h, g h)) where
  add _ _ hu hv := Prod.ext (hf.add _ _ hu hv) (hg.add _ _ hu hv)
  smul _ hu a := Prod.ext (hf.smul _ hu a) (hg.smul _ hu a)

end

lemma factor {Y Z : Type} [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ E]
    (f : Y →ₗ[ℝ] E) (g : Y →ₗ[ℝ] Z)
    (ker : ∀ y, f y = 0 → g y = 0) :
    ∃ L : E →L[ℝ] Z, ∀ y, g y = L (f y) := by
  let K := LinearMap.ker f
  obtain ⟨I, hI⟩ := LinearMap.exists_leftInverse_of_injective _
    (K.ker_liftQ_eq_bot f le_rfl le_rfl)
  let J := K.liftQ g (fun y => ker y)
  exact ⟨(J.comp I).toContinuousLinearMap, fun y =>
    congrArg J (DFunLike.congr_fun hI (K.mkQ y)).symm⟩

lemma factor_on {Y Z : Type} [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ E]
    (f : Y →ₗ[ℝ] E) (g : Y →ₗ[ℝ] Z) (s : Submodule ℝ Y)
    (ker : ∀ y ∈ s, f y = 0 → g y = 0) :
    ∃ L : E →L[ℝ] Z, ∀ y ∈ s, g y = L (f y) := by
  obtain ⟨L, hL⟩ := factor (f.domRestrict s) (g.domRestrict s) (fun y => ker _ y.property)
  exact ⟨L, fun y hy => hL ⟨y, hy⟩⟩

lemma OnNice.factor {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ E] {f : Met → E} {g : Met → Z}
    (hf : OnNice f) (hg : OnNice g)
    (ker : ∀ h, Nice h → f h = 0 → g h = 0) :
    ∃ L : E →L[ℝ] Z, ∀ h, Nice h → g h = L (f h) := by
  obtain ⟨L, hl⟩ := Engine.factor hf.lin hg.lin (fun v => ker _ v.property)
  exact ⟨L, fun h hh => hl ⟨h, hh⟩⟩

lemma tape_scale (a : ℝ) {k : ℕ} (hh : CAt k h x) :
    tape k (a • h) x = a • tape k h x := by
  funext w
  exact pds_scale a w.val (hh.lower (by exact_mod_cast w.property))

lemma tape_nice (hx : x ≠ 0) {k : ℕ} (hk : k ≤ 12) :
    OnNice (fun h => tape k h x) where
  add _ _ ha hb := tape_add ((ha.reg _ hx).lower (by exact_mod_cast hk))
    ((hb.reg _ hx).lower (by exact_mod_cast hk))
  smul _ ha a := tape_scale a ((ha.reg _ hx).lower (by exact_mod_cast hk))

lemma dr_nice (hg : Base g) (hx : x ≠ 0) : OnNice (fun h => dRic g h x) where
  add _ _ ha hb := dRic_add ((hg.metric hx).lower (by decide))
    ((ha.reg _ hx).lower (by decide)) ((hb.reg _ hx).lower (by decide))
  smul _ _ _ := by rw [dRic_smul, Pi.smul_apply]

lemma errors_nice (hg : Base g) (hx : x ≠ 0) : OnNice (fun h => errors g h x) := by
  apply (tape_nice hx (k := 2) (by decide)).prod
  constructor
  · intro a b ha hb
    have e : dRic g (a+b) =ᶠ[𝓝 x] (dRic g a + dRic g b) :=
      (eventually_ne_nhds hx).mono fun y hy => (dr_nice hg hy).add _ _ ha hb
    rw [tape_congr e]
    exact tape_add ((dr_reg hg ha hx).lower (by decide))
      ((dr_reg hg hb hx).lower (by decide))
  · intro h hh a
    rw [dRic_smul]
    exact tape_scale _ ((dr_reg hg hh hx).lower (by decide))

/-- Finite-dimensional dependence used to pass through averages. -/
lemma errors_factor (hg : Base g) (hx : x ≠ 0) :
    ∃ L : Pack 3 →L[ℝ] Errors, ∀ h, Nice h → errors g h x = L (tape 3 h x) := by
  apply (tape_nice hx (by decide)).factor (errors_nice hg hx)
  intro h hh ht
  have hv w (hw : List.length w ≤ 3) : pds w h x = 0 :=
    congrFun ht ⟨w, hw⟩
  have hc : Clean h x := ⟨hh, hx, fun w hw => hv w (by omega)⟩
  have ht i j k : third h x i j k = 0 := hv _ le_rfl
  apply Prod.ext
  · funext w
    exact hc.vanish _ w.property
  · funext w
    change pds _ _ _ = 0
    obtain ⟨w, hw⟩ := w
    match w with
    | [] => exact (hc.lead_dRic hg 0).vanish [] (by decide)
    | [i] =>
      rw [(hc.lead_dRic hg i).eq]
      funext a b
      simp [Clean.C, ht]
    | _ :: _ :: _ => simp at hw

lemma look_nice (s : Side) (hq : q ∈ shell 4) : OnNice (fun h => look s h q) where
  add _ _ ha hb := by
    simp only [look, roll_eq, Pi.add_apply, Mat.add_pull,
      ha.twist_add hb _ (actT_ne hq (loc_ne s pole))]
    rfl
  smul h _ a := look_smul s h a q

lemma cas_nice (s : Side) : OnNice (cas s) where
  add _ _ ha hb := by
    have d := look_reg s ha Spin.one_mem
    have e := look_reg s hb Spin.one_mem
    rw [cas, cas, cas, ← neg_add, neg_inj, ← angLap_add d e]
    exact angLap_congr Spin.one_mem (look_reg s (ha.plus hb) Spin.one_mem) (d.add e)
      (eventually_mem_nhdsWithin.mono fun _ hq => (look_nice s hq).add _ _ ha hb)
  smul h hh a := by
    rw [cas, cas, funext (look_smul s h a), angLap_const_smul _ (look_reg s hh Spin.one_mem),
      smul_neg]

/-- Angular ellipticity as a linear factorization. -/
lemma cas_factor (hg : Base g) (s : Side) :
    ∃ L : Errors →L[ℝ] Snapshot, ∀ h, Nice h →
      cas s h = L (errors g h (loc s pole)) := by
  apply (errors_nice hg (loc_ne _ _)).factor (cas_nice s)
  intro h hh he
  have e := congrArg Prod.fst he
  have d := congrArg Prod.snd he
  exact cas_zero ⟨hh, loc_ne _ _, fun w hw => congrFun e ⟨w, hw⟩⟩ hg
    (fun i => congrFun d ⟨[i], le_rfl⟩)

/-- Read horizontal components M(T,·). -/
def horiz (s : Side) (n : X 3) : Mat 4 →L[ℝ] X 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun M := LinearMap.toContinuousLinearMap {
      toFun w := M.bil (T s (loc s n)) (sectionTarget s n w)
      map_add' v w := by
        rw [← Mat.bil_add_right]
        simp only [sectionTarget, Pi.add_apply, add_smul, X.tail_add, map_add]
        rw [add_add_add_comm]
      map_smul' a w := by
        rw [RingHom.id_apply, ← Mat.bil_smul_right]
        simp [sectionTarget, smul_add, smul_smul]
    }
    map_add' M N := ContinuousLinearMap.ext (fun w => Mat.add_bil ..)
    map_smul' a M := ContinuousLinearMap.ext (fun w => Mat.smul_bil ..)
  }

variable {out : Met → Response}

lemma output_nice (ho : Output g out) : OnNice out := ⟨ho.add, ho.smul⟩

/-- Horizon constraint as a linear factorization. -/
lemma horiz_factor (hg : Base g) (ho : Output g out) (s : Side) :
    ∃ L : Snapshot →L[ℝ] X 4 →L[ℝ] ℝ, ∀ h, Nice h → out h = 0 →
      horiz s pole (dRic g h (loc s pole)) = L (look s h Spin.one) := by
  let f := (look_nice s Spin.one_mem).lin
  let G := (horiz s pole).toLinearMap.comp (dr_nice hg (loc_ne s pole)).lin
  let K := LinearMap.ker (output_nice ho).lin
  have ker : ∀ v ∈ K, f v = 0 → G v = 0 := by
    rintro ⟨h, hh⟩ hk e
    change look s h Spin.one = 0 at e
    rw [look_one] at e
    exact ContinuousLinearMap.ext (horizon hg hh (ho.silent h hh hk)
      (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨L, hL⟩ := factor_on f G K ker
  exact ⟨L, fun h hh hk => hL ⟨h, hh⟩ hk⟩

/-- Both ingredients together. Will be applied to averaged modes. -/
lemma combined_factor (hg : Base g) (ho : Output g out) (s : Side) :
    ∃ L : Errors →L[ℝ] X 4 →L[ℝ] ℝ, ∀ h, Nice h → out h = 0 →
      ∀ μ : ℝ, cas s h = μ • look s h Spin.one →
        μ • horiz s pole (dRic g h (loc s pole)) = L (errors g h (loc s pole)) := by
  obtain ⟨A, hA⟩ := horiz_factor hg ho s
  obtain ⟨B, hB⟩ := cas_factor hg s
  refine ⟨A.comp B, fun h hh hk μ he => ?_⟩
  rw [hA _ hh hk, ContinuousLinearMap.comp_apply, ← hB _ hh, he, map_smul]

/-! ## Angular averaging -/

open MeasureTheory

variable {m : ℕ} {W : Response}

local instance : Fintype Side := ⟨{.inner, .outer}, fun s => by cases s <;> simp⟩

def Band (m : ℕ) : Submodule ℝ Response := Submodule.pi Set.univ (fun _ => Spin.modes m)

lemma mem_band : W ∈ Band m ↔ ∀ s, Spin.Mode m (W s) :=
  ⟨fun h s => h s trivial, fun h s _ => h s⟩

local instance : FiniteDimensional ℝ (Band m) := by
  rw [Band, ← Submodule.iSup_map_single]
  infer_instance

def move (q : X 4) (W : Response) : Response := fun s => Spin.orbit q (W s)

lemma move_mul (p q : X 4) : move (Spin.mul p q) W = move q (move p W) :=
  funext fun _ => Spin.orbit_mul ..

lemma move_band (hw : W ∈ Band m) (hq : q ∈ shell 4) : move q W ∈ Band m :=
  mem_band.mpr fun s => (mem_band.mp hw s).orbit hq

lemma move_harm (hw : W ∈ Band m) :
    IsHarm (2*m) (fun p => move p W) :=
  isHarm_pi.mpr fun s => (mem_band.mp hw s).harm

/-- Harmonic interpolation upgrades regularity in parameters at fixed rotation to
joint regularity. -/
lemma joint {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → E → F} {x : E} {k : ℕ∞}
    (hv : ∀ y, IsHarm m (fun p => f p y))
    (hx : ∀ p ∈ shell 4, CAt k (f p) x) (hq : q ≠ 0) :
    CAt k (fun z => f (ang z.2) z.1) (x, q) := by
  obtain ⟨n, p, c, hp, hc, e⟩ := Harm.exists_samples (by decide : 2 ≤ 4) m
  have h : CAt k (fun z => ∑ i, c i (ang z.2) • f (p i) z.1) (x, q) := by
    refine ContDiffAt.sum fun i _ => ?_
    have hi : IsHarm m (c i) := fun _ _ _ _ _ test => test _ (hc i)
    have d : CAt k (fun p => c i (ang p)) q :=
      (hi.smooth_ang (by decide) hq).of_le le_top
    exact (d.chain (x := (x, q)) contDiffAt_snd).smul
      ((hx _ (hp i)).chain (x := (x, q)) contDiffAt_fst)
  apply h.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (eventually_ne_nhds hq)] with z hne
  exact (e (hv _) _ (ang_mem hne)).symm

lemma joint_inv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X 4 → E → F} {x : E} {k : ℕ∞}
    (hv : ∀ y, IsHarm m (fun p => f p y))
    (hx : ∀ p ∈ shell 4, CAt k (f p) x) (hq : q ≠ 0) :
    CAt k (fun z => f (Spin.conj (ang z.2)) z.1) (x, q) := by
  have e p : Spin.conj (ang p) = ang (Spin.conj p) := by
    rw [ang, ang, Spin.len_conj, Spin.conj_smul']
  have hc : Spin.conj q ≠ 0 := by
    rw [← len_ne_zero, Spin.len_conj, len_ne_zero]
    exact hq
  simp_rw [e]
  exact (joint hv hx hc).chain (x := (x, q)) (f := fun z => (z.1, Spin.conj z.2))
    (contDiffAt_fst.prodMk (Spin.conjL.contDiff.contDiffAt.comp _ contDiffAt_snd))

abbrev Assign := Response →ₗ[ℝ] Met

/-- Conjugate the assignment: inverse-rotate input field, rotate output variation. -/
def spun (L : Assign) (W : Response) (q : X 4) : Met :=
  roll q (L (move (Spin.conj q) W))

variable {L : Assign}

/-- Assignment of nice variations on band m. -/
def Good (m : ℕ) (L : Assign) := ∀ W ∈ Band m, Nice (L W)

lemma spun_nice (h : Good m L) (hw : W ∈ Band m) (hq : q ∈ shell 4) :
    Nice (spun L W q) :=
  roll_nice hq (h _ (move_band hw (Spin.conj_mem hq)))

lemma intJet_spun (h : Good m L) (hw : W ∈ Band m) (hx : x ≠ 0) :
    IntJet 12 (area 4) (fun y p => spun L W (ang p) y) x := by
  refine intJet_area fun q hq' => ?_
  simp only [spun, roll_eq]
  have hq := ne_zero_of_mem_shell hq'
  have he := actT_ne (ang_mem hq) hx
  have hr := joint_inv (isHarm_pi.mp ((move_harm hw).map L))
    (fun _ hp => (h _ (move_band hw hp)).reg _ he) hq
  have ha : CAt 12 (fun z => ang z.2) (x, q) :=
    CAt.chain (contDiffAt_ang hq) contDiffAt_snd
  have ht : CAt 12 (fun z => actT (ang z.2) z.1) (x, q) :=
    CAt.chain Spin.smooth_actT.contDiffAt (ha.prodMk contDiffAt_fst)
  apply CAt.pull
  · exact hr.chain (x := (x, q)) (f := fun z => (actT (ang z.2) z.1, z.2))
      (ht.prodMk contDiffAt_snd)
  · exact (U_reg _).chain ha

lemma avg_eq (L : Assign) (W : Response) :
    avg L W = (fun x => ∫ p, spun L W (ang p) x ∂area 4) := by
  funext x
  change (∫ p, spun L W p x ∂area 4) = _
  apply integral_congr_ae
  filter_upwards [ae_area 4] with _ hp
  rw [ang_of_mem hp]

lemma avg_pds (h : Good m L) (hw : W ∈ Band m) (hx : x ≠ 0)
    (v : List (Fin 4)) (hv : v.length ≤ 12) :
    HasIntegral (area 4) (fun p => pds v (spun L W p) x) (pds v (avg L W) x) := by
  rw [avg_eq]
  apply ((intJet_spun h hw hx).has_pds v (by exact_mod_cast hv)).congr
  filter_upwards [ae_area 4] with _ hp
  rw [ang_of_mem hp]

lemma avg_value (h : Good m L) (hw : W ∈ Band m) (x : X 4) :
    HasIntegral (area 4) (fun p => spun L W p x) (avg L W x) := by
  by_cases hx : x ≠ 0
  · exact avg_pds h hw hx [] (by decide)
  push Not at hx
  subst x
  refine ⟨integrable_area ?_, rfl⟩
  have hv := (isHarm_pi.mp ((move_harm hw).map L) 0).continuousOn (by decide)
  have hc : ContinuousOn (fun p => L (move (Spin.conj p) W) 0) (shell 4) :=
    hv.comp Spin.conjL.continuous.continuousOn (fun _ hp => Spin.conj_mem hp)
  simp only [spun, roll_eq, Spin.actT_zero]
  have hu : Continuous U :=
    continuous_iff_continuousAt.mpr (fun p => (U_reg (k := 0) p).continuousAt)
  have hp := Mat.smooth_pull.continuous.comp_continuousOn (hc.prodMk hu.continuousOn)
  exact hp

lemma avg_nice (h : Good m L) (hw : W ∈ Band m) : Nice (avg L W) where
  reg _ hx := by rw [avg_eq]; exact (intJet_spun h hw hx).reg
  css t ht x := by
    apply (avg_value h hw (t • x)).unique
    exact (avg_value h hw x).congr ((ae_area 4).mono fun _ hp =>
      ((spun_nice h hw hp).css t ht x).symm)
  symm x i j := by
    have v i j : HasIntegral (area 4) (fun p => spun L W p x i j) (avg L W x i j) :=
      ((avg_value h hw x).clm (ContinuousLinearMap.proj i)).clm (ContinuousLinearMap.proj j)
    exact (v i j).unique ((v j i).congr ((ae_area 4).mono fun _ hp =>
      (spun_nice h hw hp).symm x j i))

lemma pi_integral {ι : Type} [Fintype ι] [CompleteSpace E] {f : X 4 → ι → E} {a : ι → E}
    (h : ∀ i, HasIntegral (area 4) (fun p => f p i) (a i)) : HasIntegral (area 4) f a := by
  have hf i := (h i).int
  exact ⟨.of_eval hf, funext fun i => (eval_integral hf i).trans (h i).eq⟩

lemma avg_errors (h : Good m L) (hw : W ∈ Band m) (hg : Base g) (hx : x ≠ 0) :
    HasIntegral (area 4) (fun p => errors g (spun L W p) x) (errors g (avg L W) x) := by
  obtain ⟨J, hJ⟩ := errors_factor hg hx
  have ht : HasIntegral (area 4) (fun p => tape 3 (spun L W p) x) (tape 3 (avg L W) x) :=
    pi_integral (fun v => avg_pds h hw hx _ (v.property.trans (by decide)))
  rw [hJ _ (avg_nice h hw)]
  exact (ht.clm J).congr ((ae_area 4).mono fun _ hp => (hJ _ (spun_nice h hw hp)).symm)

lemma avg_add (h : Good m L) {V : Response} (hw : W ∈ Band m) (hv : V ∈ Band m) :
    avg L (W+V) = avg L W + avg L V := by
  funext x
  have e q : move q (W+V) = move q W + move q V := funext fun _ => Spin.orbit_add ..
  change (∫ p, spun L (W+V) p x ∂area 4) = _
  simp only [spun, e, map_add, roll_add, Pi.add_apply]
  exact ((avg_value h hw x).add (avg_value h hv x)).eq

lemma avg_smul (L : Assign) (W : Response) (a : ℝ) :
    avg L (a • W) = a • avg L W := by
  funext x
  have e q : move q (a • W) = a • move q W := funext fun _ => Spin.orbit_smul ..
  change (∫ p, spun L (a • W) p x ∂area 4) = _
  simp only [spun, e, map_smul, roll_smul, Pi.smul_apply]
  exact integral_smul ..

lemma spun_mul (L : Assign) (W : Response) (p : X 4) (hq : q ∈ shell 4) :
    spun L (move q W) (Spin.mul p q) = roll q (spun L W p) := by
  unfold spun
  rw [← move_mul, Spin.conj_mul', ← Spin.mul_assoc', Spin.mul_conj_of_mem hq,
    Spin.one_mul', roll_mul]

lemma area_right (hq : q ∈ shell 4) (f : X 4 → E) :
    (∫ p, f (Spin.mul p q) ∂area 4) = ∫ p, f p ∂area 4 :=
  integral_area_comp (Spin.rightL q) (Spin.len_rightL hq) f

lemma avg_move (h : Good m L) (hw : W ∈ Band m) (hq : q ∈ shell 4) :
    avg L (move q W) = roll q (avg L W) := by
  funext x
  change (∫ p, spun L (move q W) p x ∂area 4) = _
  rw [roll_eq, ← area_right hq (fun p => spun L (move q W) p x)]
  simp only [spun_mul _ _ _ hq, roll_eq]
  exact ((avg_value h hw (actT q x)).clm (pullL q)).eq

def Good.spawn (h : Good m L) : Band m →ₗ[ℝ] niceSpace where
  toFun w := ⟨avg L w.val, avg_nice h w.property⟩
  map_add' v w := Subtype.ext (avg_add h v.property w.property)
  map_smul' a v := Subtype.ext (avg_smul L v.val a)

lemma move_transfer {Y : Type} [AddCommGroup Y] [Module ℝ Y]
    (hw : W ∈ Band m) (J : Band m →ₗ[ℝ] Y) {f : X 4 → Y}
    (e : ∀ p, ∀ hp : p ∈ shell 4, J ⟨_, move_band hw hp⟩ = f p) :
    IsHarm (2*m) f := by
  obtain ⟨J', he⟩ := J.exists_extend
  apply ((move_harm hw).map J').congr
  intro p hp
  exact (DFunLike.congr_fun he ⟨_, move_band hw hp⟩).trans (e p hp)

lemma cas_avg (h : Good m L) (hw : W ∈ Band m) (s : Side) :
    cas s (avg L W) = angEig 4 (2*m) • look s (avg L W) Spin.one := by
  have ha := avg_nice h hw
  have hm : IsHarm (2*m) (look s (avg L W)) := by
    apply move_transfer hw ((look_nice s Spin.one_mem).lin.comp h.spawn)
    intro p hp
    change look s (avg L (move p W)) Spin.one = _
    rw [avg_move h hw hp, ← look_roll s ha hp]
  rw [cas, (hm.eigen (by decide) (fun _ hp => look_reg s ha hp)).lap _ Spin.one_mem,
    neg_smul, neg_neg]

lemma out_band (h : Good m L) (ho : Output g out) (hw : W ∈ Band m) :
    out (avg L W) ∈ Band m := by
  have ha := avg_nice h hw
  have hm : IsHarm (2*m) (fun p => move p (out (avg L W))) := by
    apply move_transfer hw ((output_nice ho).lin.comp h.spawn)
    intro p hp
    change out (avg L (move p W)) = _
    rw [avg_move h hw hp]
    exact funext (ho.equivariant _ ha p hp)
  exact mem_band.mpr fun s => ⟨ho.field _ ha s, isHarm_pi.mp hm s⟩

/-- Input field to actual response via averaged assignment preserves band. -/
def testMap (h : Good m L) (ho : Output g out) : Band m →ₗ[ℝ] Band m :=
  ((output_nice ho).lin.comp h.spawn).codRestrict _ (fun w => out_band h ho w.property)

lemma kernel_move (h : Good m L) (ho : Output g out) (hw : W ∈ Band m)
    (hz : out (avg L W) = 0) (hq : q ∈ shell 4) :
    out (avg L (move q W)) = 0 := by
  rw [avg_move h hw hq]
  unfold roll
  funext s
  rw [ho.equivariant _ (avg_nice h hw) q hq, hz, Pi.zero_apply, Spin.orbit_zero]

/-! ## Integrating the factorization

The key identity for the averaged variation implies nonpositivity of a
rotation integral at a *fixed point*. We then integrate it on the sphere,
avoiding any need for pointwise jet error bounds. -/

def freq (m : ℕ) := angEig 4 (2*m)

def head : Errors →L[ℝ] Mat 4 :=
  (ContinuousLinearMap.proj (⟨[], by decide⟩ : TapeIdx (Fin 4) 1) :
    Pack 1 →L[ℝ] Mat 4).comp (ContinuousLinearMap.snd ℝ _ _)

def data (g : Met) (L : Assign) (W : Response) (s : Side) (n : X 3) :=
  errors g (L W) (loc s n)

def hit (g : Met) (L : Assign) (W : Response) (s : Side) (n : X 3) :=
  horiz s n (head (data g L W s n)) (W s n)

/-- Weighted Ricci test minus penalty for error jets and input power. -/
def loss (g : Met) (L : Assign) (m : ℕ) (K a : ℝ) (W : Response) (s : Side) (n : X 3) :=
  freq m * hit g L W s n -
    K * (a * len (W s n) ^ 2 + (‖data g L W s n‖ ^ 2) / a)

variable {K a : ℝ}

lemma data_reg (hg : Base g) (h : Good m L) (hw : W ∈ Band m)
    (s : Side) (hn : n ≠ 0) :
    CAt 1 (data g L W s) n := by
  have hx := loc_ne s n
  have hv := h _ hw
  have hr : CAt 1 (errors g (L W)) (loc s n) :=
    ((hv.reg _ hx).tape 2 (by decide)).prodMk ((dr_reg hg hv hx).tape 1 (by decide))
  exact hr.chain (loc_reg s hn)

lemma horiz_reg {v : E → X 4} {N : E → X 3} {D : E → Errors} {x : E}
    (s : Side) (hv : CAt 1 v x) (hN : CAt 1 N x) (hD : CAt 1 D x) (hne : N x ≠ 0) :
    CAt 1 (fun z => horiz s (N z) (head (D z)) (v z)) x := by
  have hl : CAt 2 (loc s) (N x) := loc_reg s hne
  have ht : CAt 1 (fun z => T s (loc s (N z))) x :=
    (T_reg _).chain ((hl.lower (by decide)).chain hN)
  apply (hD.clm head).bil ht
  change CAt 1 (fun z => v z 0 • T s (loc s (N z)) +
    fderiv ℝ (loc s) (N z) (v z).tail) x
  est

lemma loss_reg {N : E → X 3} {w : E → Response} {x : E}
    (hv : CAt 1 (fun z => w z s (N z)) x) (hN : CAt 1 N x)
    (hD : CAt 1 (fun z => data g L (w z) s (N z)) x) (hne : N x ≠ 0) :
    ContinuousAt (fun z => loss g L m K a (w z) s (N z)) x :=
  (continuousAt_const.mul (horiz_reg s hv hN hD hne).continuousAt).sub
    (continuousAt_const.mul
      ((continuousAt_const.mul ((continuous_len.continuousAt.comp hv.continuousAt).pow _)).add
        ((hD.continuousAt.norm.pow _).div_const a)))

lemma loss_joint (hg : Base g) (h : Good m L) (hw : W ∈ Band m)
    (s : Side) (hn : n ≠ 0) (hq : q ≠ 0) :
    ContinuousAt (fun z =>
      loss g L m K a (move (Spin.conj (ang z.2)) W) s z.1) (n, q) := by
  apply loss_reg (N := Prod.fst) _ contDiffAt_fst _ hn
  · refine joint_inv (isHarm_pi.mp (isHarm_pi.mp (move_harm hw) s))
      (fun p hp => ?_) hq
    exact ((mem_band.mp (move_band hw hp) s).smooth hn).lower le_top
  · have he y : IsHarm (2*m) (fun p => data g L (move p W) s y) := by
      let j : Band m →ₗ[ℝ] niceSpace :=
        (L.comp (Band m).subtype).codRestrict _ (fun w => h _ w.property)
      exact move_transfer hw ((errors_nice hg (loc_ne s y)).lin.comp j) (fun _ _ => rfl)
    exact joint_inv he
      (fun p hp => data_reg hg h (move_band hw hp) s hn) hq

def spunLoss (g : Met) (L : Assign) (m : ℕ) (K a : ℝ) (W : Response)
    (s : Side) (n : X 3) (q : X 4) :=
  loss g L m K a (move (Spin.conj q) W) s (act q n)

lemma spun_cont (f : X 4 → X 3 → ℝ)
    (h : ∀ n q, n ≠ 0 → q ≠ 0 → ContinuousAt (fun z => f (ang z.2) z.1) (n, q)) :
    ContinuousOn (fun z => f z.2 (act z.2 z.1)) (shell 3 ×ˢ shell 4) := by
  have hc : ContinuousOn (fun z => f z.2 z.1) (shell 3 ×ˢ shell 4) := by
    have hc' : ContinuousOn (fun z => f (ang z.2) z.1) (shell 3 ×ˢ shell 4) :=
      fun _ hz => (h _ _ (ne_zero_of_mem_shell hz.1)
        (ne_zero_of_mem_shell hz.2)).continuousWithinAt
    apply hc'.congr
    intro z hz
    dsimp only
    rw [ang_of_mem hz.2]
  apply hc.comp (f := fun z : X 3 × X 4 => (act z.2 z.1, z.2))
  · exact ((Spin.continuous_act.comp continuous_swap).prodMk continuous_snd).continuousOn
  · exact fun _ hz => ⟨Spin.act_mem hz.2 hz.1, hz.2⟩

lemma spunLoss_cont (hg : Base g) (h : Good m L) (hw : W ∈ Band m) (s : Side) :
    ContinuousOn (fun z => spunLoss g L m K a W s z.1 z.2)
      (shell 3 ×ˢ shell 4) := by
  have := spun_cont (fun q n => loss g L m K a (move (Spin.conj q) W) s n)
    (fun _ _ hn hq => loss_joint hg h hw s hn hq)
  exact this

/-! Comparison of spun loss with an integrand of vanishing integral. -/

abbrev Judge := Errors →L[ℝ] X 4 →L[ℝ] ℝ

def score (m : ℕ) (s : Side) (J : Judge) (v : X 4) : Errors →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ v).comp
    (freq m • (horiz s pole).comp head - J)

lemma score_eq (m : ℕ) (s : Side) (J : Judge) (v : X 4) (g h : Met) :
    score m s J v (errors g h (loc s pole)) =
      freq m * horiz s pole (dRic g h (loc s pole)) v -
      J (errors g h (loc s pole)) v :=
  rfl

lemma absorb (ha : 0 < a) {j : ℝ} (hj : 0 ≤ j) (hk : 256 * j ≤ K) (x y : ℝ) :
    j * (256 * y) * x ≤ K * (a * x ^ 2 + y ^ 2 / a) := by
  calc
    _ = 256 * j * (x * y) := by ring
    _ ≤ 256 * j * (a * x ^ 2 + y ^ 2 / a) := by
      gcongr
      field_simp
      linarith only [two_mul_le_add_sq (a*x) y, sq_nonneg (a*x), sq_nonneg y]
    _ ≤ _ := by gcongr

lemma judge_le (J : E →L[ℝ] X 4 →L[ℝ] ℝ) (hk : 256 * ‖J‖ ≤ K) (ha : 0 < a)
    (v : X 4) {e d : E} (he : ‖e‖ ≤ 256 * ‖d‖) :
    J e v ≤ K * (a * len v ^ 2 + ‖d‖ ^ 2 / a) := by
  refine (le_abs_self _).trans ((J.le_opNorm₂ _ _).trans ?_)
  refine le_trans ?_ (absorb ha (norm_nonneg J) hk (len v) ‖d‖)
  gcongr
  exact norm_le_len _

/-- Pairing commutes with rotation; jet bound and Young absorb the error term. -/
lemma spun_le_score (hg : Base g) (h : Good m L) (hw : W ∈ Band m)
    (s : Side) (J : Judge) (hk : 256 * ‖J‖ ≤ K) (ha : 0 < a) (hq : q ∈ shell 4) :
    spunLoss g L m K a W s pole q ≤
      score m s J (W s pole) (errors g (spun L W q) (loc s pole)) := by
  let V := move (Spin.conj q) W
  have hn := h _ (move_band hw (Spin.conj_mem hq))
  have e : V s (act q pole) = actT q (W s pole) := by
    unfold V move Spin.orbit
    rw [Spin.conj_conj', ← Spin.act_mul, Spin.conj_mul_of_mem hq, Spin.act_one]
  have hp :
      horiz s pole (dRic g (spun L W q) (loc s pole)) (W s pole) =
      hit g L V s (act q pole) := by
    change (dRic g (roll q (L V)) _).bil _ _ =
      (dRic g (L V) (loc s (act q pole))).bil _ (sectionTarget _ _ (V s (act q pole)))
    rw [dRic_roll hg hn hq (loc_ne _ _) (round_belt _ pole_ne), roll_eq, Mat.pull_bil,
      ← T_act, U_mv, act_loc hq, act_section hq _ pole_ne, e]
  rw [score_eq, hp]
  change loss g L m K a V _ _ ≤ _
  rw [loss, e, Spin.len_actT_of_mem hq]
  refine sub_le_sub_left (judge_le J hk ha _ ?_) _
  have he := errors_roll hg hn hq (loc_ne s pole) (round_belt _ pole_ne)
  rw [act_loc hq] at he
  exact he

def PoleBound (g : Met) (out : Met → Response) (K : ℝ) : Prop :=
  ∀ (m : ℕ) L, Good m L → ∀ W ∈ Band m, out (avg L W) = 0 → ∀ a > (0 : ℝ), ∀ s,
    ∫ q, spunLoss g L m K a W s pole q ∂area 4 ≤ 0

/-- Taking J from the factorization gives score zero after averaging, hence
the pole bound. -/
lemma pole_bound (hg : Base g) (ho : Output g out) :
    ∃ K ≥ 0, PoleBound g out K := by
  choose J hJ using combined_factor hg ho
  let K := max (256 * ‖J .inner‖) (256 * ‖J .outer‖)
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, fun m L h W hw hz a ha s => ?_⟩
  have hk : 256 * ‖J s‖ ≤ K := by
    cases s
    · exact le_max_left ..
    · exact le_max_right ..
  have he := hJ s _ (avg_nice h hw) hz _ (cas_avg h hw s)
  have he' : score m s (J s) (W s pole) (errors g (avg L W) (loc s pole)) = 0 := by
    rw [score_eq, ← he]
    rw [smul_apply, freq, smul_eq_mul, sub_self]
  have hs := (avg_errors h hw hg (loc_ne s pole)).clm (score m s (J s) (W s pole))
  rw [he'] at hs
  rw [← hs.eq]
  apply integral_mono_ae _ hs.int
    ((ae_area 4).mono fun _ hq => spun_le_score hg h hw s (J s) hk ha hq)
  exact integrable_area ((spunLoss_cont (K := K) (a := a) hg h hw s).comp (f := fun q => (pole, q))
    (continuousOn_const.prodMk continuousOn_id)
    (fun _ hq => ⟨pole_mem, hq⟩))

lemma bound_everywhere (ho : Output g out) (hb : PoleBound g out K)
    (h : Good m L) (hw : W ∈ Band m) (hz : out (avg L W) = 0)
    (ha : 0 < a) (s : Side) (hn : n ∈ shell 3) :
    ∫ q, spunLoss g L m K a W s n q ∂area 4 ≤ 0 := by
  obtain ⟨p, hp, rfl⟩ := Spin.act_transitive pole_mem hn
  have e q : spunLoss g L m K a (move p W) s pole (Spin.mul q p) =
      spunLoss g L m K a W s (act p pole) q := by
    rw [spunLoss, spunLoss, Spin.act_mul, Spin.conj_mul', ← move_mul,
      ← Spin.mul_assoc', Spin.mul_conj_of_mem hp, Spin.one_mul']
  simp_rw [← e]
  rw [area_right hp]
  exact hb m L h _ (move_band hw hp) (kernel_move h ho hw hz hp) a ha s

lemma select_rotation (f : Side → X 3 → X 4 → ℝ)
    (hc : ∀ s, ContinuousOn (Function.uncurry (f s)) (shell 3 ×ˢ shell 4))
    (hb : ∀ s, ∀ n ∈ shell 3, ∫ q, f s n q ∂area 4 ≤ 0) :
    ∃ q ∈ shell 4, total (fun s n => f s n q) ≤ 0 := by
  let F s q := ∫ n, f s n q ∂area 3
  have hi s : Integrable (Function.uncurry (f s)) ((area 3).prod (area 4)) := by
    rw [← restrict_area 3, ← restrict_area 4, Measure.prod_restrict]
    exact (hc s).integrableOn_compact ((isCompact_shell _).prod (isCompact_shell _))
  have hF s : Integrable (F s) (area 4) := (hi s).integral_prod_right
  have hbi s : ∫ q, F s q ∂area 4 ≤ 0 := by
    unfold F
    rw [← integral_integral_swap (hi s)]
    exact integral_nonpos_of_ae ((ae_area _).mono (hb s))
  by_contra! hp
  have hpos : 0 < ∫ q, F .inner q + F .outer q ∂area 4 := by
    apply (integral_pos_iff_support_of_nonneg_ae _
      ((hF .inner).add (hF .outer))).mpr
    · apply (area_univ_pos (d := 4) (by decide)).trans_le
      exact measure_mono_ae ((ae_area 4).mono fun _ h _ => (hp _ h).ne')
    · exact (ae_area 4).mono fun _ h => (hp _ h).le
  rw [integral_add (hF _) (hF _)] at hpos
  exact hpos.not_ge (add_nonpos (hbi _) (hbi _))

lemma area_act (hq : q ∈ shell 4) (f : X 3 → ℝ) :
    (∫ n, f (act q n) ∂area 3) = ∫ n, f n ∂area 3 :=
  integral_area_comp (Spin.actL q) (Spin.len_act_of_mem hq) f

lemma power_move (W : Response) (hq : q ∈ shell 4) : power (move q W) = power W := by
  have h s :
      (∫ n, len (move q W s n)^2 ∂area 3) = ∫ n, len (W s n)^2 ∂area 3 := by
    simp_rw [move, Spin.orbit, Spin.len_actT_of_mem (Spin.conj_mem hq)]
    exact area_act hq (fun n => len (W s n)^2)
  exact congrArg₂ (· + ·) (h .inner) (h .outer)

/-- Pole bound and Fubini produce an unaveraged mode with nonpositive integral
of loss (to contradict the boost estimates). -/
lemma low_loss (hg : Base g) (ho : Output g out) (hb : PoleBound g out K)
    (h : Good m L) (hw : W ∈ Band m) (hz : out (avg L W) = 0)
    (ha : 0 < a) :
    ∃ V ∈ Band m, power V = power W ∧ total (loss g L m K a V) ≤ 0 := by
  obtain ⟨q, hq, he⟩ := select_rotation (spunLoss g L m K a W)
    (spunLoss_cont hg h hw) (fun s _ hn => bound_everywhere ho hb h hw hz ha s hn)
  refine ⟨_, move_band hw (Spin.conj_mem hq), power_move W (Spin.conj_mem hq), ?_⟩
  unfold total spunLoss at he
  rwa [area_act hq, area_act hq] at he

/-! ## Closing the estimates -/

lemma total_mul (c : ℝ) (f : Side → X 3 → ℝ) :
    total (fun s n => c * f s n) = c * total f := by
  rw [total, integral_const_mul, integral_const_mul, ← mul_add]
  rfl

/-- Upper budget on the total, for bookkeeping. -/
structure Upper (f : Side → X 3 → ℝ) (c : ℝ) : Prop where
  cont : ∀ s, ContinuousOn (f s) (shell 3)
  le : total f ≤ c

namespace Upper

variable {f g : Side → X 3 → ℝ} {a b : ℝ}

lemma int (hf : Upper f a) (s : Side) : Integrable (f s) (area 3) :=
  integrable_area (hf.cont s)

lemma mono (hf : Upper f a) (hc : ∀ s, ContinuousOn (g s) (shell 3))
    (h : ∀ s n, g s n ≤ f s n) : Upper g a := by
  refine ⟨hc, le_trans (add_le_add ?_ ?_) hf.le⟩
  all_goals exact integral_mono (integrable_area (hc _)) (hf.int _) (h _)

lemma add (hf : Upper f a) (hg : Upper g b) :
    Upper (fun s n => f s n + g s n) (a+b) where
  cont s := (hf.cont s).add (hg.cont s)
  le := by
    rw [total, integral_add (hf.int _) (hg.int _), integral_add (hf.int _) (hg.int _),
      add_add_add_comm]
    exact add_le_add hf.le hg.le

lemma scale (hf : Upper f a) (hb : 0 ≤ b) : Upper (fun s n => b * f s n) (b*a) where
  cont s := continuousOn_const.mul (hf.cont s)
  le := by rw [total_mul]; exact mul_le_mul_of_nonneg_left hf.le hb

lemma sum {ι : Type} {f : ι → Side → X 3 → ℝ} {a : ι → ℝ}
    (h : ∀ i, Upper (f i) (a i)) (t : Finset ι) :
    Upper (fun s n => ∑ i ∈ t, f i s n) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => continuousOn_const, by simp [total]⟩
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i).add ih

end Upper

def count (k : ℕ) : ℝ := Fintype.card (TapeIdx (Fin 4) k)
def factorCost := count 2 + count 1

lemma upper_pack {k : ℕ} {m ε : ℝ} (hm : 1 ≤ m) (he : 0 ≤ ε)
    (hc : ∀ s, ContinuousOn (fun n => tape k h (loc s n)) (shell 3))
    (hs : smallOn k m ε h) :
    Upper (fun s n => ‖tape k h (loc s n)‖^2) (count k * (m^k * ε)^2) := by
  have hi (w : TapeIdx (Fin 4) k) :
      Upper (fun s n => ‖tape k h (loc s n) w‖^2) ((m^k * ε)^2) := by
    refine ⟨fun s => ((continuous_apply w).comp_continuousOn (hc s)).norm.pow _, ?_⟩
    apply (hs _ w.property).trans
    gcongr
    exact w.property
  have hz := Upper.sum hi Finset.univ
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hz
  refine hz.mono (fun s => (hc s).norm.pow _) ?_
  intro s n
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i => ?_
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg
    ‖tape k h (loc s n) j‖) (Finset.mem_univ _))

variable {ε : ℝ}

lemma upper_errors (hg : Base g) (h : Good m L) (hw : W ∈ Band m)
    (hm : 1 ≤ (m : ℝ)) (he : 0 ≤ ε)
    (hs : smallOn 2 m ε (L W))
    (ht : smallOn 1 m (ε*m) (dRic g (L W))) :
    Upper (fun s n => ‖data g L W s n‖^2) (factorCost * ((m : ℝ)^2 * ε)^2) := by
  have hc s : ContinuousOn (data g L W s) (shell 3) := fun _ hn =>
    (data_reg hg h hw s (ne_zero_of_mem_shell hn)).continuousAt.continuousWithinAt
  have h₁ := upper_pack hm he (fun s => (hc s).fst) hs
  have h₂ := upper_pack hm (show 0 ≤ ε * m by positivity) (fun s => (hc s).snd) ht
  rw [show (m : ℝ)^1 * (ε * m) = (m : ℝ)^2 * ε by ring] at h₂
  rw [factorCost, add_mul]
  refine (h₁.add h₂).mono (fun s => (hc s).norm.pow _) (fun s n => ?_)
  simp only [data, errors, Prod.norm_def]
  exact sq_max _ _
where
  sq_max (a b : ℝ) : max a b ^ 2 ≤ a^2 + b^2 := by
    rcases max_choice a b with h | h <;> rw [h] <;> simp [sq_nonneg]

lemma power_cont (hw : W ∈ Band m) (s : Side) :
    ContinuousOn (fun n => len (W s n)^2) (shell 3) :=
  fun _ hn =>
    ((continuous_len.continuousAt.comp ((mem_band.mp hw s).smooth
      (ne_zero_of_mem_shell hn)).continuousAt).pow 2).continuousWithinAt

lemma loss_ineq (hg : Base g) (h : Good m L) (hw : W ∈ Band m)
    (hm : 1 ≤ (m : ℝ)) (he : 0 < ε) (hk : 0 ≤ K) (hp : power W = 1)
    (hs : smallOn 2 m ε (L W))
    (ht : smallOn 1 m (ε*m) (dRic g (L W)))
    (hl : total (loss g L m K ((m : ℝ)^2 * ε) W) ≤ 0) :
    freq m * pairing W (dRic g (L W)) ≤ K * (1 + factorCost) * ((m : ℝ)^2 * ε) := by
  let a := (m : ℝ)^2 * ε
  have ha : 0 < a := by unfold a; positivity
  have hv : Upper (fun s n => len (W s n)^2) 1 := ⟨power_cont hw, hp.le⟩
  have hd := upper_errors hg h hw hm he.le hs ht
  have hL : Upper (loss g L m K a W) 0 := by
    refine ⟨fun s n hn => ?_, hl⟩
    have hne := ne_zero_of_mem_shell hn
    exact (loss_reg (N := id) (w := fun _ => W)
      (((mem_band.mp hw s).smooth hne).lower le_top)
      contDiffAt_id (data_reg hg h hw s hne) hne).continuousWithinAt
  have hub := (hL.add (((hv.scale ha.le).add (hd.scale (inv_nonneg.mpr ha.le))).scale hk)).le
  have d : a⁻¹ * (factorCost * ((m : ℝ)^2 * ε)^2) = factorCost * a := by
    change a⁻¹ * (factorCost * a^2) = factorCost * a
    field_simp
  rw [zero_add, mul_one, d] at hub
  simp only [loss, div_eq_inv_mul, sub_add_cancel, total_mul] at hub
  apply hub.trans
  change K * (a + factorCost * a) ≤ K * (1 + factorCost) * a
  exact le_of_eq (by ring)

lemma power_pos (hw : W ∈ Band m) (hne : W ≠ 0) : 0 < power W := by
  contrapose! hne
  let f s n := len (W s n)^2
  let F s := ∫ n, f s n ∂area 3
  have hp s : (0 : ℝ) ≤ F s := integral_nonneg (fun _ => sq_nonneg _)
  change F .inner + F .outer ≤ 0 at hne
  funext s n
  change W s n = 0
  have hz : F s = 0 := by cases s <;> linarith only [hp .inner, hp .outer, hne]
  have hc := power_cont hw s
  have he : f s =ᵐ[area 3] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _) (integrable_area hc)).mp hz
  have hv := mem_band.mp hw s
  by_cases hn : n = 0
  · rw [hn, hv.at_zero]
  simpa [hv.radial] using eqOn_of_ae_area (g := fun _ => 0) hc continuousOn_const he (ang_mem hn)

lemma power_smul (W : Response) (a : ℝ) :
    power (a • W) = a^2 * power W := by
  simp only [power, Pi.smul_apply, len_smul, mul_pow, sq_abs, total_mul]

/-- Finite-dimensional surjectivity from testing on normalized vectors. -/
lemma unit_surj {Y : Type} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    (L : Y →ₗ[ℝ] Y) (p : Y → ℝ) (hp : ∀ v, v ≠ 0 → 0 < p v)
    (hs : ∀ v, ∀ a : ℝ, p (a • v) = a^2 * p v)
    (hk : ∀ v, p v = 1 → L v ≠ 0) : Function.Surjective L := by
  rw [← LinearMap.injective_iff_surjective, injective_iff_map_eq_zero]
  intro v hz
  by_contra hne
  have h := hp v hne
  apply hk ((Real.sqrt (p v))⁻¹ • v)
  · rw [hs, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  · rw [map_smul, hz, smul_zero]

/-! ## Surjectivity -/

lemma freq_bound (m : ℕ) : (m : ℝ)^2 ≤ freq m := by
  unfold freq angEig
  push_cast
  nlinarith only [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]

variable {V : Submodule ℝ Met}

/-- Output attainable by allowable nice variations. -/
def attainable (V : Submodule ℝ Met) (ho : Output g out) : Submodule ℝ Response :=
  (V.comap niceSpace.subtype).map (output_nice ho).lin

lemma high_bands (boost : Boost g V) (hg : Base g) (ho : Output g out) :
    ∃ M, ∀ m ≥ M, Band m ≤ attainable V ho := by
  obtain ⟨K, hk, hb⟩ := pole_bound hg ho
  obtain ⟨c, hc, h⟩ := boost
  obtain ⟨ε, he, hec⟩ : ∃ ε > (0 : ℝ), K * (1 + factorCost) * ε < c := by
    have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * (1 + factorCost) * ε < c :=
      (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul _)).eventually_lt_const
        (by simpa using hc)
    exact (eventually_mem_nhdsWithin.and hε).exists
  obtain ⟨M, hM⟩ := h ε he
  refine ⟨M+1, fun m hm W hw => ?_⟩
  have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  obtain ⟨L, hL⟩ := hM m (by omega)
  have gd : Good m L := fun w hw => (hL w (mem_band.mp hw)).1
  have surj : Function.Surjective (testMap gd ho) := by
    refine unit_surj _ (fun v => power v.val)
      (fun v hv => power_pos v.property (fun e => hv (Subtype.ext e))) (fun _ => power_smul _) ?_
    rintro ⟨w, hw⟩ hp hz'
    have hz : out (avg L w) = 0 := congrArg Subtype.val hz'
    obtain ⟨v, hv, hvp, hl⟩ := low_loss hg ho hb gd hw hz (show 0 < (m : ℝ)^2 * ε by positivity)
    have pv := hvp.trans hp
    obtain ⟨hs, ht, hle⟩ := (hL v (mem_band.mp hv)).2.2 pv
    refine lt_irrefl _ ((loss_ineq hg gd hv h1 he hk pv hs ht hl).trans_lt ?_)
    calc
      _ = (m : ℝ)^2 * (K * (1 + factorCost) * ε) := by ring
      _ < (m : ℝ)^2 * c := by gcongr
      _ ≤ _ := mul_le_mul (freq_bound m) hle hc.le ((sq_nonneg _).trans (freq_bound m))
  obtain ⟨v, hv⟩ := surj ⟨W, hw⟩
  exact ⟨gd.spawn v, (hL _ (mem_band.mp v.property)).2.1, congrArg Subtype.val hv⟩

lemma high_total {M : ℕ} {U : Submodule ℝ Response}
    (h : ∀ m ≥ M, Band m ≤ U) (hw : ∀ s, W s ∈ Spin.high M) : W ∈ U := by
  suffices Submodule.pi Set.univ (fun _ => Spin.high M) ≤ U from this (fun s _ => hw s)
  rw [← Submodule.iSup_map_single]
  refine iSup_le fun s => Submodule.map_le_iff_le_comap.mpr ?_
  exact iSup_le fun m => iSup_le fun hm =>
    (Submodule.le_comap_single_pi (fun _ => Spin.modes m)).trans
      (Submodule.comap_mono (h m hm))

end Engine
end

-- end internal

/-! ## API -/

public section

open Cyl

/-- Joint high-mode driving. See file overview. -/
theorem Boost.drives {g : Met} {out : Met → Response} {V : Submodule ℝ Met}
    (h : Boost g V) (hg : Base g) (hout : Output g out) : Drives out V := /-impl-/ by
  obtain ⟨M, hM⟩ := Engine.high_bands h hg hout
  refine ⟨M, fun W hw => ?_⟩
  obtain ⟨h, hv, he⟩ := Engine.high_total hM hw
  exact ⟨h.val, hv, he⟩

section Average

variable {m : ℕ} {k : ℕ∞} {W : Response}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Regularity is joint for the images of rotated fields. -/
lemma cAt_response {L : Response →ₗ[ℝ] (E → F)} {x : E}
    (hW : ∀ s, Spin.Mode m (W s))
    (hL : ∀ U : Response, (∀ s, Spin.Mode m (U s)) → CAt k (L U) x)
    {q : X 4} (hq : q ≠ 0) :
    CAt k (fun z => L (fun s => Spin.orbit (ang z.2) (W s)) z.1) (x, q) := /-impl-/ by
  have hw := Engine.mem_band.mpr hW
  exact Engine.joint (isHarm_pi.mp ((Engine.move_harm hw).map L))
    (fun _ hp => hL _ (Engine.mem_band.mp (Engine.move_band hw hp))) hq

end Average

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Cycle.Drive
