module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardExactAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Radii
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.GeoSeam
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Eye.ReverseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteFoyerAdmit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Boiler.Snow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.Cov
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Speaker.OutwardEmitPanel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlBankSafe
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlOpticPrismField
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.API
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.KnitWeft
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.Roll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Masks
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound

/-!
# Spectral gaps, rank drops and admissibility

Proof for station passage, PRS IV.D, used to realize the infinite path.

* Soft tests: `Broker.ctrl`, `Broker.pin`. Here we go between
  acceleration variables internal to the high frequency match
  and chamber waves. We keep track especially of period twists
  (real probes) and costs. A soft test needn't be answered
  exactly at the candidate metric; we allow per-job adjustment.
* Using also the rough test, apply the exact solver
  (`Equipment.safe`, `Equipment.sharp`).
* Spectral tests and station admission (`Equipment.passage`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon

set_option autoImplicit false

set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

section
open SmoothBranching.Extensions

open _root_.Set _root_.Filter Topology MeasureTheory
open SmoothBranching SmoothBranching.Ground SmoothBranching.Ultra SmoothBranching.EAlg SmoothBranching.Micro Replay Storm
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise _root_.ContDiff

sb_fix_matrix

theorem fin_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

/-! ## Confined fields on the torus -/

/-- On the chamber, use the given field. For its periodic copies
use spatial periodicity. -/
def spool (f : Wave) : Ground (Ten ℝ) :=
  fun t x => f (tx t (Cyl.wrap x))

theorem spool_per (f : Wave) : (spool f).Per univ := by
  intro t _ x k
  rw [spool, spool, Cyl.wrap_grid]

theorem spool_germ (f : Wave) (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    (spool f).uncurry =ᶠ[𝓝 y] f := by
  have : ‖sp y‖ < 1 / 2 := ((norm_le_rad _).trans hy).trans_lt (by norm_num)
  filter_upwards [continuous_sp.norm.continuousAt.eventually (gt_mem_nhds this)] with x hx
  rw [uncurry_apply, spool, Cyl.wrap_eq hx, tx_sp]

theorem spool_eq (f : Wave) (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    (spool f).uncurry y = f y :=
  (spool_germ f y hy).self_of_nhds

section
variable {f : Wave}

theorem spool_out (hf : Confined f) : InBall 0.12 (spool f) := by
  intro t x hx
  by_contra hn
  have hh := hf _ hn
  obtain ⟨k, hk⟩ := Cyl.exists_wrap_grid x
  rw [sp_tx, ← hk] at hh
  exact (Ha.mem_outer.mp hx).not_ge ((Ha.torRad_min _ k).trans hh)

theorem confined_off (hf : Confined f) {y : V 4} (hy : 0.12 < rad (sp y)) :
    f =ᶠ[𝓝 y] 0 :=
  ((continuous_rad.comp continuous_sp).continuousAt.eventually (lt_mem_nhds hy)).mono
    (fun y hy => by_contra fun hn => hy.not_ge (hf y hn))

theorem spool_back (hf : Confined f) (y : V 4) :
    ∃ e : V 4, (e + y) 0 = y 0 ∧ (spool f).uncurry =ᶠ[𝓝 y] fun x => f (e + x) := by
  obtain ⟨k, hk⟩ := Cyl.exists_wrap_grid (sp y)
  let e := tx 0 (grid k)
  have h0 (y : V 4) : (e + y) 0 = y 0 := by unfold e; rw [Pi.add_apply, tx_zero, zero_add]
  have hsp (y : V 4) : sp (e + y) = sp y + grid k := by rw [sp_add, sp_tx, add_comm]
  refine ⟨e, h0 y, ?_⟩
  have hy : ‖sp (e + y)‖ < 3 / 4 := by
    rw [hsp, hk]
    exact (Cyl.norm_wrap _).trans_lt (by norm_num)
  have hc : Continuous (fun x => ‖sp (e + x)‖) :=
    (continuous_sp.comp (continuous_const.add continuous_id')).norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hy)] with x hx
  have hs : Cyl.Short (curry f ((e + x) 0)) := by
    intro v hn
    have := hf _ hn
    rw [sp_tx] at this
    exact ((norm_le_rad _).trans this).trans (by norm_num)
  have hj := hs.wrap_eq (x := sp (e + x)) hx
  rw [Cyl.wrapFun, curry_apply, curry_apply, tx_sp, hsp, Cyl.wrap_grid, h0] at hj
  exact hj

theorem spool_cd (hf : Confined f) {k : ℕ}
    (h : ∀ y, rad (sp y) ≤ 0.121 → ContDiffAt ℝ k f y) :
    (spool f).Class k univ := by
  have he (y : V 4) : ContDiffAt ℝ k f y := by
    rcases le_or_gt (rad (sp y)) 0.121 with hy | hy
    · exact h y hy
    · exact contDiffAt_const.congr_of_eventuallyEq
        (confined_off hf ((by norm_num : (0.12 : ℝ) < 0.121).trans hy))
  intro t _ x
  obtain ⟨e, _, he'⟩ := spool_back hf (tx t x)
  exact ((he _).comp _ (contDiffAt_const.add contDiffAt_id)).congr_of_eventuallyEq he'

theorem spool_jet {f : Hy Wave} {b : Budget} {k : ℕ} {P : Hy ℝ}
    (hf : Ev (Confined f))
    (h : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 P) → JetAt b k 1 f y)
    (x : Hy (V 4)) (hx : Ev (x 0 ∈ Icc 0 P)) :
    JetAt b k 1 (spool f).uncurry x := by
  have he (y : Hy (V 4)) (ht : Ev (y 0 ∈ Icc 0 P)) : JetAt b k 1 f y := by
    rcases ev_or.mp (.of_forall (le_or_gt (rad (sp y)) 0.121)) with hy | hy
    · exact h y (hy.and ht)
    · apply JetAt.zero.congr
      filter_upwards [hf, hy] with i hf hy
      exact confined_off hf ((by norm_num : (0.12 : ℝ) < 0.121).trans hy)
  obtain ⟨e, hb⟩ := ev_exists.mp (hf.mono fun hf => spool_back hf x)
  refine (JetAt.comp_add_left e (he _ ?_)).congr hb.right
  filter_upwards [hb.left, hx] with i hb hx
  rwa [hb]

end

/-! ## The two probes -/

theorem project_fuse (z : ℂ) (a b : Ten ℝ) :
    project z (fuse (a, b)) = z.re • a - z.im • b :=
  funext fun _ => Complex.mul_re _ _

theorem probe_fuse (a : Bool → Ten ℝ) (i : Bool) :
    project (probe i) (fuse (a false, a true)) = a i := by
  rw [project_fuse]
  cases i <;> simp [probe]

theorem project_smul (z z' : ℂ) (x : Ten ℂ) :
    project z (z' • x) = project (z * z') x :=
  funext fun _ => congrArg Complex.re (mul_assoc _ _ _).symm

theorem probe_ext {x y : Ten ℂ} (h : ∀ i, project (probe i) x = project (probe i) y) :
    x = y := by
  have h' := congrArg fuse (congrArg₂ Prod.mk (h false) (h true))
  simpa only [probe, fuse_project] using h'

theorem probe_strict {x : Hy (Ten ℂ)} {b : Budget}
    (h : ∀ i, ‖project (probe i) x‖ ≺[b] 1) : ‖x‖ ≺[b] 1 := by
  have he : Ev (‖x‖ ≤ ‖project (probe false) x‖ + ‖project (probe true) x‖) := by
    refine .of_forall ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_)
    refine (Complex.norm_le_abs_re_add_abs_im (x j)).trans (add_le_add ?_ ?_)
    · simpa only [probe, project_apply, one_mul, Real.norm_eq_abs] using
        norm_le_pi_norm (project (probe false) x) j
    · simpa [probe, project_apply] using norm_le_pi_norm (project (probe true) x) j
  ugrow [he, h false, h true]

theorem probe_strict_scalar {x : Hy ℂ} {b : Budget}
    (h : ∀ i, (probe i * x).re ≺[b] 1) : ‖x‖ ≺[b] 1 := by
  have he : Ev (‖x‖ ≤ |(probe false * x).re| + |(probe true * x).re|) := by
    simpa [probe] using Ev.of_forall (Complex.norm_le_abs_re_add_abs_im x)
  ugrow [he, h false, h true]

/-! ## Making the torus field -/

section

variable {f : Bool → Wave}

/-- Recast a chamber pair as a field on the spatial torus. -/
def coil (f : Bool → Wave) : Ground (Ten ℂ) :=
  fun t x => fuse (spool (f false) t x, spool (f true) t x)

theorem coil_per (f : Bool → Wave) : (coil f).Per univ := by
  intro t ht x k
  rw [coil, coil, spool_per _ _ ht, spool_per _ _ ht]

theorem coil_out (hf : ∀ i, Confined (f i)) : InBall 0.12 (coil f) := by
  intro t x hx
  rw [coil, spool_out (hf _) t x hx, spool_out (hf _) t x hx]
  exact map_zero fuse

theorem coil_zero : coil 0 = 0 :=
  funext fun _ => funext fun _ => map_zero fuse

theorem pairing_coil (f : Bool → Wave) (i : Bool) :
    pairing (coil f) (probe i) = spool (f i) :=
  funext fun t => funext fun x => probe_fuse (fun i => spool (f i) t x) i

theorem coil_twist {P : ℝ} {z : ℂ}
    (ht : ∀ i y, f i (y + tx P 0) =
      (probe i * z).re • f false y - (probe i * z).im • f true y) :
    Twist P z (coil f) := by
  intro t
  funext x
  apply probe_ext
  intro i
  rw [← pairing_project, pairing_coil, Pi.smul_apply, project_smul, coil, project_fuse]
  simpa only [spool, ← tx_add, add_zero] using ht i (tx t (Cyl.wrap x))

theorem coil_cd {k : ℕ} (hf : ∀ i, Confined (f i))
    (h : ∀ i y, rad (sp y) ≤ 0.121 → ContDiffAt ℝ k (f i) y) :
    (coil f).Class k univ :=
  fun t ht x => (fuse (I := SymIx)).contDiff.contDiffAt.comp _
    ((spool_cd (hf false) (h _) t ht x).prodMk (spool_cd (hf true) (h _) t ht x))

theorem coil_iso {f : Hy (Bool → Wave)} {b : Budget} {k : ℕ} {P : Hy ℝ}
    (hp : Ev (0 < P))
    (hf : Ev (∀ i, Confined (f i)))
    (h : ∀ (i : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 P) →
      JetAt b k 1 (f i) y) :
    coil f ≲g[b, Iso k (Icc 0 P)] 1 := by
  apply GBound.iso_of_jet (hp.mono Span.Icc)
  intro x hx
  have H (i : Bool) := spool_jet (hf.mono (fun hf => hf i)) (h i) x hx
  exact ((H false).prodMk (H true)).map fuse

end

section

variable {E : Type*} [NormedAddCommGroup E] {b : Budget}

/-- To check smallness of a residual, check in just the chamber. -/
theorem strict_periodic {r : ℝ} {v : Hy (Ground E)}
    (hp : Ev (v.Per univ)) (hv : Ev (InBall r v)) {t : Hy ℝ} {x : Hy (V 3)}
    (h : ∀ y : Hy (V 3), Ev (rad y ≤ r) → ‖v t y‖ ≺[b] 1) :
    ‖v t x‖ ≺[b] 1 := by
  apply strict_congr _ (hp.mono fun hp => (Cyl.tPer_wrap (hp t (mem_univ _)) x).symm)
  rcases ev_or.mp (.of_forall (le_or_gt (rad (Cyl.wrap x)) r)) with hx | hx
  · exact h _ hx
  · apply strict_zero
    filter_upwards [hv, hx] with i hv hx
    apply hv
    rwa [Ha.mem_outer, Ha.torRad_eq (Ha.mem_cube.mpr (Cyl.norm_wrap x))]

end

/-! ## The twisted column -/

section

variable {P : ℝ} {z : ℂ} {b : Band}

/-- Column with the required twist. -/
def pole (P : ℝ) (z : ℂ) (b : Band) : Ground (Ten ℂ) :=
  coil fun i => roll P z b.column (probe i)

theorem pole_per : (pole P z b).Per univ :=
  coil_per _

theorem pole_class (h : Interlace P z (roll P z b.column)) (k : ℕ) :
    (pole P z b).Class k univ :=
  coil_cd (fun _ => h.support _) fun _ _ _ =>
    ((h.cd _).of_le (fin_le_infty k)).contDiffAt

theorem pole_out (h : Interlace P z (roll P z b.column)) :
    InBall 0.12 (pole P z b) :=
  coil_out fun _ => h.support _

theorem pole_twist (h : Interlace P z (roll P z b.column)) :
    Twist P z (pole P z b) := by
  refine coil_twist (fun i y => ?_)
  rw [h.twist, Cx.formula]
  rfl

theorem pole_iso {Ω : Stab.Laser.Scale} {P : Hy ℝ} {z : Hy ℂ} {b : Hy Band}
    (hp : Ev (0 < P)) (h : Twined Ω P z (roll P z b.column)) (k : ℕ) :
    pole P z b ≲g[Ω.poly, Iso k (Icc 0 P)] 1 := by
  refine coil_iso hp (h.interlace.mono (fun h _ => h.support _)) fun i y hy => ?_
  exact ⟨h.interlace.mono (fun h => ((h.cd _).of_le (fin_le_infty k)).contDiffAt),
    (h.jets k _ _ (.of_forall (norm_probe i).le) hy.right).mono Ω.sub_le⟩

/-- In a real channel and in the chamber, multiplication of the twisted
column is exactly the corresponding probe of the twisted pulse. -/
theorem project_pole (i : Bool) (a : ℂ) (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    project (probe i) (a • (pole P z b).uncurry y) =
      roll P z b.column (probe i * a) y := by
  rw [project_smul, pole, uncurry_apply, coil, project_fuse,
    Cx.formula _ (probe i * a)]
  rw [← uncurry_apply (spool _), ← uncurry_apply (spool _), spool_eq _ y hy, spool_eq _ y hy]
  rfl

end

/-! ## Transferring an approximate equation from a chamber -/

section

open SmoothBranching.WJ

theorem project_wave {f : Bool → Wave} (hf : (coil f).Class 2 univ)
    (L : V 4 → LC SymIx ℝ) (i : Bool) (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    project (probe i) ((wcC (curry L) (coil f)).uncurry y) =
      (L y).resid (WJ.j2 (f i) y) := by
  rw [← op_off _ hf, uncurry_apply, ← pairing_project, pairing_op,
    mach_off _ (Class_pairing hf _) (mem_univ _), pairing_coil, curry_apply, tx_sp,
    ← uncurry_apply (Ground.j2 _), uncurry_j2, j2_congr (spool_germ _ _ hy)]

theorem norm_j2 {f : Wave} {y : V 4} (h : ContDiffAt ℝ (2 : ℕ) f y) :
    ‖WJ.j2 f y‖ ≤ jnorm 2 f y := by
  change max (max ‖f y‖ ‖grad f y‖) ‖WJ.hess f y‖ ≤ jnorm 2 f y
  refine max_le (max_le (norm_le_jnorm ..) ?_) ?_
  · exact (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
      fun i => norm_pds_le_jnorm (l := [i]) h (by simp)
  · exact (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
      fun i => (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr
        fun j => norm_pds_le_jnorm (l := [i, j]) h (by simp)

/-- Negligible displacement of coefficients. -/
theorem resid_near {B : Budget} {l l' : Hy (LC SymIx ℝ)}
    {f : Hy Wave} {y : Hy (V 4)}
    (dl : ‖l - l'‖ ≺[B] 1) (hf : JetAt B 2 1 f y) :
    ‖l.resid (WJ.j2 f y) - l'.resid (WJ.j2 f y)‖ ≺[B] 1 := by
  have hj : ‖WJ.j2 f y‖ ≲[B] 1 :=
    .trans (.of_le (.of_forall (norm_nonneg _)) (hf.cd.mono norm_j2)) hf.bound
  have he : Ev (‖l.resid (WJ.j2 f y) - l'.resid (WJ.j2 f y)‖ ≤
      ‖LC.residL SymIx ℝ‖ * ‖l - l'‖ * ‖WJ.j2 f y‖) := by
    apply Ev.of_forall
    intro i
    have h := (LC.residL SymIx ℝ).le_opNorm₂ (l - l') (WJ.j2 f y)
    rw [map_sub] at h
    exact h
  ugrow [hj, dl, he]

theorem per_diff {L : V 4 → LC SymIx ℝ} {f : Bool → Wave} {S col : Ground (Ten ℂ)}
    (hL : (curry L).Per univ) (hS : S.Per univ) (hcol : col.Per univ) (a : ℂ) :
    (wcC (curry L) (coil f) - S - a • col).Per univ := by
  intro t ht x k
  simp only [Pi.sub_apply, Pi.smul_apply, per_wcC hL (coil_per _) _ ht x k,
    hS _ ht x k, hcol _ ht x k]

variable {L L' : V 4 → LC SymIx ℝ}

theorem probe_err {f : Bool → Wave} {P : ℝ} {z a : ℂ} {b : Band}
    {S : Ground (Ten ℂ)}
    (hf : (coil f).Class 2 univ)
    (i : Bool) (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    project (probe i)
      ((wcC (curry L) (coil f) - S - a • pole P z b).uncurry y) =
    ((L y).resid (WJ.j2 (f i) y) - (L' y).resid (WJ.j2 (f i) y)) +
    ((L' y).resid (WJ.j2 (f i) y) -
      (project (probe i) (S.uncurry y) + roll P z b.column (probe i * a) y)) := by
  rw [sub_add_sub_cancel, sub_add_eq_sub_sub]
  change project _ ((wcC _ _).uncurry y - S.uncurry y - a • (pole P z b).uncurry y) = _
  rw [map_sub, map_sub, project_wave hf _ i y hy, project_pole i _ y hy]

/-- Small residual from a small residual in each channel, allowing
negligible change of chamber coefficients. -/
theorem coil_residual {L L' : Hy (V 4 → LC SymIx ℝ)} {B : Budget}
    {f : Hy (Bool → Wave)} {P : Hy ℝ} {z a : Hy ℂ} {b : Hy Band}
    {S : Hy (Ground (Ten ℂ))}
    (hL : Ev ((curry L).Per univ))
    (dL : ∀ y : Hy (V 4), ‖L y - L' y‖ ≺[B] 1)
    (hS : Ev (S.Per univ)) (hS' : Ev (InBall 0.12 S))
    (hb : Ev (Interlace P z (roll P z b.column)))
    (hf : Ev (∀ i, Confined (f i))) (hf' : Ev ((coil f).Class 2 univ))
    (hj : ∀ (i : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 P) →
      JetAt B 2 1 (f i) y)
    (herr : ∀ (i : Bool) (y : Hy (V 4)), Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 P) →
      ‖(L' y).resid (WJ.j2 (f i) y) -
        (project (probe i) (S.uncurry y) + roll P z b.column (probe i * a) y)‖ ≺[B] 1)
    (t : Hy ℝ) (x : Hy (V 3)) (ht : Ev (t ∈ Icc 0 P)) :
    ‖(wcC (curry L) (coil f) - S - a • pole P z b) t x‖ ≺[B] 1 := by
  apply strict_periodic (r := 0.12)
  · filter_upwards [hL, hS] with i hL hS
    exact per_diff hL hS pole_per a
  · filter_upwards [hf, hS', hb] with i hf hS hb
    exact (((coil_out hf).wcC _).sub hS).sub ((pole_out hb).smul _)
  intro v hv
  apply probe_strict
  intro i
  have hy : Ev (rad (sp (tx t v)) ≤ 0.121 ∧ tx t v 0 ∈ Icc 0 P) := by
    filter_upwards [hv, ht] with j hv ht
    rw [sp_tx, tx_zero]
    exact ⟨hv.trans (by norm_num), ht⟩
  apply strict_congr (strict_add (resid_near (dL _) (hj i _ hy)) (herr i _ hy))
  filter_upwards [hy.left, hf'] with j hy hf'
  rw [← probe_err hf' i (tx t v) hy, uncurry_tx]

end

/-! ## Passage for the border -/

section

variable {P : ℝ} {z : ℂ} {b : Band}

theorem pole_blank : pole P z .blank = 0 := by
  simp only [pole, Band.blank, roll_zero]
  exact coil_zero

theorem pole_slab (h : b.Nice P) :
    EqOn (pole P z b) (fun t x i => (spool b.column t x i : ℂ)) (Icc 0 P) := by
  intro t ht
  funext x i
  have ht' : tx t (Cyl.wrap x) 0 ∈ Icc 0 P := by rwa [tx_zero]
  rw [pole, coil, spool, spool, h.column.fund ht', h.column.fund ht']
  simp only [probe, Complex.one_re, Complex.neg_re, Complex.I_re, neg_zero, one_smul, zero_smul]
  rfl

theorem sense_cont (h : b.Nice P) :
    ContinuousOn (curry b.sense).uncurry (cell P) := by
  rw [uncurry_curry]
  exact h.sense.cd.continuous.continuousOn

theorem sense_cell (h : b.Nice P) : Function.support b.sense ⊆ cell P :=
  fun x hx => ⟨Ioo_subset_Icc_self (h.sense.span x hx), Ha.mem_cube.mpr
    (((norm_le_rad _).trans (h.sense.support x hx)).trans (by norm_num))⟩

theorem sense_read {f : Bool → Wave} {k : ℕ} (h : b.Nice P)
    (hf : (coil f).Class k univ) (i : Bool) :
    (probe i * Cold.read P (curry b.sense) (coil f)).re = b.peek (f i) := by
  have hc : Continuous (coil f).uncurry :=
    continuous_iff_continuousAt.mpr fun x => (hf.at (mem_univ _)).continuousAt
  have hc' : Continuous (probe i • coil f).uncurry := hc.const_smul (probe i)
  rw [← Cold.read_smul, Cold.read_re (sense_cont h) hc'.continuousOn]
  let u := pairing (coil f) (probe i)
  change Cold.readL P _ u = _
  have hi : Integrable (fun x => b.sense x ⬝ᵥ u.uncurry x) :=
    h.integrable fun x _ => ((Class_pairing hf _).at (mem_univ _)).continuousAt
  calc
    _ = b.peek u.uncurry := by
      rw [b.peek_eq hi, Cold.readL, uncurry_curry]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      change b.sense x ⬝ᵥ _ = 0
      have hz : b.sense x = 0 := by_contra fun hn => hx (sense_cell h hn)
      rw [hz, zero_dotProduct]
    _ = b.peek (f i) := by
      refine b.peek_congr fun x hx => ?_
      rw [show u = _ from pairing_coil f i]
      exact spool_eq _ x ((h.sense.support x hx).trans (by norm_num))

end

theorem read_strict {b : Hy Band} {P : Hy ℝ} {f : Hy (Bool → Wave)}
    {σ : Hy ℂ} {B : Budget} {k : ℕ}
    (h : Ev (b.Nice P)) (hf : Ev ((coil f).Class k univ))
    (hp : ∀ i : Bool, b.peek (f i) - (probe i * σ).re ≺[B] 1) :
    ‖Cold.read P (curry b.sense) (coil f) - σ‖ ≺[B] 1 := by
  refine probe_strict_scalar fun i => ?_
  have he : Ev ((probe i * (Cold.read P (curry b.sense) (coil f) - σ)).re =
      b.peek (f i) - (probe i * σ).re) := by
    filter_upwards [h, hf] with j h hf
    rw [mul_sub, Complex.sub_re, sense_read h hf]
  ugrow [hp i, he]

open House Control Control.Bank SmoothBranching.Cyl

section

open _root_.Matrix

theorem jets_mulVec {B : Budget} {M : Hy (V 4 → Mat 10 10)} {v : Hy Fabric} {y : Hy (V 4)}
    (hm : AllJetAt B 1 M y) (hv : AllJetAt B 1 v y) :
    AllJetAt B 1 (fun z => M z *ᵥ v z) y := by
  simpa only [mulVecB_apply, one_mul] using hm.bilinear mulVecB hv

/-- Remove a conversion matrix from a small residual. -/
theorem unmix {B : Budget} {M : Hy (Mat 10 10)} {x y : Hy (Ten ℝ)}
    (hm : Ev (M.det ≠ 0)) (hi : ‖M⁻¹‖ ≲[B] 1)
    (h : ‖M *ᵥ x - M *ᵥ y‖ ≺[B] 1) : ‖x - y‖ ≺[B] 1 := by
  have he : Ev (‖x - y‖ ≤ ‖mulVecB (m := SymIx) (n := SymIx)‖ *
      ‖M⁻¹‖ * ‖M *ᵥ x - M *ᵥ y‖) := by
    filter_upwards [hm] with i hm
    have le := mulVecB.le_opNorm₂ M⁻¹ (M *ᵥ (x - y))
    rwa [mulVecB_apply, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm),
      one_mulVec, mulVec_sub] at le
  ugrow [h, hi, he]

end

/-! ## Asking a question -/

section

/-- A slow acceleration force on a chamber becomes the datum for
a question to geometric optics. The local-to-global conversion is
that of the raw station: the matrix changes normalized wave coordinates
and accommodates the change of time-covector normalization (on the collar). -/
def requisition (m : Mint) (b : Bool) (S : Ground (Ten ℂ)) (i : Bool) : Fabric :=
  (zone b 0.139).indicator fun x =>
    let y := getAt b x
    m.via b y *ᵥ project (probe i) (S.uncurry y)

theorem requisition_put (m : Mint) (b : Bool) (S : Ground (Ten ℂ)) (i : Bool)
    (y : V 4) (hy : rad (sp y) ≤ 0.139) :
    requisition m b S i (putAt b y) = m.via b y *ᵥ project (probe i) (S.uncurry y) := by
  simp only [requisition, indicator_of_mem (putAt_mem_zone.mpr hy), getAt_putAt]

theorem requisition_germ (m : Mint) (b : Bool) (S : Ground (Ten ℂ)) (i : Bool)
    (y : V 4) (hy : rad (sp y) < 0.139) :
    (requisition m b S i ∘ putAt b) =ᶠ[𝓝 y]
      fun x => m.via b x *ᵥ project (probe i) (S.uncurry x) := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds hy)]
    with x hx
  exact requisition_put m b S i x hx.le

theorem requisition_zero (m : Mint) (b : Bool) : requisition m b 0 = 0 := by
  funext i x
  simp [requisition, uncurry_apply]

theorem requisition_support (m : Mint) (b : Bool) {r : ℝ} {S : Ground (Ten ℂ)}
    (hs : InBall r S) (i : Bool) :
    Function.support (requisition m b S i) ⊆ zone b r := by
  intro x hx
  by_cases h : x ∈ zone b 0.139
  · obtain ⟨y, hy, rfl⟩ := h
    change rad (sp y) ≤ 0.139 at hy
    refine putAt_mem_zone.mpr (le_of_not_gt fun he => hx ?_)
    have : sp y ∈ Ha.outer r := by
      have hc := Ha.mem_cube.mpr ((norm_le_rad (sp y)).trans (hy.trans (by norm_num)))
      rwa [Ha.mem_outer, Ha.torRad_eq hc]
    rw [requisition_put _ _ _ _ _ hy, uncurry_apply, hs _ _ this,
      map_zero, Matrix.mulVec_zero]
  · exact (hx (indicator_of_notMem h _)).elim

theorem project_twist {P : ℝ} {z : ℂ} {S : Ground (Ten ℂ)}
    (h : Twist P z S) (a : ℂ) (y : V 4) :
    project a (S.uncurry (y + tx P 0)) =
      (a * z).re • project (probe false) (S.uncurry y) -
      (a * z).im • project (probe true) (S.uncurry y) := by
  rw [← project_fuse, probe, probe, fuse_project, ← project_smul, uncurry_apply,
    Pi.add_apply, tx_zero, h, sp_add, sp_tx, add_zero]
  rfl

theorem requisition_twist {m : Mint} {b : Bool} {p : ℤ} {z : ℂ} {S : Ground (Ten ℂ)}
    (hm : ∀ y : V 4, rad (sp y) ≤ 0.139 →
      m.via b (y + tx (shift p) 0) = m.via b y)
    (hs : Twist (shift p) z S) (x : V 4) (i : Bool) :
    requisition m b S i (dy p x) =
      (probe i * z).re • requisition m b S false x -
      (probe i * z).im • requisition m b S true x := by
  by_cases h : x ∈ zone b 0.139
  · obtain ⟨y, hy, rfl⟩ := h
    change rad (sp y) ≤ 0.139 at hy
    have hy' : rad (sp (y + tx (shift p) 0)) ≤ 0.139 := by rwa [sp_add, sp_tx, add_zero]
    rw [← putAt_dy, requisition_put _ _ _ _ _ hy', requisition_put _ _ _ _ _ hy,
      requisition_put _ _ _ _ _ hy, hm y hy, project_twist hs, Matrix.mulVec_sub,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  · have h' : dy p x ∉ zone b 0.139 := mt dy_mem_zone.mp h
    simp only [requisition, indicator_of_notMem h, indicator_of_notMem h', smul_zero,
      sub_zero]

theorem requisition_cd {m : Mint} {b : Bool} {S : Ground (Ten ℂ)}
    (hs : ContDiff ℝ ∞ S.uncurry) (i : Bool) (y : V 4) (hy : rad (sp y) ≤ 0.138)
    (hm : ContDiffAt ℝ ∞ (m.via b) y) :
    ContDiffAt ℝ ∞ (requisition m b S i ∘ putAt b) y :=
  let hs' := (project (I := SymIx) (probe i)).contDiff.comp hs
  (hm.matrix_mulVec hs'.contDiffAt).congr_of_eventuallyEq
    (requisition_germ m b S i y (hy.trans_lt (by norm_num)))

theorem requisition_jets {m : Hy Mint} {b : Bool} {S : Hy (Ground (Ten ℂ))}
    {P : Hy ℝ} {B : Budget} (hp : Ev (0 < P))
    (hs : Ev (ContDiff ℝ ∞ S.uncurry))
    (hs' : ∀ k : ℕ, S ≲g[B, Iso k (Icc 0 P)] 1)
    (i : Bool) (y : Hy (V 4)) (hy : Ev (rad (sp y) ≤ 0.138 ∧ y 0 ∈ Icc 0 P))
    (hm : AllJetAt B 1 (m.via b) y) :
    AllJetAt B 1 (requisition m b S i ∘ putAt b) y := by
  have hj : AllJetAt B 1 S.uncurry y := fun k => (hs' k).iso_jet_class (hp.mono Span.Icc)
    (hs.mono (fun h _ _ _ => (h.of_le (fin_le_infty k)).contDiffAt)) hy.right
  have hproj : AllJetAt B 1 (fun z => project (probe i) (S.uncurry z)) y :=
    hj.map (project (I := SymIx) (probe i))
  exact (jets_mulVec hm hproj).congr
    (hy.left.mono (fun h => requisition_germ m b S i y (h.trans_lt (by norm_num))))

end

/-! ## Receiving an answer -/

section

/-- The metric variation in camera wave variables. -/
def exhibit (b : Bool) (G : Fabric) (h : Bool → Fabric) (i : Bool) : Wave :=
  fun y => outL b G y *ᵥ h i (putAt b y)

theorem exhibit_support {b : Bool} (G : Fabric) {h : Bool → Fabric} {i : Bool}
    (hs : Function.support (h i) ⊆ zone b 0.12) : Confined (exhibit b G h i) := by
  intro y hy
  apply putAt_mem_zone.mp (hs ?_)
  intro he
  exact hy (by rw [exhibit, he, Matrix.mulVec_zero])

theorem exhibit_twist {p : ℕ} {G : Fabric} {h : Bool → Fabric} {z : ℂ}
    (b : Bool) (hg : Echo p G)
    (ht : ∀ x ∈ X, ∀ i, h i (dy p x) =
      (probe i * z).re • h false x - (probe i * z).im • h true x) :
    Twist (shift p) z (coil (exhibit b G h)) := by
  apply coil_twist
  intro i y
  have he : outL b G (y + tx (shift p) 0) = outL b G y := by
    rw [outL, putJac_shift, putAt_dy, hg, outL]
  rw [exhibit, he, putAt_dy, ht _ (putAt_ne _ _), Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  rfl

theorem cast_cd {k : ℕ} {h : Fabric}
    (hh : ∀ x ∈ X, ContDiffAt ℝ k h x) (b : Bool) (y : V 4) :
    ContDiffAt ℝ k (h ∘ putAt b) y :=
  (hh _ (putAt_ne _ _)).comp _
    ((contDiff_putAt b).of_le (fin_le_infty _)).contDiffAt

variable {b : Bool} {G : Hy Fabric} {h : Hy (Bool → Fabric)}

theorem exhibit_cd {k : ℕ}
    (hs : Ev (∀ i, Confined (exhibit b G h i)))
    (hc : Ev (∀ i, ∀ x ∈ X, ContDiffAt ℝ k (h i) x))
    (hl : ∀ y : Hy (V 4), Ev (rad (sp y) ≤ 0.121) →
      Ev (ContDiffAt ℝ k (outL b G) y)) :
    Ev ((coil (exhibit b G h)).Class k univ) := by
  have hl' : Ev (∀ y, rad (sp y) ≤ 0.121 → ContDiffAt ℝ k (outL b G) y) :=
    ev_forall.mpr fun y => ev_imp.mpr (hl y)
  filter_upwards [hs, hc, hl'] with j hs hc hl
  exact coil_cd hs fun i y hy => (hl y hy).matrix_mulVec (cast_cd (hc i) b y)

theorem exhibit_jets {y : Hy (V 4)} {B : Budget} {i : Bool}
    (hc : ∀ k : ℕ, Ev (∀ x ∈ X, ContDiffAt ℝ k (h i) x))
    (hh : ∀ k : ℕ, jnorm k (h i ∘ putAt b) y ≲[B] 1)
    (hl : AllJetAt B 1 (outL b G) y) :
    AllJetAt B 1 (exhibit b G h i) y :=
  jets_mulVec hl fun k => ⟨(hc k).mono (fun hc => cast_cd hc b y), hh k⟩

end

/-! ## Transfer a winner (pinned job) -/

open Boiler

/-- Exact conversion in the core, including the border column.
In this core, via is exactly inverse to mint.T. -/
theorem ch_request [Bank.API] (s : Site) (hm : s.mint.Domain) (b i : Bool)
    (S : Ground (Ten ℂ)) (z : ℂ) (c : Band) (a : ℂ)
    (y : V 4) (hy : rad (sp y) ≤ 0.121) :
    s.ch b (requisition s.mint b S i + s.post b z c a i) y =
      project (probe i) (S.uncurry y) + roll s.period z c.column (probe i * a) y := by
  have hh : s.mint.Here b y := ⟨hm, hy.trans (by norm_num)⟩
  have h := hh.laws
  have hd : s.mint.D b y = 1 := h.ratio_core hy h.sound
  have hx : putAt b y ∈ zone b 0.121 := putAt_mem_zone.mpr hy
  rw [Site.ch_apply, ite_eq_left hy, Pi.add_apply, requisition_put _ _ _ _ _ hh.radius,
    Site.post_apply, Site.back_apply, ite_eq_left hx, getAt_putAt, h.via_eq, hd, one_smul,
    ← Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.T_det), Matrix.one_mulVec]

theorem all_fin {ι : Type*} [Finite ι] {P : Hy (ι → Prop)}
    (h : ∀ i : ι, Ev (P i)) : Ev (∀ i, P i) :=
  eventually_all.mpr h

theorem all_isCd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Budget} {f : Hy (V 4 → E)} (h : CdAll B f) (k : ℕ) :
    Ev (IsCd k f) :=
  (h k).mem.mono fun hx => hx.choose_spec.isCd

theorem near_pde {B : Budget} {g g' : Hy Fabric} {d : Hy Render.VField}
    (h : Fit B g' d g d) (b : Bool) (y : Hy (V 4)) :
    ‖Pof b g d y - Pof b g' d y‖ ≺[B] 1 := by
  have he : Ev (‖Pof b g d y - Pof b g' d y‖ ≤ jnorm 0 (Pof b g' d - Pof b g d) y) :=
    .of_forall (by
      intro i
      rw [norm_sub_rev, ← Pi.sub_apply]
      exact norm_le_jnorm ..)
  ugrow [(h.pde b).jets 0 y, he]

theorem in_view {y : Hy (V 4)} (hy : Ev (rad (sp y) ≤ 0.121)) :
    Desk.fieldOfView y :=
  hy.mono fun h => h.trans (by norm_num)

namespace Winner

variable {w : Theater} {j : Job} {H : Hy Fabric}
variable {h : Hy (Bool → Fabric)} {a : Hy ℂ}
variable (win : j.Won w H h a) (film : w.desk.Film w.scale.poly H)

include win

theorem confined : Ev (∀ i, Confined (exhibit j.side H h i)) := by
  refine all_fin fun i => ?_
  exact (win.supp i).mono fun hs => exhibit_support H hs

include film

theorem cd (k : ℕ) : Ev ((coil (exhibit j.side H h)).Class k univ) :=
  exhibit_cd (confined win) (all_fin fun i => win.cd i k)
    fun _ hy => (film.L _ (in_view hy) k).cd

theorem jets (k : ℕ) (i : Bool) (y : Hy (V 4))
    (hy : Ev (rad (sp y) ≤ 0.121 ∧ y 0 ∈ Icc 0 w.site.period)) :
    JetAt w.scale.poly k 1 (exhibit j.side H h i) y :=
  exhibit_jets (win.cd i) (fun s => win.poly i s y hy) (film.L _ (in_view hy.left)) k

/-- The torus residual of a pinned winner, back at the
common candidate G (the job used H). -/
theorem err [CovAPI] [Bank.API] {G : Hy Fabric} {S : Hy (Ground (Ten ℂ))}
    (hm : Ev w.site.mint.Domain)
    (hG : Plate w.scale.poly w.site.ticks G w.site.T)
    (fit : Fit w.scale.poly H w.site.T G w.site.T)
    (hb : Ev (Interlace w.site.period j.z (roll w.site.period j.z j.band.column)))
    (hS : Ev (S.Per univ)) (hS' : Ev (InBall 0.12 S))
    (hf : Ev (j.f = requisition w.site.mint j.side S))
    (t : Hy ℝ) (x : Hy (V 3)) (ht : Ev (t ∈ Icc 0 w.site.period)) :
    ‖(wcC (curry (Pof j.side G w.site.T)) (coil (exhibit j.side H h)) -
      S - a • pole w.site.period j.z j.band) t x‖ ≺[w.scale.poly] 1 := by
  have hp := ((hG.pde j.side).clear 0).mono fun h => h.per
  refine coil_residual hp (near_pde fit j.side) hS hS' hb
    (confined win) (cd win film 2) (jets win film 2) ?_ t x ht
  intro i y hy
  apply strict_congr (win.err i y hy)
  have hd : Ev (IsCd 1 w.site.T) := all_isCd film.d 1
  filter_upwards [hy.left, hm, hf, film.slice, all_isCd film.cost 2, hd, win.cd i 2] with
    k hy hm hf hs hg hd hh
  rw [Pof_apply _ _ _ (hy.trans (by norm_num)), hf, ch_request _ hm _ _ _ _ _ _ _ hy]
  have hx := putAt_ne j.side y
  exact congrArg (· - _) (out_band (hs _ _ (hy.trans (by norm_num)))
    (hg.contDiffAt hx) (hd.contDiffAt hx) (hh _ hx))

end Winner

/-! ## Soft tests -/

open Outward.Exact

/-- Hypotheses specific to the soft tests. The last three cost fields are
a convenience (the caller already gets them for the raw setting). -/
structure Broker (w : Theater) (d : Hy (Bool → ℝ)) (G : Hy Fabric) : Prop where
  online : w.Online
  gust : ∃ R : Bool → Hy (V 4 → ℝ), w.desk.WeightOK R ∧ w.desk.Gust G R
  deal (j : Job) : j.Valid w d → j.Dealt w G
  domain : Ev w.site.mint.Domain
  via (b : Bool) (y : Hy (V 4)) :
    Desk.fieldOfView y → SmoothJetAt w.scale.sub 1 (w.site.mint.via b) y
  inverse (b : Bool) (y : Hy (V 4)) :
    Desk.fieldOfView y → ‖(w.site.mint.via b y)⁻¹‖ ≲[w.scale.sub] 1

namespace Broker

variable {w : Theater} {d : Hy (Bool → ℝ)} {G : Hy Fabric}

theorem period_pos (h : w.Online) : Ev (0 < w.site.period) :=
  h.cert.two_le_p.mono fun hp => shift_pos (Int.natCast_pos.mpr ((by decide : 0 < 2).trans_le hp))

theorem lower (h : w.Online)
    {b : Bool} {z : Hy ℂ} {band : Hy Band} {defect : Hy ℂ}
    (hc : w.Challenge w.anchor.toll d b z band defect) : Ev (1 ≤ ‖z‖) := by
  filter_upwards [period_pos h, h.cert.one_le_toll, hc.lower] with _ hp ht h
  exact (Real.one_le_exp (mul_nonneg (zero_le_one.trans ht) hp.le)).trans h

/-- Request shape. The spatial cut on the slow torus force also
cuts the slow geometric optics force, without an extra taper. -/
theorem wide [Bank.API] [Optic.FieldAPI] (h : Broker w d G)
    (j : Job) (wind : Optic.Wind w (.reply j)) {S : Hy (Ground (Ten ℂ))}
    (hs : Ticket w.site.K w.site.period j.z (if j.pin then 0.12 else 0.13) S) :
    Optic.Wide w (.reply j) (requisition w.site.mint j.side S) := by
  let r : ℝ := if j.pin then 0.12 else 0.13
  have hr : r ≤ 0.138 := by unfold r; split <;> norm_num
  have em : Ev (w.site.mint.Echo w.site.ticks) :=
    (h.online.cert.echo_base.and h.online.cert.echo_d).mono fun h => ⟨h.1, h.2⟩
  have tw : Ev (Optic.Twist w.site j.z X (requisition w.site.mint j.side S)) := by
    filter_upwards [em, hs.twist] with _ em ht
    exact fun x _ => requisition_twist (fun y _ => em.echoes.via _ y) ht x
  have supp : Ev (∀ x, x ∉ zone j.side r → ∀ i, requisition w.site.mint j.side S i x = 0) := by
    filter_upwards [hs.ball] with _ h
    exact fun x hx i => by_contra fun hn => hx (requisition_support _ _ h i hn)
  have price : Optic.Price w (.reply j) X 1 (requisition w.site.mint j.side S) := by
    refine (wind.price_zone j.side (hr.trans (by norm_num))
      (supp.mono fun h x _ => h x) tw).mpr ?_
    intro i y hy ht
    have hy' : Ev (rad (sp y) ≤ 0.138) := hy.mono (·.trans hr)
    have hv := h.via j.side y (hy'.mono fun h => h.trans (by norm_num))
    refine ⟨requisition_jets (period_pos h.online) hs.smooth hs.slow i y (hy'.and ht) hv.jet,
      fun _ => ?_⟩
    filter_upwards [hy', hv.sm, hs.smooth] with _ hy hv hc
    exact requisition_cd hc i y hy hv
  refine ⟨⟨tw, ?_, ?_⟩, supp.mono fun h => h 0 (fun hz => zone_subset hz rfl)⟩
  · have hr' : zone j.side r ⊆ (Optic.Ask.reply j).cue.shape := by
      change zone _ r ⊆ if j.pin then zone j.side 0.12 else univ
      unfold r
      split
      · exact Subset.rfl
      · exact subset_univ _
    exact supp.mono fun h x _ hx => h x (fun hz => hx (hr' hz))
  · intro i x hx
    simpa only [one_mul] using price i x hx

/-! ### To the auxiliary control solver -/

theorem ctrl_twists {z : Hy Circle} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (Bool → V 4 → E)}
    (hf : Ev (Optic.Twist w.site z X f))
    (hp : ∀ i : Bool, CdPoly w.site.K (f i)) :
    Ev (Twists w.site.ticks z (fun i => f (finTwoEquiv i))) := by
  have h : Ev (∀ i, f i 0 = 0) :=
    all_fin fun i => (all_isCd (hp i) 0).mono fun h => h.at_zero
  exact (hf.and h).mono fun h => twists_of h.1 h.2

theorem feed_probe (b : Bool) (g : Fabric) (p : Bool → Fabric)
    (i : Bool) (y : V 4) (hy : rad (sp y) ≤ 0.13) :
    project (probe i) ((feed b g (fun j => p (finTwoEquiv j))).uncurry y) =
      outM b g y *ᵥ p i (putAt b y) := by
  rw [feed_apply _ _ _ (hy.trans (by norm_num))]
  exact probe_fuse (fun j => outM b g y *ᵥ p j (putAt b y)) i

section

open SmoothBranching.Render (VField)

variable {S : Hy (Ground (Ten ℂ))} {j : Job}
variable {H : Hy Fabric} {k : Hy (Bool → Fabric)} {c : Hy (Bool → VField)}
variable {p : Hy (Bool → Fabric)}

/-- The slow force was returned with power-saving accuracy. -/
theorem close [Bank.API] (h : Broker w d G) (r : j.Turn w H k c p)
    (hf : Ev (j.f = requisition w.site.mint j.side S)) (hs : Ev (InBall 0.13 S))
    (y : Hy (V 4)) (hy : Ev (y ∈ cell w.site.period)) :
    ‖(feed j.side H (fun i => p (finTwoEquiv i))).uncurry y - S.uncurry y‖ ≺[w.scale.sub] 1 := by
  rcases ev_or.mp (.of_forall (le_or_gt (rad (sp y)) 0.13)) with hi | ho
  · have hv : Desk.fieldOfView y := hi.mono fun hy => hy.trans (by norm_num)
    have hr : Ev (w.site.mint.Here j.side y) :=
      (h.domain.and hv).mono fun h => ⟨h.1, h.2⟩
    apply probe_strict
    intro i
    simp only [map_sub]
    apply unmix (hr.mono fun h => h.laws.via_det) (h.inverse _ _ hv)
    apply strict_congr (r.feed i y hi)
    filter_upwards [hi, hf] with _ hi hf
    rw [feed_probe _ _ _ i y hi, hf, requisition_put _ _ _ _ _ (hi.trans (by norm_num))]
  · apply strict_zero
    have hp : Ev (∀ i, Function.support (p i) ⊆ zone j.side 0.13) := all_fin r.supp
    filter_upwards [ho, hy, hs, hp] with _ ho hy hs hp
    have he : sp y ∈ Ha.outer 0.13 := by rwa [Ha.mem_outer, Ha.torRad_eq hy.2]
    rw [uncurry_apply, feed_inBall H (fun i => hp (finTwoEquiv i)) _ _ he,
      uncurry_apply, hs _ _ he, sub_zero]

end

/-- Auxiliary soft tests. Unit twist. -/
theorem ctrl [Bank.API] [Optic.FieldAPI] (h : Broker w d G) :
    SoftCtrl w.desk w.box G := by
  intro b z S hs
  let j : Job := ⟨b, false, z, requisition w.site.mint b S, .blank, 0, 0⟩
  have wind : Optic.Wind w (.reply j) := by
    have hz : Ev (‖(Optic.Ask.reply j).z‖ = 1) := .of_forall (Circle.norm_coe z)
    exact ⟨h.online.climate.toFair, hz.mono Eq.ge, by ugrow [hz]⟩
  have hv : j.Valid w d := by
    refine ⟨h.wide j wind hs, ?_, ?_, ?_, ?_⟩
    · change Ev (∀ i x, requisition w.site.mint b S i x ≠ 0 → x ∈ zone b 0.130)
      rw [show (0.130 : ℝ) = 0.13 by norm_num]
      filter_upwards [hs.ball] with _ hs
      exact fun i _ hn => requisition_support _ _ hs i hn
    · exact fun _ => .of_forall ⟨Circle.norm_coe z, rfl, rfl, rfl⟩
    · simp [j]
    · exact .of_forall ⟨show ‖(0 : ℂ)‖ ≤ 1 by simp, fun _ => rfl⟩
  obtain ⟨H, eH, dH, ht⟩ := h.deal j hv
  rw [ite_eq_right (by simp [j])] at ht
  obtain ⟨k, c, p, r⟩ := ht
  exact ⟨H, (fun i => k (finTwoEquiv i)), (fun i => c (finTwoEquiv i)),
    (fun i => p (finTwoEquiv i)), eH, dH, {
      h_twists := ctrl_twists (w := w) r.winds_h r.poly_h
      c_twists := ctrl_twists (w := w) r.winds_c r.poly_c
      p_twists := ctrl_twists (w := w) r.winds_p r.poly_p
      h_poly i := r.poly_h (finTwoEquiv i)
      c_poly i := r.poly_c (finTwoEquiv i)
      p_poly i := r.poly_p (finTwoEquiv i)
      p_support := all_fin fun i => r.supp (finTwoEquiv i)
      rim i := r.rim (finTwoEquiv i)
      stress i := r.err (finTwoEquiv i)
      close := by
        -- Avoid definitional comparison below the feed application
        rw [← show j.side = b from rfl]
        exact h.close (S := S) r (.of_forall rfl) hs.ball
    }⟩

/-! ### To the spectral solver -/

theorem nice {b : Bool} {z : Hy ℂ} {band : Hy Band} {defect : Hy ℂ}
    (hc : w.Challenge w.anchor.toll d b z band defect) :
    Ev (band.Nice w.site.period) :=
  hc.replay.guardBand.mono fun h => h.toNice

section

variable [Bank.API] [CovAPI] [WeatherAPI] [PlateAPI]
variable (h : Broker w d G)

include h

theorem award {S : Hy (Ground (Ten ℂ))} {σ : Hy ℂ} {active : Bool}
    {j : Job} (pin : j.pin) (hv : j.Valid w d)
    (hs : Ticket w.site.K w.site.period j.z 0.12 S)
    (hf : Ev (j.f = requisition w.site.mint j.side S))
    (hg : active → Ev (j.goal = σ)) :
    ∃ (a : Hy ℂ) (u : Hy (Ground (Ten ℂ))),
      ReplyPin w.site.K w.site.period j.z 0.12
        (curry (Pof j.side G w.site.T)) active
        (pole w.site.period j.z j.band) (curry j.band.sense) S σ a u ∧
      (active → Ev (S = 0 ∧ σ = 1) → ‖a - j.defect‖ ≺[w.scale.sub] 1) := by
  have hc := hv.challenge pin
  obtain ⟨H, eH, dH, r⟩ := h.deal j hv
  rw [ite_eq_left pin] at r
  obtain ⟨k, a, win⟩ := r
  obtain ⟨_, hr, hG⟩ := h.gust
  have rep := h.online.cert.toRawOK.report
  have hH := rep.gust_transfer hr.cover hG eH dH
  have film := rep.gust hH
  refine ⟨a, coil (exhibit j.side H k), ?_, ?_⟩
  · have cf := Winner.confined win
    have cd := Winner.cd win film
    refine {
      cd := cd
      per := .of_forall (coil_per _)
      ball := cf.mono coil_out
      twist := ?_
      bound n := coil_iso (period_pos h.online) cf (Winner.jets win film n)
      cheap := win.size
      read := ?_
      residual := ?_
    }
    · have ht : Ev (Optic.Twist w.site j.z X k) := win.winds
      filter_upwards [eH, ht] with _ eH ht
      exact exhibit_twist j.side eH ht
    · intro he
      apply Budget.StrictBound.little
      have hread := read_strict (nice hc) (cd 0) win.peek
      exact strict_congr hread ((hg he).mono fun he => by rw [he])
    · intro t x ht
      have p := PlateAPI.pantry h.online.cert.toRawOK
      exact (Winner.err win film h.domain (p.gust hr hG) (p.fit hr hH hG dH)
        hc.replay.rolled.interlace hs.per hs.ball hf t x ht).little
  · intro he hz
    apply win.special
    refine ⟨pin, ?_⟩
    filter_upwards [hf, hg he, hz] with _ hf hg hz
    exact ⟨by rw [hf, hz.1, requisition_zero], hg.trans hz.2⟩

variable [Optic.FieldAPI]
variable {b : Bool} {z : Hy ℂ} {band : Hy Band} {defect : Hy ℂ} {active : Bool}
variable (hc : w.Challenge w.anchor.toll d b z band defect) (ha : Ev (band.active = active))
include hc ha

/-- Pinned soft reply. In particular the one detecting a spectral
jump remembers the special border readback to power-saving accuracy. -/
theorem pin_reply {S : Hy (Ground (Ten ℂ))} {σ : Hy ℂ}
    (hs : Ticket w.site.K w.site.period z 0.12 S) (hg : Ev (‖σ‖ ≤ 1)) :
    ∃ (a : Hy ℂ) (u : Hy (Ground (Ten ℂ))),
      ReplyPin w.site.K w.site.period z 0.12 (curry (Pof b G w.site.T)) active
        (pole w.site.period z band) (curry band.sense) S σ a u ∧
      (active → Ev (S = 0 ∧ σ = 1) → ‖a - defect‖ ≺[w.scale.sub] 1) := by
  let j : Job := ⟨b, true, z, requisition w.site.mint b S, band, if active then σ else 0, defect⟩
  have wind : Optic.Wind w (.reply j) :=
    ⟨h.online.climate.toFair, lower h.online hc, hc.upper⟩
  have hv : j.Valid w d := by
    refine ⟨h.wide j wind hs, ?_, ?_, fun _ => hc, ?_⟩
    · change Ev (∀ i x, requisition w.site.mint b S i x ≠ 0 → x ∈ zone b 0.120)
      rw [show (0.120 : ℝ) = 0.12 by norm_num]
      filter_upwards [hs.ball] with _ hs
      exact fun i _ hn => requisition_support _ _ hs i hn
    · simp [j]
    · filter_upwards [hg, ha] with _ hg ha
      cases active <;> simp [j, ha, hg]
  exact h.award (j := j) (σ := σ) (active := active) rfl hv hs (.of_forall rfl)
    (fun e => .of_forall (by simp [j, e]))

/-- Pinned soft tests. -/
theorem pin : SoftPin w.site.K w.site.period z 0.12 (curry (Pof b G w.site.T)) active
    (pole w.site.period z band) (curry band.sense) := by
  have hc' : Twined w.scale w.site.period z (roll w.site.period z band.column) :=
    hc.replay.rolled
  have bill := pole_iso (period_pos h.online) hc'
  refine {
    player := {
      cd := fun k => hc'.interlace.mono fun h => pole_class h k
      per := .of_forall pole_per
      twist := hc'.interlace.mono pole_twist
      ball := hc'.interlace.mono pole_out
    }
    bound := bill
    cont := (nice hc).mono sense_cont
    blank := ?_
    cost := ?_
    reply := ?_
  }
  · intro e
    filter_upwards [ha, nice hc] with _ ha hn
    rw [hn.blank (ha.trans e), pole_blank]
  · intro x _
    simp only [uncurry_curry]
    exact (hc.replay.sense.jets x).val.mono w.scale.sub_le
  · intro S σ hs hg
    obtain ⟨a, u, r, _⟩ := h.pin_reply hc ha hs hg
    exact ⟨a, u, r⟩

end

end Broker

end

section

open Set Filter Topology
open Ha Ultra Cyl EAlg WJ Storm House Boiler
open Render (grav VField)
open Rect (lensSpeaker)
open Ground (curry)
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise ContDiff

sb_fix_matrix

/-! ## Machines for the spectral test

The same local equation can be put on the spatial torus with different
extensions. On a vacuum station the solver wave operator and the one for
emission agree in the chamber, so we can do the spectral test with either.
-/

section

variable (b : Bool) {g : Fabric} (d : VField)
variable (vac : grav g = 0)
include vac

theorem env_eq {y : V 4} (hy : rad (sp y) ≤ 0.121) :
    (lensSpeaker b g d).env y = calParam b g d y := by
  rw [Speaker.env, calParam, House.outParam, Reduced.params, Reduced.params, vac,
    lensStress, Pi.zero_apply, Pi.zero_apply, Matrix.mulVec_zero,
    j1_congr (Rect.lensSpeaker_p_eq b g d hy)]
  rfl

theorem state_eq {y : V 4} (hy : rad (sp y) ≤ 0.121) :
    (lensSpeaker b g d).state y = (calParam b g d y, j1 (outU b g) y) := by
  rw [Speaker.state, env_eq _ _ vac hy, j1_congr (Rect.lensSpeaker_u_eq b g d hy)]

theorem band_eq {y : V 4} (hy : rad (sp y) ≤ 0.121) :
    Reduced.form.lin ((lensSpeaker b g d).state2 y) = Pof b g d y := by
  rw [Speaker.state2, env_eq _ _ vac hy, j2_congr (Rect.lensSpeaker_u_eq b g d hy),
    Pof_apply _ _ _ (hy.trans (by norm_num))]
  rfl

end

theorem tuned [Storm.GeometryAPI] {I : Type} [Fintype I]
    {L : Ground (LC I ℝ)} {P : ℝ} (h : Coast false 0.12 P L) :
    Speaker.Tuned P Machine.threshold (Speaker.mkActual L) :=
  ⟨h.post, h.smooth, h.per⟩

theorem local_agree {E : Type*} {f g : V 4 → E}
    (h : ∀ y, rad (sp y) ≤ 0.121 → f y = g y) :
    ∀ t x, rad x < 0.121 → curry f t x = curry g t x :=
  fun t x hx => h (tx t x) (by rw [sp_tx]; exact hx.le)

/-- Solver machine for metric waves, in one chamber. -/
abbrev operator (b : Bool) (g : Fabric) (d : VField) :=
  mach (curry (Pof b g d)) .off

structure Switch (P : ℝ) (b : Bool) (g : Fabric) (d : VField) : Prop where
  eq : Speaker.SameAir P (lensSpeaker b g d).band (operator b g d)
  con : Speaker.SameAir P (lensSpeaker b g d).cb (mach (curry (Cof b g d)) .off)
  vec : Speaker.SameAir P (lensSpeaker b g d).xb (mach (curry (Xof b g d)) .off)

theorem switch [Speaker.Panel] [Rect.TransmissionAPI] [Storm.GeometryAPI]
    {p : ℕ} {b : Bool} {g : Fabric} {d : VField}
    (hg : Rect.Sound (500001 : ℕ) g X) (vac : grav g = 0)
    (hd : IsCd ∞ d) (eg : Echo p g) (ed : Echo p d)
    (h : Coast false 0.12 (shift p) (curry (Pof b g d)))
    (hc : Coast false 0.12 (shift p) (curry (Cof b g d)))
    (hx : Coast false 0.12 (shift p) (curry (Xof b g d))) :
    Switch (shift p) b g d := by
  obtain ⟨periodic, valid, -⟩ := Rect.TransmissionAPI.station (k := 500000) b (by decide) hg
    (fun _ hy => (hd.contDiffAt hy).of_le (WithTop.coe_le_coe.mpr le_top)) eg ed
  obtain ⟨hp, hq, hr⟩ := Speaker.Panel.panel valid periodic le_rfl h.period le_rfl
    (by norm_num [Machine.threshold])
  constructor
  · unfold Speaker.band at hp
    exact Speaker.Panel.congr hp (tuned h) (local_agree fun _ => band_eq b d vac)
  · unfold Speaker.cb at hq
    refine Speaker.Panel.congr hq (tuned hc) (local_agree fun y hy => ?_)
    rw [Function.comp_apply, state_eq _ _ vac hy, Cof_apply _ _ _ (hy.trans (by norm_num))]
  · unfold Speaker.xb at hr
    refine Speaker.Panel.congr hr (tuned hx) (local_agree fun y hy => ?_)
    rw [Function.comp_apply, state_eq _ _ vac hy, Xof_apply _ _ _ (hy.trans (by norm_num))]

theorem Switch.rank_eq {P : ℝ} {b : Bool} {g : Fabric} {d : VField}
    (s : Switch P b g d) (β : ℝ) :
    (lensSpeaker b g d).rank P β = Cold.rank (operator b g d) (fshop 0.12) P β := by
  rw [Speaker.rank, s.eq.fast]
  rfl

/-! ## Spectrum from exact tests -/

theorem mem_rim : (0.12 : ℝ) ∈ Icc 0.115 0.13 :=
  ⟨by norm_num, by norm_num⟩

structure SetUp (D : Desk) (g : Hy Fabric) : Prop where
  freeze : Freeze D.P g D.d D.toll
  plate : Plate (Budget.poly 0 D.K) D.p g D.d
  same (b : Bool) : Ev (Switch D.P b g D.d)

theorem setUp [Speaker.Panel] [Rect.TransmissionAPI] [Storm.GeometryAPI]
    {D : Desk} {g : Hy Fabric} (hr : D.RawOK)
    (hf : Freeze D.P g D.d D.toll)
    (hp : Plate (Budget.poly 0 D.K) D.p g D.d)
    (hs : Ev (Rect.Sound (500001 : ℕ) g X))
    (hv : Ev (grav g = 0)) (he : Ev (Echo D.p g)) : SetUp D g := by
  refine ⟨hf, hp, fun b => ?_⟩
  filter_upwards [hs, hv, hr.cd_d, he, hr.echo_d, (hf.pde b).coast mem_rim,
    (hf.c b).coast mem_rim, (hf.x b).coast mem_rim]
  exact fun _ => switch

namespace SetUp

variable {D : Desk} {g : Hy Fabric} {b : Bool} {β : Hy ℝ}
variable (h : SetUp D g)
include h

open Cold

theorem emit (hβ : Ev (D.toll ≤ β))
    (hg : Ev (Gap (operator b g D.d) (fshop 0.12) D.P β)) (k : ℕ) :
    Ev ((lensSpeaker b g D.d).CanEmit k D.P β) := by
  have hi : Ev (∀ s ∈ Icc 32 k, (operator b g D.d).Cold Speaker.hall D.P s 0) :=
    (eventually_all_finite (finite_Icc 32 k)).mpr fun s _ => (h.freeze.pde b).ice mem_rim s
  filter_upwards [h.same b, hβ, hg, hi, (h.freeze.c b).ice mem_rim 32,
    h.freeze.lowC b, h.freeze.lowX b] with _ hs hβ hg hi hc hl hm
  exact ⟨fun s sl sh => (hs.eq.cold _ _).2 (hi s ⟨sl, sh⟩),
    (hs.eq.gap _).2 hg,
    (hs.con.zero _).2 (hl _ hβ),
    (hs.con.cold _ _).2 hc,
    (hs.vec.zero _).2 (hm _ hβ)⟩

variable [Storm.GeometryAPI] [RelayAPI]

theorem gap [Speaker.Panel]
    {k : ℕ} (hk : 50000 ≤ k) (hβ : Ev (0 < β))
    (ht : ∀ z : Hy ℂ, Ev (‖z‖ = Real.exp (β * D.P)) →
      Ev (CleanForceTest (curry (Pof b g D.d)) 0.12 D.P k z)) :
    Ev (Gap (operator b g D.d) (fshop 0.12) D.P β) := by
  have ht' : Ev (∀ z, ‖z‖ = Real.exp (β * D.P) →
      CleanForceTest (curry (Pof b g D.d)) 0.12 D.P k z) :=
    ev_forall.mpr fun z => ev_imp.mpr (ht z)
  have snow := h.freeze.pde b
  filter_upwards [hβ, ht', snow.coast mem_rim, snow.ice mem_rim 32,
    snow.ice mem_rim (k+100), (h.plate.pde b).class' (k+100+1)]
    with _ hβ ht hc hi hj hl
  have hk' : Machine.threshold ≤ (k:ℝ) + 100 :=
    (show Machine.threshold ≤ (k:ℝ) by unfold Machine.threshold; exact_mod_cast hk).trans
      (le_add_of_nonneg_right (by norm_num))
  exact RelayAPI.gap (hc.post_high hk' (by push_cast; exact le_rfl) hl)
    ⟨_, Speaker.Panel.accepts⟩ hi hj (hl.of_le (Nat.le_succ _))
    ((by decide : 256 ≤ 50000).trans hk) le_rfl hβ ht

theorem rank_lt {γ x y : Hy ℝ}
    (hγ : Ev (0 < γ)) (ho : Ev (γ ≤ β))
    (hg : Ev (Gap (operator b g D.d) (fshop 0.12) D.P β))
    {ψ col : Hy (Ground (Ten ℝ))}
    (hψ : Ev (ContinuousOn ψ.uncurry (cell D.P)))
    (hxy : Ev (x ≤ y))
    (hI : ∀ t : Hy ℝ, Ev (t ∈ Icc x y) →
      Ev (|t| ∈ Icc (Real.exp (γ * D.P)) (Real.exp (β * D.P))))
    (ht : ∀ t : Hy ℝ, Ev (t ∈ Icc x y) →
      Ev (∃ a, Border (curry (Pof b g D.d)) 0.12 D.P ψ col t a))
    {u v : Hy ℂ}
    (hu : Ev (Border (curry (Pof b g D.d)) 0.12 D.P ψ col x u))
    (hv : Ev (Border (curry (Pof b g D.d)) 0.12 D.P ψ col y v))
    (hs : Ev (u.re * v.re < 0)) :
    Ev ((lensSpeaker b g D.d).rank D.P β < (lensSpeaker b g D.d).rank D.P γ) := by
  have snow := h.freeze.pde b
  have hI' : Ev (∀ t ∈ Icc x y,
      |t| ∈ Icc (Real.exp (γ * D.P)) (Real.exp (β * D.P))) :=
    ev_forall.mpr fun t => ev_imp.mpr (hI t)
  have ht' : Ev (∀ t ∈ Icc x y, ∃ a, Border (curry (Pof b g D.d)) 0.12 D.P ψ col t a) :=
    ev_forall.mpr fun t => ev_imp.mpr (ht t)
  filter_upwards [h.same b, snow.coast mem_rim, snow.ice mem_rim 32, hγ, ho, hg, hψ, hxy,
    hI', ht', hu, hv, hs]
    with _ he hc hi hγ ho hg hψ hxy hI ht hu hv hs
  rw [he.rank_eq, he.rank_eq]
  exact RelayAPI.drop hc.post hi hγ ho hg hψ hxy hI ht hu hv hs.le

end SetUp

theorem signs {B : Budget} {z z' : Hy ℂ} (hz : 1 ≲[B] z.re) (h : ‖z' - z‖ ≺[B] 1) :
    Ev ((0 < z.re → 0 < z'.re) ∧ (z.re < 0 → z'.re < 0)) := by
  have he : z'.re - z.re ≺[B] z.re := by
    have hh : Ev (|z'.re - z.re| ≤ ‖z' - z‖) :=
      .of_forall (Complex.abs_re_le_norm (z'-z))
    ugrow [hh, h, hz]
  filter_upwards [he.strict.lt] with i hi
  constructor
  · intro hx
    rw [abs_of_pos hx] at hi
    simpa using (lt_sub_iff_add_lt.mp (abs_lt.mp hi).1)
  · intro hx
    rw [abs_of_neg hx] at hi
    simpa using (sub_lt_iff_lt_add.mp (abs_lt.mp hi).2)

theorem signs_pair {B : Budget} {z z' w w' : Hy ℂ}
    (hz : 1 ≲[B] z.re) (hw : 1 ≲[B] w.re) (hs : Ev (z.re * w.re < 0))
    (hz' : ‖z' - z‖ ≺[B] 1) (hw' : ‖w' - w‖ ≺[B] 1) :
    Ev (z'.re * w'.re < 0) := by
  filter_upwards [hs, signs hz hz', signs hw hw'] with _ hs h₁ h₂
  exact mul_neg_iff.mpr ((mul_neg_iff.mp hs).imp (And.imp h₁.1 h₂.2) (And.imp h₁.2 h₂.1))

/-! ## Passing seam estimates -/

open Outward.Exact
open Render (rj1)

theorem seam_put {x : V 4} (hx : x ∈ Bog.seam) :
    ∃ y, rad (sp y) ∈ Icc 0.120 0.13 ∧ putAt false y = x := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨taus z, ?_, ?_⟩
  · rw [sp_taus]
    exact ⟨le_trans (by norm_num) hz.1, hz.2⟩
  · rw [putAt, taus_taus]; rfl

theorem close_pair {E : Type*} [NormedAddCommGroup E] {x x' a : Hy E}
    (h : NearStd 1 a x) (h' : NearStd 1 a x') :
    ‖x - x'‖ ≺[Budget.level 1] 1 := by
  have hi : Ev (‖x - x'‖ ≤ dist x a + dist x' a) := by
    simp only [← dist_eq_norm]
    exact Ev.of_forall (dist_triangle_right x x' a)
  ugrow [h.close, h'.close, hi]

theorem seam_near [WeatherAPI] {D : Desk} {R : Bool → Hy (V 4 → ℝ)}
    (hd : D.RawOK) (hr : D.WeightOK R)
    (H : Hy Fabric) (hh : D.Gust H R) (x : Hy (V 4)) (hx : Ev (x ∈ Bog.seam)) :
    ‖Bog.gamma H x - Bog.gamma D.raw x‖ ≺[Budget.level 1] 1 ∧
    ‖rj1 H x - rj1 D.raw x‖ ≺[Budget.level 1] 1 := by
  obtain ⟨y, hy⟩ := ev_exists.mp (hx.mono seam_put)
  have hf : Desk.fieldOfView y := hy.left.mono fun h => h.2.trans (by norm_num)
  obtain ⟨z, hv⟩ := hd.report.view hf
  have h₀ := hv.rj1 false
  have h₁ := h₀.of_close (y := rj1 H (putAt false y)) (by
    simpa only [dist_eq_norm] using
      hd.report.rj1_raw hh.toGustLow false hf (hr.floor120 _ _ hy.left))
  have hc : Ev (ContinuousAt chr (rj1 D.raw (putAt false z))) := by
    filter_upwards [hd.good_raw] with i hg
    exact (chr_cd (n := ∞) (x := rj1 D.raw (putAt false z)) contDiffAt_id
       (hg _ (putAt_ne false z)).det_ne).continuousAt
  have e (g : Hy Fabric) : Ev (chr (rj1 g (putAt false y)) = Bog.gamma g x) :=
    hy.right.mono fun he => by rw [← he, Bog.gamma, puncture_eq _ (putAt_ne false y)]
  refine ⟨?_, ?_⟩
  · exact close_pair ((h₁.map (.const _) hc).congr (e H)) ((h₀.map (.const _) hc).congr (e D.raw))
  · have e' (g : Hy Fabric) : Ev (rj1 g (putAt false y) = rj1 g x) :=
      hy.right.mono (congrArg _)
    exact close_pair (h₁.congr (e' H)) (h₀.congr (e' D.raw))
/-! ## Using exact solution and the spectral relay -/

/-- A forecast metric with approximate solutions for linear tests,
both rough and soft. -/
structure Equipment (w : Theater) (d : Hy (Bool → ℝ)) (G : Hy Fabric)
    (R : Bool → Hy (V 4 → ℝ)) : Prop where
  broker : Broker w d G
  weight : w.desk.WeightOK R
  cuff : Brick.Cuff w.box R
  gust : w.desk.Gust G R
  dew : w.desk.Dew G
  vac : CdNegl w.site.K (grav G)
  rough (H : Hy Fabric) : Ev (Echo w.site.ticks H) → CdNegl w.site.K (H - G) →
    ∀ (b : Bool) (r : ℝ) (z : Hy ℂ), r ∈ Icc 0.12 0.13 →
    Ev (1 ≤ ‖z‖) → ‖z‖ ≲[w.scale.sub] 1 →
    Rough w.site.K w.site.period z r (R b) (curry (Pof b H w.site.T))

/-- The toll is a lower bound on every circle passed. -/
theorem toll_le {w : Theater} (h : w.Online)
    {d : Hy (Bool → ℝ)} {β : Hy ℝ} (c : w.ClearCircle w.anchor.toll d β) :
    Ev (w.anchor.toll ≤ β) := by
  let z : Hy ℂ := Real.exp (β * w.site.period)
  have hz : Ev (‖z‖ = Real.exp (β * w.site.period)) :=
    .of_forall (by
      intro
      unfold z
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  filter_upwards [(c.challenged false z hz).lower, hz, Broker.period_pos h]
    with _ h hz hp
  exact le_of_mul_le_mul_right (Real.exp_le_exp.mp (h.trans_eq hz)) hp

theorem rate_pos {w : Theater} (h : w.Online)
    {d : Hy (Bool → ℝ)} {β : Hy ℝ} (c : w.ClearCircle w.anchor.toll d β) :
    Ev (0 < β) := by
  filter_upwards [toll_le h c, h.cert.one_le_toll] with _ h ht
  exact one_pos.trans_le (ht.trans h)

namespace Equipment

variable {w : Theater} {d : Hy (Bool → ℝ)} {G H : Hy Fabric}
variable {R : Bool → Hy (V 4 → ℝ)}
variable (h : Equipment w d G R) (near : NearVac w.site.K w.site.ticks G H)

include h

theorem online : w.Online := h.broker.online

variable [WeatherAPI]

include near

theorem gust' : w.desk.Gust H R :=
  h.online.cert.toRawOK.report.gust_transfer h.weight.cover h.gust near.echo near.close

theorem dew' : w.desk.Dew H :=
  let rep := h.online.cert.toRawOK.report
  rep.dew_transfer (rep.gust h.gust) h.dew near.close

variable [Outward.Exact.API] [Control.Bank.API] [Control.Optic.FieldAPI]

omit near in
theorem safe (hw : Ev (Bog.SeamWitness w.desk.raw)) :
    Safe w.site.K w.site.ticks G := by
  refine Outward.Exact.API.safe h.online.cert h.weight h.gust h.dew h.cuff h.vac hw
    (fun H hh x hx => (seam_near h.online.cert.toRawOK h.weight H hh x hx).1) ?_ h.broker.ctrl
  intro H hh gh _ b z
  have hz : Ev (‖(z : ℂ)‖ = 1) := .of_forall (Circle.norm_coe z)
  exact h.rough H gh.echo hh b _ _ ⟨by norm_num, le_rfl⟩ (hz.mono Eq.ge) (by ugrow [hz])

open Cold Replay

variable [PlateAPI] [CovAPI]

theorem sharp {b : Bool} {z : Hy ℂ} {band : Hy Band} {defect : Hy ℂ} {active : Bool}
    (hc : w.Challenge w.anchor.toll d b z band defect) (ha : Ev (band.active = active)) :
    SharpPin w.site.K w.site.period z 0.12
      (curry (Pof b G w.site.T)) (curry (Pof b H w.site.T)) active
      (pole w.site.period z band) (curry band.sense) :=
  let lo := Broker.lower h.online hc
  Outward.Exact.API.pin h.online.cert h.weight h.gust (h.gust' near) (h.dew' near) near.close lo
    (hc.upper.mono w.level_le_poly)
    (h.rough H near.echo near.close b _ _ ⟨le_rfl, by norm_num⟩ lo (hc.upper.mono w.level_le_sub))
    (h.broker.pin hc ha)

/-- Challenge on an active band gives an exact border on the vacuum metric
at essentially the predicted defect. The column on the basic slab is real
and independent of twist. -/
theorem border {b : Bool} {x : Hy ℝ} {band : Hy Band} {defect : Hy ℂ}
    (hc : w.Challenge w.anchor.toll d b x band defect)
    (ha : Ev (band.active = true)) :
    ∃ c : Hy ℂ, ‖c - defect‖ ≺[w.scale.sub] 1 ∧
      Ev (Border (curry (Pof b H w.site.T)) 0.12 w.site.period
        (curry band.sense) (spool band.column) x c) := by
  obtain ⟨a, u, r, sp⟩ := h.broker.pin_reply (σ := 1) hc ha Ticket.zero (.of_forall norm_one.le)
  obtain ⟨c, hc', he⟩ := (h.sharp near hc ha).preserve rfl a u r
  refine ⟨c, ?_, ?_⟩
  · have hp : ‖c - a‖ ≺[w.scale.poly] 1 := by
      change ‖c - a‖ ≺₀[w.scale.poly] 1 at hc'
      ugrow [hc']
    have hs : ‖c - a‖ ≺[w.scale.sub] 1 := fun e => hp (e.mono w.scale.sub_le)
    simpa only [sub_add_sub_cancel] using strict_add hs (sp rfl (.of_forall ⟨rfl, rfl⟩))
  · filter_upwards [he, Broker.nice hc] with _ he hn
    obtain ⟨v, hv, hr, hop⟩ := he
    refine ⟨v, hv, hr, fun t ht => ?_⟩
    rw [hop, Pi.smul_apply, pole_slab hn ht, Pi.smul_apply]

variable [RelayAPI] [Speaker.Panel] [Storm.GeometryAPI]
variable (s : SetUp w.desk H) {β γ : Hy ℝ}

include s

theorem gap (c : w.ClearCircle w.anchor.toll d β) (b : Bool) :
    Ev (Gap (operator b H w.site.T) (fshop 0.12) w.site.period β) := by
  refine s.gap (k := 100000000) (by decide) (rate_pos h.online c) ?_
  exact fun z hz =>
    (h.sharp near (c.challenged b z hz)
      (.of_forall (show Band.blank.active = false from rfl))).surj rfl

theorem emit (c : w.ClearCircle w.anchor.toll d β) (k : ℕ) :
    Ev (∀ b, (lensSpeaker b H w.site.T).CanEmit k w.site.period β) :=
  all_fin fun b => s.emit (toll_le h.online c) (h.gap near s c b) k

/-- Strict increase going from upper rate to lower rate; both sides. -/
theorem rank (j : w.ClearJump w.anchor.toll d β γ) :
    Ev (∀ b,
      (lensSpeaker b H w.site.T).rank w.site.period β <
      (lensSpeaker b H w.site.T).rank w.site.period γ) := by
  refine all_fin fun b => ?_
  obtain ⟨x, y, band, ha, hxy, ht, u, v, hu, hv, hs, hu', hv'⟩ := j.between b
  obtain ⟨u₀, hu₀, bu⟩ := h.border near hu ha
  obtain ⟨v₀, hv₀, bv⟩ := h.border near hv ha
  refine s.rank_lt (rate_pos h.online j.lower) j.ordered (h.gap near s j.upper b)
    ((Broker.nice hu).mono sense_cont) hxy (fun z hz => (ht z hz).1) ?_
    bu bv (signs_pair hu' hv' hs hu₀ hv₀)
  intro z hz
  obtain ⟨_, hc⟩ := (ht z hz).2
  obtain ⟨a, _, ha⟩ := h.border near hc ha
  exact ev_exists.mpr ⟨a, ha⟩

end Equipment

/-! ## Robust geometry -/

open Vacuum

section

/-- Pass a low-order stability test from the level-one raw geometry
to any new metric. -/
theorem stable {α : Type} [Nonempty α]
    (s : Set α) (diff : Fabric → Fabric → α → ℝ)
    (pre post : Fabric → Prop)
    {g h : Hy Fabric} (std : Std 1 g)
    (stable : Ev (∃ ε > 0,
      ∀ u, pre u → (∀ x ∈ s, diff u g x ≤ ε) → post u))
    (hh : Ev (pre h))
    (dif : ∀ x : Hy α, Ev (x ∈ s) → diff h g x ≺[Budget.level 1] 1) :
    Ev (post h) := by
  rw [Std.ev_exists (k := 1) (by ustd [std])] at stable
  obtain ⟨ε, he, he'⟩ := stable
  have hi : Ev (∀ x ∈ s, diff h g x ≤ ε) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    filter_upwards [Budget.strict_level_iff.mp (dif x hx) ε he he'.left] with _ hd
    rw [abs_one, mul_one] at hd
    exact (le_abs_self _).trans hd.le
  filter_upwards [he'.right, hh, hi] with _ he hh hi
  exact he h hh hi

variable {D : Desk} {R : Bool → Hy (V 4 → ℝ)} {G : Hy Fabric}
variable (hd : D.RawOK)
include hd

theorem pos : Ev (0 < D.p) := hd.two_le_p.mono (lt_of_lt_of_le (by decide))

variable (he : D.Extra)
include he

theorem raw_witness : Ev (Bog.SeamWitness D.raw) := by
  filter_upwards [he.ward, hd.good_raw, hd.cd_raw 2] with _ h hg hc
  exact (h.shields hg hc).seamWitness

theorem base [FaceAPI] (hw : D.Warm G) : Ev (∀ b, Base (face b G)) := by
  refine stable X (fun u v x => ‖u x - v x‖) (fun _ => True)
    (fun g => ∀ b, Base (face b g)) hd.raw_std ?_ (.of_forall trivial) (fun x _ => hw.near x)
  filter_upwards [pos hd, hd.echo_raw, hd.cd_raw 0, all_fin he.base] with _ hp he hc hb
  obtain ⟨ε, he, he'⟩ := FaceAPI.stable hp he hc hb
  exact ⟨ε, he, fun u _ => he' u⟩

omit hd he in
theorem gust_cd_two (hg : D.Gust G R) : Ev (IsCd 2 G) :=
  (hg.poly 2).mem.mono fun h => h.choose_spec.isCd

theorem witness [SeamAPI] [WeatherAPI] (hr : D.WeightOK R) (hg : D.Gust G R) :
    Ev (Bog.SeamWitness G) := by
  refine stable Bog.seam (fun u v x => ‖rj1 u x - rj1 v x‖) (fun g => Good g ∧ IsCd 2 g)
    _ hd.raw_std ?_ ((hd.report.gust hg).good.and (gust_cd_two hg))
    (fun x hx => (seam_near hd hr G hg x hx).2)
  filter_upwards [hd.echo_raw, pos hd, hd.good_raw, hd.cd_raw 50, raw_witness hd he]
    with _ he hp hg hc hw
  obtain ⟨ε, he, he'⟩ := SeamAPI.stable he hp hg hc hw
  exact ⟨ε, he, fun u h => he' u h.1 h.2⟩

open Damping
variable [Eye.ReverseAPI] [Flight.ReverseAPI]

omit hd he in
theorem damped (hf : Freeze D.P G D.d D.toll)
    (hb : Ev (∀ b, Base (face b G))) (hc : Ev (IsCd 2 G)) (k : ℕ) : Ev (Damped k G) := by
  filter_upwards [hb, hc, hf.freq false k, hf.freq true k] with _ hb hc hp hq
  let i := (Flight.ReverseAPI.freq_iff _ _ _ _).mp hp
  let d := (Flight.ReverseAPI.freq_iff _ _ _ _).mp hq
  exact ⟨hb false, i, Eye.ReverseAPI.freqD hb (fun _ => hc.contDiffAt) d⟩

variable [WeatherAPI] [FaceAPI] [Cone.Station.API] [EAlg.GeometryAPI]

theorem clean (hg : D.Gust G R) (hf : Freeze D.P G D.d D.toll)
    (hv : Ev (grav G = 0)) (hi : Ev (Render.Intrinsic 2 D.p G))
    (m : ℕ) : Ev (Clean m D.p G) := by
  let k := max m Render.coreLevel
  have hb := base hd he (hd.report.gust hg).toWarm
  filter_upwards [hb, pos hd, hg.echo, hv, hi, (hg.poly k).mem,
    damped hf hb (gust_cd_two hg) k] with _ hb hp he hv hi hm hd
  exact (Clean.of_station (le_max_right _ _) ⟨hp, he, hv, hi, hd, hm⟩ hb).mono (le_max_left _ _)

end

/-! ## From equipment to exact stations -/

variable [WeatherAPI] [CovAPI] [SeamAPI] [FaceAPI]
variable [SnowAPI] [PlateAPI] [Eye.ReverseAPI] [Flight.ReverseAPI]
variable [Cone.Station.API] [EAlg.GeometryAPI] [Storm.GeometryAPI]
variable [Speaker.Panel] [Rect.TransmissionAPI] [Cold.RelayAPI]
variable [Outward.Exact.API] [Control.Bank.API] [Control.Optic.FieldAPI]

theorem Equipment.passage {w : Theater} {d : Hy (Bool → ℝ)} {G : Hy Fabric}
    {R : Bool → Hy (V 4 → ℝ)}
    (h : Equipment w d G R) (he : w.desk.Extra) :
    Safe w.site.K w.site.ticks G ∧
      ∀ H : Hy Fabric, NearVac w.site.K w.site.ticks G H → Demonstrates w d H := by
  have cert := h.online.cert
  have hr := cert.toRawOK
  have safe := h.safe (raw_witness hr he)
  refine ⟨safe, ?_⟩
  intro H near
  have gust := h.gust' near
  have ice := (SnowAPI.winter hr cert.stock).gust h.weight gust (h.dew' near)
  have plate := (PlateAPI.pantry hr).gust h.weight gust
  have hc := clean hr he gust ice near.vacuum (safe.intrinsic H near)
  have s := setUp hr ice plate ((hc _).mono Clean.sound) near.vacuum near.echo
  have light (β : Hy ℝ) (c : w.ClearCircle w.anchor.toll d β) (m : ℕ) :
      Ev (Light m w.site.ticks ⟨H, w.site.T, β⟩) := by
    filter_upwards [hr.two_le_p, rate_pos h.online c, hc m, hr.cd_d, hr.echo_d,
      h.emit near s c m] with _ hp pos hc cd echo emit
    exact ⟨hp, pos, hc.sound, hc.echo, fun _ => cd.contDiffAt, echo, emit⟩
  refine ⟨hc, ?_, ?_⟩
  · intro β c m
    filter_upwards [hc m, witness hr he h.weight gust, light β c m]
    exact fun _ hc hw hl => ⟨hc, hw, hl⟩
  · intro β γ j m
    filter_upwards [j.ordered, light γ j.lower m, h.rank near s j]
    exact fun _ ho hl hr => ⟨ho, hl, hr⟩

open Control Control.Forward

variable [Bank.SafeAPI] [Radii] [Forward.API]

public theorem stationPassage : API := by
  constructor
  constructor
  intro w d G full _ candidate
  have hw := full.online
  have safe : Bank.Safe w.site.mint w.site.ticks := hw.cert.toRawOK.safe
  have weight := Radii.ok w hw
  have broker : Broker w d G :=
    ⟨hw,
     ⟨_, weight, candidate.gust⟩,
     candidate.reply,
     safe.domain,
     fun b _ hy => (safe.chamber b hy).via.mono_budget w.level_le_sub,
     fun b _ hy => (safe.chamber b hy).viaInv.val.mono w.level_le_sub⟩
  refine Equipment.passage
    ⟨broker, weight, Radii.cuff w hw, candidate.gust, candidate.dew, candidate.vac, ?_⟩
    full.extra
  exact fun _ echo close b _ _ hr =>
    Forward.API.rough w hw full.shadow candidate.gust candidate.dew candidate.vac
      candidate.basket echo close b (.const _) (.of_forall (by norm_num at hr ⊢; exact hr))

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Beacon.stationPassage

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Beacon
