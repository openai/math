module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FJ
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Rows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Angular
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Motion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Twist
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameMark
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthCoordsAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections

/-!
# High coefficients of a periodic frame

After the coefficients of heights < 6 are set, solve all remaining
equations successively by height. We use infinitesimal precomposition
(the frame "action") to measure a change at a particular height. Indeed
on associated graded spaces the error variation formula, in this variable,
is diagonal: rate minus time derivative. The approximation to alignment
from heights < 6 already suffices for that conclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameHigh

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl Filter Topology Angular
open scoped EO Est PD

variable {c : Config} {d h : ℕ}

/-- The high filtration. -/
def high (c : Config) (h : ℕ) : Submodule ℝ (Frame c) where
  carrier := {w | ∀ r : Row c, r.height < h → r.get w = 0}
  zero_mem' r _ := Row.zero _
  add_mem' hx hy r hr := (Row.add ..).trans (by rw [hx r hr, hy r hr, add_zero])
  smul_mem' _ _ hx r hr := (Row.smul ..).trans (by rw [hx r hr, smul_zero])

abbrev High (h : ℕ) (w : Frame c) : Prop := w ∈ high c h
variable {z w : Frame c}

lemma High.mono (hw : High h w) {i} (h' : i ≤ h) : High i w :=
  fun r hr => hw r (hr.trans_le h')

lemma High.slope (hw : High 6 w) : w.1.slope = 0 := hw (some .vert) (by simp [Row.height])

lemma High.ang0 (hw : High 6 w) : w.1.angular 0 = 0 := by
  ext i
  exact (w.1.pds_angular 0 i).trans (hw (some (.angular i 0))
    (show 3 < 6 by decide))

lemma axes_eq {z' : Frame c} (he : High 6 (z'-z)) (hone : 1 ≤ c.N) :
    z'.1.axes = z.1.axes := by
  ext i j
  have H (p : Pose c) : p.axes i j = p (.angular i (AM.single hone j)) := by
    have := p.pds_angular (AM.single hone j) i
    rw [AM.single_list] at this
    exact this
  rw [H, H]
  exact sub_eq_zero.mp (he (some (.angular i (AM.single hone j))) (by simp [Row.height]))

/-! ### Action of high variations

The action is filtration-preserving (`High.action`). On graded pieces it only depends
on the low frame coefficients (`independent`). Use the triangular formulas for
infinitesimal precomposition in this chart ansatz; first, a principal part calculation. -/

section principal

lemma compose_zero {f : S} {A : X 2 → X 2} (hf : CAt ⊤ f 0) (hA : CAt ⊤ A 0)
    (ha : A 0 = 0) (l : List (Fin 2)) (vf : Van (l.length+1) f) :
    pds l (f ∘ A) 0 = 0 := by
  have h : JEq (A 0) l.length f (fun _ => 0) := by
    rw [ha]
    refine ⟨hf.lower le_top, by est, fun w hw => ?_⟩
    rw [vf w (Nat.lt_succ_of_le (Nat.cast_le.mp hw))]
    simp
  exact ((h.pre (hA.lower le_top)).jets l le_rfl).trans (by simp [Function.comp_def])

lemma step {f : S} {A : X 2 → X 2} (hf : CAt ⊤ f 0) (hA : CAt ⊤ A 0)
    (ha : A 0 = 0) (l : List (Fin 2)) (i : Fin 2) (vf : Van (l.length+1) f) :
    pds (l++[i]) (f ∘ A) 0 = ∑ j, jac A 0 j i * pds l (pd j f ∘ A) 0 := by
  have a : CAt 1 f (A 0) := ha.symm ▸ hf.lower le_top
  rw [pds_snoc]
  have H (j : Fin 2) :
      Coeff l (fun θ => pd i A θ j * pd j f (A θ)) (pd i A 0 j * pds l (pd j f ∘ A) 0) := by
    have F : CAt ⊤ (pd j f) 0 := by est
    refine (Coeff.of_reg (f := pd j f ∘ A) _ ?_).mul_top ?_ (by est)
    · exact ((show CAt ⊤ (pd j f) (A 0) by rwa [ha]).chain hA).lower le_top
    · intro w hw
      exact compose_zero F hA ha w ((vf.pd j).lower (by omega))
  refine ((Coeff.sum H).cong ?_).eq
  filter_upwards [(hA.lower (l := 1) le_top).ev (by simp),
    hA.continuousAt.eventually (a.ev (by simp))] with x hx hy
  exact (pd_comp i hy.diff1 hx.diff1).symm

/-- To pull back a function vanishing to order d and read a degree-d
coefficient, we only need the linear term of the inner map germ. -/
lemma top {f : S} {A B : X 2 → X 2} (hf : CAt ⊤ f 0)
    (hA : CAt ⊤ A 0) (hB : CAt ⊤ B 0)
    (ha : A 0 = 0) (hb : B 0 = 0) (he : jac A 0 = jac B 0) (l : List (Fin 2))
    (vf : Van l.length f) :
    pds l (f ∘ A) 0 = pds l (f ∘ B) 0 := by
  induction l using List.reverseRecOn generalizing f with
  | nil => simp [ha, hb]
  | append_singleton l i ih =>
    simp only [List.length_append, List.length_singleton] at vf
    rw [step hf hA ha l i vf, step hf hB hb l i vf, he]
    refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
    exact ih (by est) (by simpa using vf.pd j)

end principal

def A (z : Frame c) (θ : X 2) : X 2 := z.1.angular θ - z.1.angular 0

@[local est] lemma ang_reg (p : Pose c) (θ : X 2) : CAt ⊤ p.angular θ :=
  FJ.right (p.smooth_angular θ)

lemma A_zero (z : Frame c) : A z 0 = 0 := sub_self _

lemma A_reg (z : Frame c) : CAt ⊤ (A z) 0 := by unfold A; est

lemma A_jac (z : Frame c) : jac (A z) 0 = z.1.axes := by
  ext i j
  rw [Pose.axes, jac_apply, jac_apply]
  unfold A
  pdiff
  simp

lemma jac_reg (z : Frame c) : CAt ⊤ (jac z.1.angular) 0 := by
  unfold jac; est

lemma field (hz : z.Valid) (hw : High 6 w) :
    ∀ᶠ p in 𝓝 ((0, 0) : ℝ × X 2),
      let y := z.1.field w.1 (here p.1 p.2)
      y 0 = z.1.slope⁻¹ * w.1.graph (A z p.2) ∧
      X.tail y = (jac z.1.angular p.2).inv.mv (w.1.angular p.2) := by
  have r := (jac_reg z).det
  filter_upwards [hz.field_here w.1, continuousAt_snd.eventually
    (r.continuousAt.eventually_ne hz.axes_det.ne')] with p hp hd
  simp only [hw.slope, hw.ang0, zero_mul, zero_add, map_zero, sub_zero] at hp
  refine ⟨(eq_inv_mul_iff_mul_eq₀ hz.pos.ne').mpr hp.2, ?_⟩
  rw [← hp.1, ← jac_mv, Mat.inv_mv_mv hd]

lemma along_slice : Tendsto (fun θ : X 2 => ((0 : ℝ), θ)) (𝓝 0) (𝓝 (0, 0)) := by
  exact (continuous_const.prodMk continuous_id).continuousAt

lemma pure (hz : z.Valid) (hw : High 6 w) (a : AM (c.N+1)) :
    (z.action w).1 (.pure a) = z.1.slope⁻¹ * pds a.list (w.1.graph ∘ A z) 0 := by
  refine (fiber_pure c a).trans ?_
  have r := ((FJ.right (w.1.smooth_graph (A z 0))).chain (A_reg z))
  refine (((Coeff.of_reg a.list (r.lower le_top)).scale _).cong ?_).eq
  exact (along_slice.eventually (field hz hw)).mono fun _ h => h.1.symm

lemma angular (hz : z.Valid) (hw : High h w) (hh : 6 ≤ h)
    (i : Fin 2) (a : AM c.N) (ha : 2*a.deg + 3 ≤ h) :
    (z.action w).1 (.angular i a) = ∑ j, z.1.axes.inv i j * w.1 (.angular j a) := by
  refine (fiber_angular c ((hz.field_reg w.1 _).lower le_top) i a).trans ?_
  have rr := (jac_reg z).matInv hz.axes_det.ne'
  have H (j : Fin 2) (b : AM c.N) :
      Coeff b.list (fun θ => w.1.angular θ j) (w.1 (.angular j b)) :=
    ⟨by est, (pds_apply _ ((ang_reg _ _).lower le_top) _).trans (w.1.pds_angular b j)⟩
  have P (j : Fin 2) : Coeff a.list
      (fun θ => (jac z.1.angular θ).inv i j * w.1.angular θ j)
      (z.1.axes.inv i j * w.1 (.angular j a)) := by
    refine (H j a).mul_top ?_ (by est)
    rw [AM.length_list]
    refine Van.of_am c.N (a.deg_le.trans (Nat.le_succ _)) (by est) fun b hb => ?_
    exact (H j b).eq.trans (hw (some (.angular j b)) (by simp only [Row.height]; omega))
  refine ((Coeff.sum P).cong ?_).eq
  exact (along_slice.eventually (field hz (hw.mono hh))).mono fun _ he =>
    (congrFun he.2 i).symm

lemma High.graph (hw : High h w) (hd : d ≤ c.N+2) (h' : 2*d ≤ h+1) :
    Van d w.1.graph :=
  Van.of_am _ hd ((FJ.right (w.1.smooth_graph 0)).lower le_top) fun a ha =>
    (w.1.pds_graph a).trans (hw (some (.pure a)) (by simp only [Row.height]; omega))

lemma get (k : Key c) (z : Frame c) : Row.get (some k) z = z.1 k := rfl

lemma High.action (hw : High h w) (hz : z.Valid) (hh : 6 ≤ h) : High h (z.action w) := by
  rintro (_|(_|a|⟨i, a⟩)) hr
  · exact hw none hr
  · exact (mul_eq_zero.mp ((hz.action_vert w.1).trans (hw.mono hh).slope)).resolve_left hz.pos.ne'
  · rw [get, pure hz (hw.mono hh), compose_zero (FJ.right (w.1.smooth_graph 0))
      (A_reg z) (A_zero z), mul_zero]
    rw [AM.length_list]
    exact hw.graph (Nat.add_le_add_right a.deg_le 1) (by simp only [Row.height] at hr; omega)
  · rw [get, angular hz hw hh _ _ hr.le]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact mul_eq_zero_of_right _ (hw (some (.angular j _)) hr)

lemma High.unaction (hw : High h w) (hz : z.Valid) (hh : 6 ≤ h) : High h (z.unaction w) := by
  let A : high c h →ₗ[ℝ] high c h :=
    hz.frameIso.toLinearMap.restrict fun x hx => by
      change hz.frameIso x ∈ _
      rw [hz.frameIso_apply]
      exact High.action hx hz hh
  have hi : Function.Injective A := fun _ _ he =>
    Subtype.ext (hz.frameIso.injective (congrArg Subtype.val he))
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hi ⟨w, hw⟩
  have e : hz.frameIso x = w := congrArg Subtype.val hx
  rw [← hz.frameIso_symm_apply, ← e, hz.frameIso.symm_apply_apply]
  exact x.property

lemma independent (hw : High h w) (hh : 6 ≤ h) (hone : 1 ≤ c.N)
    {z' : Frame c} (hz : z.Valid) (hz' : z'.Valid) (he : High 6 (z'-z))
    (r : Row c) (hr : r.height = h) :
    r.get (z'.action w) = r.get (z.action w) := by
  have aa := axes_eq he hone
  have hw' := hw.mono hh
  rcases r with (_|(_|a|⟨i, a⟩)) <;> simp only [Row.height] at hr
  · omega
  · omega
  · have es : z'.1.slope = z.1.slope := sub_eq_zero.mp he.slope
    rw [get, get, pure hz' hw', pure hz hw', es]
    rw [top (FJ.right (w.1.smooth_graph 0)) (A_reg z') (A_reg z) (A_zero z') (A_zero z)
      (by rw [A_jac, A_jac, aa])]
    rw [AM.length_list]
    exact hw.graph (a.deg_le.trans (Nat.le_succ _)) (by omega)
  · rw [get, get, angular hz' hw hh _ _ hr.le, angular hz hw hh _ _ hr.le, aa]

/-! ### Associated graded bracket

High variations produce generators with no vertical dependence and only affine
momentum dependence. This makes available the diagonal bracket formula of
`Orders` **even when the metric is not fully aligned**. -/

abbrev R (z w : Frame c) := fiber (z.1.field w.1)

lemma R_reg (hz : z.Valid) (w : Frame c) (u : Stage) : CAt ⊤ (R z w) u :=
  fiber_reg (hz.field_reg _ _)

lemma vp {θ : X 2} {f : Stage → ℝ} (hf : CAt 1 f (angleSlice θ)) (a : ℝ)
    (he : ∀ᶠ r in 𝓝 0, f (here r θ, 0) = a) :
    pd (.inl 0) f (angleSlice θ) = 0 := by
  exact (hasDerivAt_stage_vert hf).unique ((hasDerivAt_const 0 a).congr_of_eventuallyEq he)

lemma narrow (hz : z.Valid) (hw : High 6 w) : Narrow (R z w) := by
  have pdR (i : Fin 2) (u : Stage) :
      pd (.inr i) (R z w) u = z.1.field w.1 u.1 i.succ :=
    fiber_pd u ((hz.field_reg _ _).lower le_top) i
  have ev := along_slice.eventually ((field hz hw).eventually_nhds)
  have tn (θ : X 2) : Tendsto (fun r => (r, θ)) (𝓝 0) (𝓝 ((0 : ℝ), θ)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  constructor
  · filter_upwards [ev] with θ he
    exact vp ((R_reg hz _ _).lower le_top) (z.1.slope⁻¹ * w.1.graph (A z θ))
      (((tn θ).eventually he).mono fun _ e => (fiber_zero _).trans e.1)
  · intro i; filter_upwards [ev] with θ he
    refine (pd_comm _ _ ((R_reg hz w _).lower le_top)).trans ?_
    exact vp ((R_reg hz w _).pd _ le_top) ((jac z.1.angular θ).inv.mv (w.1.angular θ) i)
      (((tn θ).eventually he).mono fun _ e => (pdR i _).trans (congrFun e.2 i))
  · intro i j
    refine Eventually.of_forall fun θ => ?_
    change pd (.inr i) (pd (.inr j) (R z w)) (angleSlice θ) = 0
    rw [funext (pdR j)]
    have hh := hz.field_reg w.1 (angleSlice θ).1
    pdiff; simp

variable {g : GField} {v : Rates} {t L : ℝ}

lemma align {H : Stage → ℝ} (hone : 1 ≤ c.N)
    (hr : CAt ((c.N : ℕ∞)+2) H pole)
    (he : ∀ k : Key c, Row.height (some k) < 6 → read c H k = (target c v).1 k) :
    Match c 1 v H := by
  refine ⟨le_rfl, hr, (he .vert (by simp [Row.height])).trans (target_vert ..), ?_, ?_⟩
  · refine vanish_T (c := c) (hr.lower (by enat_omega)) (fun a ha => ?_) (by omega)
    rw [he, target_pure]
    simp only [Row.height]; omega
  · intro i
    have hp : CAt c.N (P i H) 0 := reg (hr.pd _ (by enat_omega))
    refine Van.of_am c.N (by omega) (by est) fun a ha => ?_
    rw [pds_sub _ (hp.lower (by simpa using a.deg_le)) (by est)]
    apply sub_eq_zero.mpr
    refine (he (.angular i a) (by simp only [Row.height]; omega)).trans ?_
    have hy : CAt 1 (dilator v) focus := by unfold dilator; est
    refine (fiber_angular c hy i a).trans ?_
    simp [dilator, here]

lemma diag {H : Stage → ℝ} (hm : Match c 1 v H)
    (hz : z.Valid) (r : Row c) (hw : High r.height w) (hr : 6 ≤ r.height) (σ : Stage → ℝ) :
    r.get (extract c (bracket H (R z w)) (bracketSpin H σ (R z w) (fun _ => w.2))) =
      r.rate v * r.get (z.action w) := by
  have ha := hw.action hz hr
  exact hm.diag ((R_reg hz w pole).lower le_top) (.inr (narrow hz (hw.mono hr))) _ _ r
    (fun b => ha (some (.pure b))) (fun j b hb _ => ha (some (.angular j b)) hb)

/-! ### Periodic frames -/

structure Setup (c : Config) (g : GField) (L : ℝ) (m : Mark) where
  dom : FrameDomain c g L
  mark : IsMark g L m
  good : Good c m.v
  start : ℝ → Frame c
  reg : ContDiff ℝ 1 start
  per : Function.Periodic start L
  prelim (x) : SameSmall x start ↔
    Tracks m x ∧ (∀ t, (x t).Valid) ∧ (x 0).pin = ![1, 1, 1, 0]

variable {m : Mark} {s : Setup c g L m} {x y : ℝ → Frame c}

structure Trial (s : Setup c g L m) (x : ℝ → Frame c) : Prop where
  small : SameSmall x s.start
  diff : Differentiable ℝ x

def Setup.err (_s : Setup c g L m) (x : ℝ → Frame c) (r : Row c) (t : ℝ) : ℝ :=
  r.get ((x t).error (deriv x t) g m.v t)

namespace Trial
variable (hx : Trial s x)
include hx

lemma tracks : Tracks m x := ((s.prelim x).mp hx.small).1
lemma valid : ∀ t, (x t).Valid := ((s.prelim x).mp hx.small).2.1

lemma temp (t : ℝ) : TemporalAt ((c.N : ℕ∞)+2) g ((x t).1.event t) :=
  s.dom.good _ ((hx.valid t).event_mem _)

lemma low (r : Row c) (hr : r.height < 6) (t : ℝ) : s.err x r t = 0 :=
  hx.tracks.error s.mark s.dom hx.valid hx.diff t r hr

lemma matched (t : ℝ) : Match c 1 m.v ((x t).h (deriv x t) g t) :=
  align s.dom.one (Frame.h_reg (hx.valid t) _ (hx.temp t)) fun k hk =>
    sub_eq_zero.mp (hx.low (some k) hk t)

lemma error_reg (t : ℝ) :
    CAt 1 (fun q => q.2.1.error q.2.2 g m.v q.1) (t, x t, deriv x t) := by
  refine (FJ.Plot.static ?_ ?_ ?_ ?_ ?_).error ?_ ?_
  · exact (hx.temp t).smooth.lower (by enat_omega)
  · exact (hx.temp t).eventually_temporal.self_of_nhds
  · exact hx.valid t
  all_goals est

lemma shift (hy : ∀ t, High 6 (y t)) (hd : Differentiable ℝ y) :
    Trial s (x+y) := by
  refine ⟨fun t r hr => ?_, hx.diff.add hd⟩
  rw [Pi.add_apply, Row.add, hy t r hr, add_zero, hx.small t r hr]

end Trial

def U (r : Row c) (x y : ℝ → Frame c) (t : ℝ) : ℝ :=
  r.get ((x t).action (y t))

lemma U_deriv (hx : Trial s x) (hy : Differentiable ℝ y) (r : Row c) (t : ℝ) :
    HasDerivAt (U r x y) (r.get (fderiv ℝ (Function.uncurry Frame.action) (x t, y t)
      (deriv x t, deriv y t))) t := by
  have p : Run t (fun t => (x t, y t)) (x t, y t) (deriv x t, deriv y t) :=
    ⟨rfl, (hx.diff t).hasDerivAt.prodMk (hy t).hasDerivAt⟩
  exact r.get_deriv (p.map (((hx.valid t).smooth_frameAction _).diff le_top)).der

/-- The key finite difference identity, valid once heights < 6 are solved.
Add a correction y at some height. At that height the correction in action
coordinates is insensitive to how many corrections we've already made—only the
low solution matters. Thus along this line the derivative of the error at this
height (rate minus time derivative of the action coordinate) is constant. -/
lemma change (hx : Trial s x) (dy : Differentiable ℝ y) (r : Row c)
    (hy : ∀ t, High r.height (y t)) (hr : 6 ≤ r.height) (t : ℝ) :
    s.err (x+y) r t = s.err x r t + (r.rate m.v * U r x y t - deriv (U r x y) t) := by
  let b (a : ℝ) := x + a • y
  let F (a : ℝ) := s.err (b a) r t
  let d := r.rate m.v * U r x y t - deriv (U r x y) t
  have H (a : ℝ) : HasDerivAt F d a := by
    have hi (u : ℝ) : High 6 ((a • y) u) :=
      (high c 6).smul_mem a ((hy u).mono hr)
    have hb : Trial s (b a) := hx.shift hi (dy.const_smul _)
    have he : U r (b a) y = U r x y := by
      funext u
      refine independent (hy u) hr s.dom.one (hx.valid u) (hb.valid u) ?_ r rfl
      simpa [b] using hi u
    have hp : Run a (fun v => (b v t, deriv (b v) t)) (b a t, deriv (b a) t)
        (y t, deriv y t) := by
      refine ⟨rfl, ?_⟩
      simp only [b, deriv_add (hx.diff t) ((dy t).const_smul _),
        deriv_const_smul _ (dy t)]
      exact (hasDerivAt_affine ..).prodMk (hasDerivAt_affine ..)
    have e := r.get_deriv (hp.map ((hb.error_reg t).right.diff1)).der
    rw [Frame.variation (hb.valid t) _ (hb.temp t), Row.sub,
      diag (hb.matched t) (hb.valid t) r (hy t) hr] at e
    dsimp only [d]
    rw [← he, (U_deriv hb dy r t).deriv]
    exact e
  obtain ⟨_, -, eq⟩ := exists_hasDerivAt_eq_slope F (fun _ => d) zero_lt_one
    (fun a _ => (H a).continuousAt.continuousWithinAt) (fun a _ => H a)
  change _ = _ + d
  rw [eq]; simp [F, b]

structure Step (s : Setup c g L m) (h : ℕ) (x : ℝ → Frame c) : Prop extends Trial s x where
  reg : ContDiff ℝ 1 x
  per : Function.Periodic x L
  done (r : Row c) : r.height < h → ∀ t, s.err x r t = 0

lemma rate (hv : Good c v) (r : Row c) (hr : 6 ≤ r.height) : r.rate v ≠ 0 := by
  rcases r with (_|(_|a|⟨i, a⟩)) <;> simp only [Row.height] at hr
  · omega
  · omega
  · exact hv.pure_rate
  · intro he
    rw [(hv.angular_rate i a).mp he, AM.single_deg] at hr
    omega

namespace Step
variable (hx : Step s h x)
include hx

lemma continuous (r : Row c) : Continuous (s.err x r) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (continuous_id.prodMk
    (hx.diff.continuous.prodMk (contDiff_one_iff_deriv.mp hx.reg).2)).continuousAt (x := t)
  have u := (hx.toTrial.error_reg t).continuousAt
  exact r.getL.continuous.continuousAt.comp (u.comp (f := fun t => (t, x t, deriv x t)) h)

lemma periodic (r : Row c) : Function.Periodic (s.err x r) L := by
  intro t
  rw [Setup.err, Setup.err, hx.per t, ← deriv_comp_add_const,
    show (fun v => x (v+L)) = x from funext hx.per]
  unfold Frame.error Frame.h Frame.spin
  rw [show (fun y => g (X.cons (t+L) y)) = (fun y => g (X.cons t y)) from
    funext (s.dom.periodic.cons t), s.dom.periodic.spin t]

lemma scalar (hh : 6 ≤ h) (r : Row c) :
    ∃ p : ℝ → ℝ, ContDiff ℝ 1 p ∧ Function.Periodic p L ∧
      (r.height < h → ∀ t, p t = 0) ∧
      (r.height ≤ h → Twist.solves (r.rate m.v) (s.err x r) p) := by
  by_cases hr : r.height = h
  · obtain ⟨p, hd, hp⟩ := Twist.periodic_real (hx.continuous r) (hx.periodic r) s.dom.pos.ne'
      (rate s.good r (by omega))
    refine ⟨p, ?_, hp, fun _ => by omega, fun _ => hd⟩
    have h : Differentiable ℝ p := fun t => (hd t).differentiableAt
    refine contDiff_one_iff_deriv.mpr ⟨h, ?_⟩
    rw [funext (fun t => (hd t).deriv)]
    exact ((continuous_const (y := r.rate m.v)).smul h.continuous).add (hx.continuous r)
  · refine ⟨fun _ => 0, contDiff_const, fun _ => rfl, fun _ _ => rfl, fun hr t => ?_⟩
    rw [hx.done r (by omega), smul_zero, add_zero]
    exact hasDerivAt_const _ _

/-- Solve the next height. Solve scalar ODEs for the corrections in action
coordinates; pull the correction back to the high frame coefficients. -/
lemma succ (hh : 6 ≤ h) : ∃ y, Step s (h+1) y := by
  choose p hp hs hl hd using hx.scalar hh
  let u (t : ℝ) : Frame c := Row.pack fun r => p r t
  have hu : ContDiff ℝ 1 u := by
    unfold u Row.pack
    exact (contDiff_pi.mpr fun k => hp (some k)).prodMk (hp none)
  let y (t : ℝ) := (x t).unaction (u t)
  have hy : ContDiff ℝ 1 y := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    have h : CAt 1 (fun a => (x a, u a)) t := (hx.reg.prodMk hu).contDiffAt
    exact (((hx.valid t).smooth_frameUnaction _).lower le_top).chain (f := fun a => (x a, u a)) h
  have dy := (contDiff_one_iff_deriv.mp hy).1
  have hi (t : ℝ) : High h (y t) := by
    refine High.unaction ?_ (hx.valid t) hh
    exact fun r hr => (Row.get_pack ..).trans (hl r hr t)
  have h' := hx.toTrial.shift (fun t => (hi t).mono hh) dy
  refine ⟨_, h', hx.reg.add hy, hx.per.add ?_, ?_⟩
  · intro t
    simp only [y, u, hx.per t, show ∀ r, p r (t+L) = p r t from fun r => hs r t]
  · intro r hr t
    rcases lt_or_ge r.height 6 with hr' | hr'
    · exact h'.low _ hr' t
    have e : U r x y = p r := by
      funext t
      unfold U y u
      rw [(hx.valid t).frameAction_unaction, Row.get_pack]
    rw [change hx.toTrial dy r (fun a => (hi a).mono (by omega)) hr',
        e, (hd r (by omega) t).deriv, smul_eq_mul]
    ring

end Step

lemma Trial.zero (hx : Trial s x) (t : ℝ) :
    (x t).error (deriv x t) g m.v t = 0 ↔ deriv x t = frameVel g m.v t (x t) :=
  Frame.error_zero (hx.valid t) _ _
    ⟨(hx.temp t).smooth.lower (by enat_omega), (hx.temp t).eventually_temporal⟩

namespace Setup
variable (s)

include s

lemma existence : ∃ x : ℝ → Frame c, Normal g L m x := by
  have iter (n : ℕ) : ∃ x, Step s (6+n) x := by
    induction n with
    | zero =>
      have h : Trial s s.start := ⟨fun _ _ _ => rfl, (contDiff_one_iff_deriv.mp s.reg).1⟩
      exact ⟨_, h, s.reg, s.per, h.low⟩
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih
      exact hx.succ (by omega)
  obtain ⟨x, hx⟩ := iter (2*c.N)
  refine ⟨x, hx.per, hx.valid, fun t => ?_, hx.tracks, ((s.prelim x).mp hx.small).2.2⟩
  have e := (hx.zero t).mp (Row.ext fun r =>
    (hx.done r (by have := r.height_le; omega) t).trans (Row.zero r).symm)
  exact e ▸ (hx.diff t).hasDerivAt

lemma trial (hx : Normal g L m x) : Trial s x :=
  ⟨(s.prelim x).mpr ⟨hx.tracks, hx.valid, hx.pin⟩, fun t => (hx.deriv t).differentiableAt⟩

lemma err_zero (hx : Normal g L m x) (r : Row c) (t : ℝ) : s.err x r t = 0 := by
  rw [err, ((s.trial hx).zero t).mpr (hx.deriv t).deriv, Row.zero]

lemma unique (hx : Normal g L m x) (hy : Normal g L m y) : x = y := by
  have tx := s.trial hx
  have ty := s.trial hy
  have dy := ty.diff.sub tx.diff
  have hi (h : ℕ) (hh : 6 ≤ h) : ∀ t, High h ((y-x) t) := by
    induction h, hh using Nat.le_induction with
    | base =>
      intro t r hr
      rw [Pi.sub_apply, Row.sub, tx.small t r hr, ty.small t r hr, sub_self]
    | succ h hh ih =>
      intro t
      suffices High (h+1) ((x t).action ((y-x) t)) from
        (tx.valid t).frameUnaction_action ((y-x) t) ▸ this.unaction (tx.valid t) (by omega)
      intro r hr
      rcases lt_or_eq_of_le (show r.height ≤ h by omega) with hr|rfl
      · exact (ih t).action (tx.valid t) hh r hr
      have sol : Twist.homog (r.rate m.v) (U r x (y-x)) := by
        intro u
        have e := change tx dy r ih hh u
        rw [show x+(y-x) = y by abel, s.err_zero hy, s.err_zero hx, zero_add] at e
        rw [smul_eq_mul, sub_eq_zero.mp e.symm]
        exact (U_deriv tx dy r u).differentiableAt.hasDerivAt
      have hp : Function.Periodic (U r x (y-x)) L := by
        intro t
        rw [U, U, hx.periodic t, (hy.periodic.sub hx.periodic) t]
      exact sol.zero_real (by simpa using hp 0) s.dom.pos.ne' (rate s.good r hh) t
  symm; apply sub_eq_zero.mp
  funext t
  exact Row.ext fun r => (hi (r.height+6) (by omega) t r (by omega)).trans (Row.zero _).symm

end Setup

lemma normal (dom : FrameDomain c g L) (mark : IsMark g L m) (good : Good c m.v) (x : ℝ → Frame c) :
    Normal g L m x ↔ x = canonical c g L m := by
  obtain ⟨y, yr, yp, ye⟩ := dom.prelim mark ![1, 1, 1, 0] (by simp) (by simp) (by simp)
  let s : Setup c g L m := ⟨dom, mark, good, y, yr, yp, ye⟩
  have hx : Normal g L m (canonical c g L m) := Classical.epsilon_spec s.existence
  exact ⟨fun h => s.unique h hx, fun e => e.symm ▸ hx⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.FrameHigh
