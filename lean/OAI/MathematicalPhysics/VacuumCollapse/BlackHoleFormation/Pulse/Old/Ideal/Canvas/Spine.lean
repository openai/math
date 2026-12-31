module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas.Stream
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach

/-!
# The spine: along limit null infinity (VI §JC2)

We need control of the affine collar across the full layer, from
launch to the horizon (and a bit beyond). We can get this from
knowing the collar solution on Scri.

* `Cal.exact_state`: at y = 0 the regularized collar ODE just
  follows the generators of calibrated Scri.
* `Cal.angular`: round metric on angular directions for these
  parameters, up to scale given by M. This will also give the
  round limiting screen.
* `Cal.chart`: no-focal there.
* `tube`: local control around the segment of Scri up to
  the horizon. In particular, description of the boxed region
  in these coordinates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Calibration along the limit Scri
-/

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith
variable (a : Canvas) {p : V 4} {x : V 3} {d : ℝ}

open SmoothBranching.ADS SmoothBranching.Coord

/-- Final depth of calibration; we leave this endpoint out. -/
def limit (x) := (a.box.final x - a.box.early) / 2

/-- Depth at the horizon. -/
def D (x) := (a.box.last x - a.box.early) / 2

def retime (d) := a.box.early + 2 * d
def point (d) (x) := a.box.cut (a.retime d) x
def unit (d) (x) := a.box.scale (a.retime d) x

lemma point_dir (h : x ≠ 0) (d) : a.point d (dir x) = a.point d x := by
  unfold point Box.cut Box.rim; rw [dir_eq (rad_dir h)]

lemma D_dir (h : x ≠ 0) : a.D (dir x) = a.D x := by
  simp only [D, Box.last, Box.Runs, Box.cut, Box.rim, dir_eq (rad_dir h)]

lemma dY (hx : rad x = 1) (v) : fderiv ℝ Y x v = x ⬝ᵥ v := by
  unfold Y
  rw [fderiv_sub_const, fderiv_rad (unit_ne hx), dir_eq hx]

lemma point₀ (hx : rad x = 1) : a.point 0 x = a.baseQ x := by
  rw [point, baseQ, y_unit hx, retime, mul_zero, add_zero, Box.cut, Evolution.flow_self,
    launch, rim_zero]; rfl

lemma unit₀ (x) : a.unit 0 x = a.R⁻¹ := by
  rw [unit, retime, mul_zero, add_zero, Box.scale, Evolution.flow_self]; rfl

/-- Depth range used along a regular generator. -/
structure Cal (d : ℝ) (x : V 3) : Prop where
  rad : rad x = 1
  lo : 0 ≤ d
  hi : d < a.limit x

variable [Box.NewsAPI]

lemma news : a.box.FoldCalibration a.n :=
  Box.NewsAPI.fold_calibration a.fold a.n_news a.n_top

lemma D_cd (hx : x ≠ 0) : ContDiffAt ℝ a.n a.D x :=
  ((a.news.last_cd hx).sub contDiffAt_const).div_const _

lemma limit_cd (hx : x ≠ 0) : ContDiffAt ℝ a.n a.limit x :=
  ((a.news.final_cd hx).sub contDiffAt_const).div_const _

lemma D_pos (hx : x ≠ 0) : 0 < a.D x :=
  half_pos (sub_pos.mpr (a.news.last_between hx).1)

lemma D_lt (hx : x ≠ 0) : a.D x < a.limit x := by
  unfold D limit
  rarith [(a.news.last_between hx).2]

lemma boxRuns (hx : x ≠ 0) : a.box.Runs (a.retime d) x ↔ d ∈ Icc 0 (a.limit x) := by
  rw [a.news.runs_iff hx, retime, limit]
  constructor <;> rintro ⟨h, g⟩ <;> constructor <;> rarith [h, g]

lemma pre (hx : x ≠ 0) (h : a.box.Runs (a.retime d) x) :
    (a.wall (a.point d x) < 0 ↔ d < a.D x) ∧ (a.wall (a.point d x) = 0 ↔ d = a.D x) := by
  rw [wall, sub_neg, sub_eq_zero, eq_comm (a := a.box.a), point, a.news.pre_iff hx h,
    a.news.last_iff hx h, D, retime]
  constructor <;> constructor <;> intro g <;> rarith [g]

lemma prebox (hx : x ≠ 0) (h : a.box.Runs (a.retime d) x) :
    a.point d x ∈ a.boxed ↔ d ≤ a.D x := by
  have hm : a.point d x ∈ a.box.K := h.2.2 _ ⟨h.1, le_rfl⟩
  rw [boxed, mem_ofPred, and_iff_right hm, le_iff_lt_or_eq, (a.pre hx h).1, (a.pre hx h).2,
    ← le_iff_lt_or_eq]

lemma cover (hp : p ∈ a.boxed) (ho : a.c.Ω p = 0) :
    ∃ x d, rad x = 1 ∧ d ∈ Icc 0 (a.D x) ∧ a.point d x = p := by
  have hv := (a.fold.shape.scri hp.1 ho).1
  have hm : fderiv ℝ a.c.Ω p ≠ 0 := by
    intro e
    rw [NP.grad_crit e, Pi.zero_apply] at hv
    exact lt_irrefl _ hv
  obtain ⟨u, x, hx, h, he⟩ := a.news.cover hp.1 ho hm
  have : ∃ d, a.retime d = u := ⟨(u - a.box.early) / 2, by rw [retime]; ring⟩
  obtain ⟨d, rfl⟩ := this
  change a.point d x = p at he
  refine ⟨dir x, d, rad_dir hx, ?_, (a.point_dir hx _).trans he⟩
  rw [a.D_dir hx]
  exact ⟨((a.boxRuns hx).mp h).1, (a.prebox hx h).mp (he.symm ▸ hp)⟩

namespace Cal
variable {a : Canvas} (h : a.Cal d x)
include h

omit [Box.NewsAPI] in
lemma ne : x ≠ 0 := unit_ne h.rad

lemma boxRuns : a.box.Runs (a.retime d) x := (a.boxRuns h.ne).mpr ⟨h.lo, h.hi.le⟩

lemma mem : a.point d x ∈ a.box.K := h.boxRuns.2.2 _ ⟨h.boxRuns.1, le_rfl⟩

lemma field : a.Field (a.point d x) := a.field h.mem

lemma zero : a.c.Ω (a.point d x) = 0 := (a.news.onScri h.ne h.boxRuns).1

lemma pos : 0 < a.unit d x := (a.news.onScri h.ne h.boxRuns).2.2

lemma out : 0 < a.J (a.point d x) 0 := (a.fold.shape.scri h.mem h.zero).1

lemma unique {d' x'} (h' : a.Cal d' x') (e : a.point d x = a.point d' x') :
    d = d' ∧ x = x' := by
  obtain ⟨g, b⟩ := a.news.unique h.ne h.boxRuns h'.ne h'.boxRuns e
  rw [dir_eq h.rad, dir_eq h'.rad] at b
  unfold retime at g
  exact ⟨by rarith [g], b⟩

lemma ode [CurvatureAPI] :
    HasDerivAt (fun t => a.point t x) ((2 / a.unit d x) • a.J (a.point d x)) d ∧
    HasDerivAt (fun t => a.unit t x) (-2 * a.s (a.point d x)) d := by
  have hr : HasDerivAt a.retime 2 d :=
    ((hasDerivAt_id' d |>.const_mul 2).const_add _).congr_deriv (mul_one _)
  have hg : a.box.gen.Good := odeC_good _
  unfold Box.gen odeC at hg
  have v : HasDerivAt (a.box.gen.flow a.box.early (a.box.rim x))
      ((a.unit d x)⁻¹ • a.J (a.point d x), -a.s (a.point d x)) (a.retime d) := by
    have tr : ((a.c.g (a.point d x))⁻¹ * a.hes (a.point d x)).trace / 4 =
        a.s (a.point d x) := by
      rw [h.field.hes_eq, h.zero, zero_smul, sub_zero, Matrix.mul_smul,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.field.met.det_ne),
        Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
      norm_num
    rw [← tr, ← neg_div]
    exact hg.hasDerivAt h.boxRuns.2.1
  have h' := (v.scomp d hr).congr_deriv
    (show (2 : ℝ) • _ = ((2 / a.unit d x) • a.J (a.point d x), -2 * a.s (a.point d x)) by
      rw [Prod.smul_mk, smul_smul, smul_eq_mul, mul_neg, neg_mul, div_eq_mul_inv])
  exact ⟨h'.fst, h'.snd⟩

variable [Static.API] [CurvatureAPI] [BianchiAPI]

/-- Along a calibrated generator put α = 2 / unit, q = point.
This gives a diagonal solution, with exactly the stationary launch
data, hence must be the collar solution. -/
lemma exact_state : a.Runs (tx d x) ∧
    a.Q (tx d x) = a.point d x ∧
    a.vel (tx d x) = (2 / a.unit d x) • a.J (a.point d x) ∧
    a.M (tx d x) = a.unit d x := by
  have e : rate x = 2 := by simp [rate, y_unit h.rad]
  rw [← e]
  refine a.diagonal (a.unit_launch h.rad) (fun t => a.point t x) (fun t => a.unit t x)
    (a.point₀ h.rad) (a.unit₀ x) ?_
  rw [e, uIcc_of_le h.lo]
  intro t ht
  have b : a.Cal t x := ⟨h.rad, ht.1, ht.2.trans_lt h.hi⟩
  exact ⟨b.field, b.pos, by intro; rw [b.zero, zero_mul], b.ode.1, b.ode.2⟩

lemma runs : a.Runs (tx d x) := h.exact_state.1

lemma Q_eq : a.Q (tx d x) = a.point d x := h.exact_state.2.1

lemma vel_eq : a.vel (tx d x) = (2 / a.unit d x) • a.J (a.point d x) := h.exact_state.2.2.1

lemma vel_pos : 0 < a.vel (tx d x) 0 := by
  rw [h.vel_eq]
  exact mul_pos (div_pos (by norm_num) h.pos) h.out

lemma M_eq : a.M (tx d x) = a.unit d x := h.exact_state.2.2.2

/-!
## The affine collar is a chart at Scri

No-focal here follows directly from the round metric relation
on calibrated cuts. Indeed the cross pairing gives a nonzero
multiple of dy; a kernel vector must be tangent to y = 0. The
positive metric on angular directions forces its angular part
to vanish as well. Then use that the generator velocity doesn't
vanish.
-/

omit [Static.API] [CurvatureAPI] [BianchiAPI] in
lemma near_dir : ∀ᶠ z in 𝓝 x, z ≠ 0 ∧ a.Cal d (dir z) := by
  have g : Tendsto dir (𝓝 x) (𝓝 x) := by
    have dg := (contDiffAt_dir (k := a.n) h.ne).continuousAt
    rwa [ContinuousAt, dir_eq h.rad] at dg
  filter_upwards [eventually_ne_nhds h.ne, g.eventually
    ((a.limit_cd h.ne).continuousAt.eventually (lt_mem_nhds h.hi))] with z hz hlt
  exact ⟨hz, rad_dir hz, h.lo, hlt⟩

lemma tang {v : V 3} (hv : x ⬝ᵥ v = 0) :
    fderiv ℝ a.Q (tx d x) (tx 0 v) =
    fderiv ℝ (a.point d) x v := by
  have e : (a.Q ∘ tx d) ∘ dir =ᶠ[𝓝 x] a.point d := by
    filter_upwards [h.near_dir] with z hz
    exact hz.2.Q_eq.trans (a.point_dir hz.1 d)

  have t : DifferentiableAt ℝ (tx d) x := (differentiableAt_const d).tx differentiableAt_id
  have q : DifferentiableAt ℝ (a.Q ∘ tx d) (dir x) := by
    rw [dir_eq h.rad]; exact h.runs.dQ.comp x t
  rw [← e.fderiv_eq, fderiv_comp x q (differentiableAt_dir h.ne),
    ContinuousLinearMap.comp_apply, fderiv_dir h.ne, h.rad, dir_eq h.rad, hv, zero_smul,
    sub_zero, inv_one, one_smul, fderiv_comp x h.runs.dQ t, ContinuousLinearMap.comp_apply,
    ← jacmat_mulVec (tx d), jacmat_tx_mulVec]

lemma angular {v w} (hv : x ⬝ᵥ v = 0) (hw : x ⬝ᵥ w = 0) :
    a.M (tx d x) ^ 2 * bil (a.c.g (a.Q (tx d x)))
      (fderiv ℝ a.Q (tx d x) (tx 0 v))
      (fderiv ℝ a.Q (tx d x) (tx 0 w)) = v ⬝ᵥ w := by
  have r : a.unit d x ^ 2 • pullback (a.point d) a.c.g x = _ := a.news.round h.rad h.boxRuns
  rw [h.M_eq, h.Q_eq, h.tang hv, h.tang hw, ← Ideal.bil_pull, ← smul_bil, r,
    sub_bil, bil_one, bil_vecMulVec, hv, zero_mul, sub_zero]

lemma kernel {t v} (he : fderiv ℝ a.Q (tx d x) (tx t v) = 0) :
    tx t v = 0 := by
  have c := h.runs.cross (tx t v)
  rw [he, bil_zero_right, sp_tx, sp_tx, dY h.rad, mul_zero] at c
  have r := (a.unit_launch h.rad).rate_pos
  have hv := (mul_eq_zero.mp c.symm).resolve_left r.ne'
  have e : tx t v = tx 0 v + t • Pi.single 0 1 := by
    rw [← tx_single_zero, ← tx_smul, ← tx_add]; simp
  rw [e, map_add, map_smul, ← pd, h.runs.pdQ, ← eq_neg_iff_add_eq_zero] at he
  have r := h.angular hv hv
  rw [he, bil_neg_left, bil_neg_right, bil_smul_smul, h.runs.null, mul_zero,
    neg_zero, neg_zero, mul_zero] at r
  obtain rfl := dotProduct_self_eq_zero.mp r.symm
  have z : tx 0 0 = (0 : V 4) := tx_sp 0
  rw [z, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at he
  have ht := he.resolve_right (fun e => (ne_of_gt h.vel_pos) (congrFun e 0))
  rw [ht, z]

lemma chart : Chart a.n a.Q (tx d x) := by
  refine ⟨a.n_one, h.runs.near.mono fun _ h => h.cd, fun e => ?_⟩
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  rw [jacmat_mulVec, ← tx_sp v] at hk
  exact hv ((tx_sp v).symm.trans (h.kernel hk))

end Cal

/-!
## Coordinates on the limit Scri, up to the wall
-/

def spine := {p : V 4 | rad (sp p) = 1 ∧ p 0 ∈ Icc 0 (a.D (sp p))}

omit [Box.NewsAPI] in
lemma spine_tx : tx d x ∈ a.spine ↔ rad x = 1 ∧ d ∈ Icc 0 (a.D x) := by
  rw [spine, mem_ofPred, sp_tx, tx_zero]

abbrev endpt (x) := tx (a.D x) x

lemma spine_cal (hp : p ∈ a.spine) : a.Cal (p 0) (sp p) :=
  ⟨hp.1, hp.2.1, hp.2.2.trans_lt (a.D_lt (unit_ne hp.1))⟩

lemma spine_end (hx : rad x = 1) : a.endpt x ∈ a.spine :=
  a.spine_tx.mpr ⟨hx, (a.D_pos (unit_ne hx)).le, le_rfl⟩

lemma spine_compact : IsCompact a.spine := by
  let sweep (z : ℝ × V 3) := tx (z.1 * a.D z.2) z.2
  have e : a.spine = sweep '' (Icc 0 1 ×ˢ {x | rad x = 1}) := by
    ext p
    constructor
    · rintro ⟨hx, hl, hr⟩
      have h := a.D_pos (unit_ne hx)
      refine ⟨(p 0 / a.D (sp p), sp p), ⟨⟨div_nonneg hl h.le, (div_le_one h).mpr hr⟩, hx⟩, ?_⟩
      dsimp only [sweep]
      rw [div_mul_cancel₀ _ h.ne', tx_sp]
    · rintro ⟨⟨y, x⟩, ⟨hy, hx⟩, rfl⟩
      have h := (a.D_pos (unit_ne hx)).le
      exact a.spine_tx.mpr ⟨hx, mul_nonneg hy.1 h, mul_le_of_le_one_left h hy.2⟩
  rw [e]
  refine (isCompact_Icc.prod (isCompact_rad_eq 1)).image_of_continuousOn ?_
  intro z hz
  have b := (a.D_cd (unit_ne hz.2)).continuousAt
  exact ((continuousAt_id.fst.mul (b.comp (f := Prod.snd) continuousAt_id.snd)).tx
    continuousAt_id.snd).continuousWithinAt

variable [Static.API] [CurvatureAPI] [BianchiAPI]

lemma Q_spine (hp : p ∈ a.spine) : a.Q p = a.point (p 0) (sp p) := by
  rw [← (a.spine_cal hp).Q_eq, tx_sp]

lemma spine_runs (hp : p ∈ a.spine) : a.Runs p := by
  simpa using (a.spine_cal hp).runs

lemma spine_chart (hp : p ∈ a.spine) : Chart a.n a.Q p := by
  simpa using (a.spine_cal hp).chart

lemma spine_inj : InjOn a.Q a.spine := by
  intro p hp q hq e
  rw [a.Q_spine hp, a.Q_spine hq] at e
  obtain ⟨h, h'⟩ := (a.spine_cal hp).unique (a.spine_cal hq) e
  rw [← tx_sp p, h, h', tx_sp]

lemma spine_mem (hp : p ∈ a.spine) : a.Q p ∈ a.boxed := by
  have b := a.spine_cal hp
  rw [a.Q_spine hp, a.prebox b.ne b.boxRuns]
  exact hp.2.2

lemma spine_zero (hp : p ∈ a.spine) : a.c.Ω (a.Q p) = 0 := by
  rw [a.Q_spine hp, (a.spine_cal hp).zero]

lemma spine_cover (hp : p ∈ a.boxed) (ho : a.c.Ω p = 0) : p ∈ a.Q '' a.spine := by
  obtain ⟨x, d, hx, hd, rfl⟩ := a.cover hp ho
  have h := a.spine_tx.mpr ⟨hx, hd⟩
  exact ⟨_, h, by rw [a.Q_spine h, sp_tx, tx_zero]⟩

lemma spine_vel (hp : p ∈ a.spine) : 0 < a.vel p 0 := by simpa using (a.spine_cal hp).vel_pos

lemma spine_time_pos (hp : p ∈ a.spine) (hd : 0 < p 0) : 0 < a.Q p 0 := by
  have m {d} (h : d ∈ Icc 0 (p 0)) : tx d (sp p) ∈ a.spine :=
    a.spine_tx.mpr ⟨hp.1, h.1, h.2.trans hp.2.2⟩
  have dh {d} (h : d ∈ Icc 0 (p 0)) :
      HasDerivAt (fun t => a.Q (tx t (sp p)) 0) (a.vel (tx d (sp p)) 0) d :=
    (hasDerivAt_pi.mp (a.spine_runs (m h)).Q') 0
  have mono : StrictMonoOn (fun t => a.Q (tx t (sp p)) 0) (Icc 0 (p 0)) :=
    mono_deriv (convex_Icc _ _) fun _ h => ⟨_, dh h, a.spine_vel (m h)⟩
  simpa using mono (left_mem_Icc.mpr hd.le) (right_mem_Icc.mpr hd.le) hd

lemma time_sign (hp : p ∈ a.spine) :
    ∀ᶠ q in 𝓝 p, SameSign (a.Q q 0) (q 0) := by
  have r := a.spine_runs hp
  have c := contDiffAt_pi.mp (r.cd.of_le a.n_one) 0
  rcases hp.2.1.eq_or_lt with h | h
  · have e : tx 0 (sp p) = p := by rw [h, tx_sp]
    have tv : 0 < pd 0 (fun q => a.Q q 0) p := by
      rw [pd, fderiv_apply r.dQ]
      change 0 < pd 0 a.Q p 0
      rw [r.pdQ]
      exact a.spine_vel hp
    have t := transverse (g := fun _ => 0) (x := sp p) continuousAt_const
      (e.symm ▸ c) (e.symm ▸ tv) (Eventually.of_forall fun _ => by simp)
    simpa only [e, sub_zero] using t
  filter_upwards [c.continuousAt.eventually (lt_mem_nhds (a.spine_time_pos hp h)),
    (continuous_apply _).continuousAt.eventually (lt_mem_nhds h)] using fun _ => SameSign.of_pos

/-! ### Transversality at the limiting edge -/

def hit (p) := a.h (a.Q p)

lemma spine_hit (hp : p ∈ a.spine) :
    a.hit p = 0 ↔ p 0 = a.D (sp p) := by
  have b := a.spine_cal hp
  rw [hit, (a.h_box (a.spine_mem hp)).eq_of_nhds, a.Q_spine hp]
  exact (a.pre b.ne b.boxRuns).2

lemma hit_neg (hp : p ∈ a.spine) (hd : p 0 < a.D (sp p)) :
    ∀ᶠ q in 𝓝 p, a.hit q < 0 := by
  have h := a.label (Or.inl (a.spine_mem hp))
  have lt := h.1.lt_of_ne fun he => hd.ne ((a.spine_hit hp).mp he)
  exact (a.spine_runs hp).cd.continuousAt.eventually (h.2.1 lt)

lemma hit_end (hx : rad x = 1) : a.hit (a.endpt x) = 0 :=
  (a.spine_hit (a.spine_end hx)).mpr (by rw [endpt, sp_tx, tx_zero])

lemma transverse_at (hp : p ∈ a.spine) (he : a.hit p = 0) :
    ContDiffAt ℝ a.n a.hit p ∧ 0 < pd 0 a.hit p := by
  have r := a.spine_runs hp
  have m := a.spine_mem hp
  have c := a.spine_cal hp
  have e := a.h_box m
  obtain ⟨hw, op⟩ := a.optical m (e.eq_of_nhds.symm.trans he)
  have cd := op.self_of_nhds.1.of_le a.nj
  have ch := (contDiffAt_const.sub cd).congr_of_eventuallyEq e
  refine ⟨ch.comp p r.cd, ?_⟩
  have v := c.vel_eq
  rw [tx_sp, ← a.Q_spine hp] at v
  have hn := (a.fold.shape.transverse m.1 hw (a.spine_zero hp)).2
  change bil (a.c.g (a.Q p)) (a.J (a.Q p)) (gradUp _ _ _) < 0 at hn
  rw [gradUp, bil_raise_right r.field.met.det_ne] at hn
  change 0 < pd 0 (a.h ∘ a.Q) p
  rw [pd_comp (ch.differentiableAt a.nz) r.dQ, r.pdQ, v, map_smul, smul_eq_mul, e.fderiv_eq]
  refine mul_pos (div_pos (by norm_num) c.pos) ?_
  unfold wall
  rw [fderiv_const_sub, neg_apply, neg_pos, d_dot]
  exact hn

/-!
## Tube around the limit Scri

In particular an inverse, and a function for the wall depth.
-/

def decode : V 4 → V 4 :=
  Classical.epsilon fun f => ∀ p ∈ a.spine, f ∘ a.Q =ᶠ[𝓝 p] id

structure Root (f : V 3 → ℝ) (x : V 3) : Prop where
  cd : ContDiffAt ℝ a.n f x
  eq : f x = a.D x
  hit : ∀ᶠ z in 𝓝 x, a.hit (tx (f z) z) = 0

def root : V 3 → ℝ := Classical.epsilon fun f => ∀ x, rad x = 1 → a.Root f x

/-- Near y = 0 we get a regular graph d = root x of hit = 0,
i.e. the Cauchy horizon, extending the limit depth D. -/
lemma rooted (hx : rad x = 1) : a.Root a.root x := by
  let S := {x : V 3 | rad x = 1}
  let K := a.endpt '' S
  have hk : IsCompact K :=
    (isCompact_rad_eq 1).image_of_continuousOn fun x hx =>
      ((a.D_cd (unit_ne hx)).continuousAt.tx continuousAt_id).continuousWithinAt
  let f p := tx (a.hit p) (sp p)
  have e (x) (hx : rad x = 1) : f (a.endpt x) = tx 0 x := by
    unfold f
    rw [a.hit_end hx, endpt, sp_tx]
  have inj : InjOn f K := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    rw [e x hx, e y hy] at he
    exact congrArg a.endpt (by simpa using congrArg sp he)
  have c : ∀ p ∈ K, Chart a.n f p := by
    rintro p ⟨x, hx, rfl⟩
    have ht := a.transverse_at (a.spine_end hx) (a.hit_end hx)
    exact Chart.tri a.n_one (ht.1.eventually a.n_ne) ht.2.ne'
  obtain ⟨g, hg⟩ := Chart.cover hk inj c
  suffices ∃ v, ∀ x, rad x = 1 → a.Root v x from Classical.epsilon_spec this x hx
  refine ⟨fun x => g (tx 0 x) 0, fun z hz => ?_⟩
  have hz' : a.endpt z ∈ K := ⟨z, hz, rfl⟩
  have ht := c _ hz'
  have hl := hg _ hz'
  have he := hl.eq_of_nhds
  have hs := ht.cd_inverse hl
  have hr := ht.right hl
  rw [Function.comp_apply, id_eq] at he
  rw [e z hz] at he hs hr
  have cd : ContDiffAt ℝ a.n (tx 0) z := contDiffAt_const.tx contDiffAt_id
  refine ⟨contDiffAt_pi.mp (hs.comp z cd) _, by rw [he, endpt, tx_zero], ?_⟩
  filter_upwards [cd.continuousAt.eventually hr] with y hy
  change tx (a.hit (g (tx 0 y))) (sp (g (tx 0 y))) = tx 0 y at hy
  have m : tx (g (tx 0 y) 0) y = g (tx 0 y) := by
    have b := congrArg sp hy
    rw [sp_tx, sp_tx] at b
    exact (congrArg (tx _) b.symm).trans (tx_sp _)
  rw [m]
  exact congrFun hy 0

lemma hit_sign (hp : p ∈ a.spine) :
    ∀ᶠ q in 𝓝 p, SameSign (a.hit q) (q 0 - a.root (sp q)) := by
  have h := a.rooted hp.1
  rcases hp.2.2.eq_or_lt with e | e
  · have ht := a.transverse_at hp ((a.spine_hit hp).mpr e)
    have b : tx (a.root (sp p)) (sp p) = p := by rw [h.eq, ← e, tx_sp]
    rw [← b]
    exact transverse h.cd.continuousAt (b.symm ▸ ht.1.of_le a.n_one) (b.symm ▸ ht.2) h.hit
  · have hc : ContinuousAt (fun q : V 4 => q 0 - a.root (sp q)) p :=
      (continuous_apply _).continuousAt.sub (h.cd.continuousAt.comp continuous_sp.continuousAt)
    have hn : p 0 - a.root (sp p) < 0 := by rw [h.eq]; exact sub_neg.mpr e
    filter_upwards [a.hit_neg hp e, hc.eventually (gt_mem_nhds hn)]
    exact fun _ => SameSign.of_neg

lemma root_pos (hx : rad x = 1) : 0 < a.root x := by
  rw [(a.rooted hx).eq]; exact a.D_pos (unit_ne hx)

lemma decode_left (hp : p ∈ a.spine) : a.decode ∘ a.Q =ᶠ[𝓝 p] id :=
  Classical.epsilon_spec
    (Chart.cover a.spine_compact a.spine_inj fun _ => a.spine_chart) p hp

lemma decode_chart (hp : p ∈ a.spine) : Chart a.n a.decode (a.Q p) :=
  (a.spine_chart hp).inverse (a.decode_left hp)

/-- Local tube facts, to hold on a neighborhood of the spine. -/
structure Tube (p : V 4) : Prop where
  runs : a.Runs p
  chart : Chart a.n a.Q p
  decode : a.decode (a.Q p) = p
  time : SameSign (a.Q p 0) (p 0)
  hit : SameSign (a.hit p) (p 0 - a.root (sp p))
  inc : a.hit p = 0 → 0 < pd 0 a.hit p
  boxed : a.Q p ∈ a.boxed ↔ 0 ≤ Y (sp p) ∧ p 0 ∈ Icc 0 (a.root (sp p))
  g : a.u.g (a.Q p) = a.c.g (a.Q p)
  Ω : a.u.Ω (a.Q p) = a.c.Ω (a.Q p)

lemma tube (hp : p ∈ a.spine) : ∀ᶠ q in 𝓝 p, a.Tube q := by
  have c := a.spine_chart hp
  have m := a.spine_mem hp
  have inc : ∀ᶠ q in 𝓝 p, a.hit q = 0 → 0 < pd 0 a.hit q := by
    rcases hp.2.2.eq_or_lt with he | he
    · have h := a.transverse_at hp ((a.spine_hit hp).mpr he)
      have hc := (h.1.pd (m := a.k) 0 le_rfl).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds h.2)] using fun _ h _ => h
    · filter_upwards [a.hit_neg hp he] using fun _ h e => (h.ne e).elim
  filter_upwards [inc, (a.spine_runs hp).near, c.ev, a.decode_left hp,
    a.time_sign hp, a.hit_sign hp, c.cont.eventually (a.boxed_local m),
    c.cont.eventually (a.span.seam m).g, c.cont.eventually (a.span.seam m).Ω,
    c.cont.eventually (a.h_box m)]
    with q hi r cq hd ht hh b g Ω he
  refine ⟨r, cq, hd, ht, hh, hi, ?_, g, Ω⟩
  rw [b, ← r.scale, mul_nonneg_iff_of_pos_left r.pos, ht.nonneg, ← he,
      ← hit, hh.nonpos, sub_nonpos]
  exact and_left_comm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Ideal.Canvas
