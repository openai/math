module

import OAI.Analysis.NormEstimates.Triangle
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Purify.Executive.Margins
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.FrozenKernel
public import OAI.Analysis.Calculus.JetBounds.Basic
import OAI.Analysis.VectorCalculus.Pullback
import OAI.Analysis.Calculus.JetBounds.VectorCalculus
import OAI.Analysis.Calculus.JetBounds.Integral
import OAI.Analysis.Calculus.JetBounds.Interpolation
import OAI.Analysis.Calculus.JetBounds.Taylor


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LayerGeneration.Purify.Edges

open Executive Brush
open Set Metric _root_.MeasureTheory Filter
open scoped FastVector ContDiff Topology

/-! ## Frozen transcript read-out

Used here and also at loading.
-/

@[expose] public section

variable {p : TierBudgets} {d : Port}

variable {X x y : R3} {a b : ℝ}

lemma hpos (hd : d.OK p) : 0 < d.h := by payfund [hd.cell.2]

/-- Budget a small cell-label shift with a physical-height margin of one. -/
lemma shift (hd : d.OK p) (hx : d.h * ‖x‖ ≤ a)
    (hy : dist y x ≤ p.V ^ (0.656 : ℝ)) (hab : a + 1 ≤ b) :
    d.h * ‖y‖ ≤ b := by
  calc
    _ ≤ d.h * (‖x‖ + dist y x) := by
      gcongr
      · exact (hpos hd).le
      · rw [dist_comm]; exact norm_le_insert x y
    _ ≤ _ := by
      rw [mul_add]; exact (add_le_add hx (by payfund [hd.cell.1, hy])).trans hab

lemma room {g : Log} (hd : d.OK p) (hx : d.h * ‖x‖ ≤ a)
    (hg : hall p d ⊆ g.tape.dom) (hab : a + 1 ≤ p.tierBudget 39000) :
    g.tape.Room x :=
  fun _ hy => hg (shift hd hx ((mem_ball.mp hy).le.trans (by payfund [])) hab)

lemma plus {r R : ℝ} (hx : x ∈ closedBall X a) (hy : y ∈ closedBall x r)
    (h : r + a ≤ R) : y ∈ closedBall X R :=
  (dist_triangle y x X).trans ((add_le_add hy hx).trans h)

/-- Frozen PM kernel over the full tape. -/
abbrev G (g : Log) (X : R3) := g.fog X g.tape.a g.tape.b

/-- PM read-out: freeze at one center X; precision on all offsets. -/
structure Freeze (g : Log) (p : TierBudgets) (o : Op) (l : Bool) (X : R3) : Prop where
  rep : g.tape.Report p o l g.fog
  hx : g.tape.Room X
  no : o.amp = false

lemma mist_le : p.mist ≤ 1 := by payfund []

namespace Freeze
variable {g : Log} {o : Op} {l : Bool} (h : Freeze g p o l X)
include h

lemma wash : Wash (G g X) (o.radius p) 1 :=
  (h.rep.kernel h.hx h.rep.right h.rep.left).1

lemma mass : ∫ w, G g X w = 1 :=
  (h.rep.kernel h.hx h.rep.right h.rep.left).2

lemma cts (j) : ContinuousOn (g.start.get j) (ball X 200) :=
  (h.rep.spatial h.rep.left j).continuousOn.mono h.hx

/-- At centers within a bounded field of view, the frozen wash carries each field
through the tape with tiny absolute error. -/
lemma estimate (j) (hx : x ∈ closedBall X 100) :
    ‖g.stop.get j x - act (G g X) (g.start.get j) x‖ ≤ p.E ^ (-19 : ℝ) := by
  refine (h.rep.coarse h.hx h.rep.right j ⟨hx, by simp [h.no]⟩).trans ?_
  simp [Op.fee, h.no]

end Freeze

lemma mist_ball (hx : x ∈ closedBall X 100) : ball x p.mist ⊆ ball X 200 := by
  intro y hy
  exact mem_ball.mpr <| (mem_closedBall.mp (plus (R := 101) hx
    (ball_subset_closedBall hy) (by linarith [mist_le (p := p)]))).trans_lt (by norm_num)

namespace Freeze
variable {g : Log} {l : Bool} (h : Freeze g p .scrub l X)
include h

lemma fine : Fine p (G g X) := (h.rep.scrub rfl h.hx).2

lemma near {u : R3 → R3} (ha : 0 ≤ a)
    (hu : ContinuousOn u (ball x p.mist)) (hb : ∀ y ∈ ball x p.mist, ‖u y‖ ≤ a) :
    ‖act (G g X) u x - p.scrub u x‖ ≤ p.T ^ (-0.9 : ℝ) * a := by
  unfold TierBudgets.scrub
  rw [← h.wash.sub_act p.scrub_wash hu]
  exact (h.rep.scrub rfl h.hx).1.norm_act ha hb

/-- Gauge the final vortex via washing only the impulse. -/
lemma vortex (hx : x ∈ closedBall X 100) :
    ‖g.stop.W x - curl (act (G g X) g.start.m) x‖ ≤ p.E ^ (-19 : ℝ) := by
  have hb := (mist_ball (p := p) hx).trans h.hx
  rw [h.wash.curl_act (f := g.start.m)
      (((h.rep.spatial h.rep.left false).mono hb).of_le (by decide)),
    h.wash.act_congr ((h.rep.curl_eq h.rep.left).mono hb)]
  exact h.estimate true hx

end Freeze

variable {E : Type*} [NormedAddCommGroup E]

lemma lip [NormedSpace ℝ E] {f : R3 → E} {σ} (h : JetBoundOn 1 σ 1 f univ a) (x y) :
    ‖f x - f y‖ ≤ a * ‖x - y‖ :=
  h.norm_sub_le_unit le_rfl convex_univ trivial trivial

end

/-! ## Straight port arc -/

section

variable {p : TierBudgets} {d : Port}

variable {x y : R3}

/-- Straight leg of the port, sending a port chart center `X` to Cartesian center `Y`. -/
def Arc (X Y x : R3) := Y + bar (x - X)

/-- Impulse pullback as a 1-form. -/
def viaArc (X Y : R3) (f : R3 → R3) (x : R3) := transp bar (f (Arc X Y x))

lemma bar_det : bar.det = 1 := by
  simpa [bar] using det_add_col (1 : Mat 3 3) 2 (unitVec 1) 1

lemma bar_inv_apply (x) : bar.inverse x = x - x 2 • unitVec 1 := by
  have e : x = bar (x - x 2 • unitVec 1) := by simp [bar_apply]
  calc
    _ = _ := congrArg bar.inverse e
    _ = _ := congrArg (· (x - x 2 • unitVec 1)) (mat_inverse_mul (by simp [bar_det] : bar.det ≠ 0))

lemma horizontal {i} (hi : i ≠ 2) : bar (unitVec i) = unitVec i := by
  simp [bar_apply, Ne.symm hi]

lemma barT_norm : ‖transp bar‖ ≤ 2 := by simpa using bar_norm

lemma bar_inv_norm : ‖bar.inverse‖ ≤ 2 := by
  refine bar.inverse.opNorm_le_bound (by norm_num) fun x => ?_
  rw [bar_inv_apply, two_mul]
  refine norm_sub_le_of_le le_rfl ?_
  simpa [norm_smul] using PiLp.norm_apply_le x 2

variable (X Y : R3)

@[simp] lemma arc_center : Arc X Y X = Y := by simp [Arc]

lemma arc_close (hx : x ∈ closedBall X 16) : Arc X Y x ∈ closedBall Y 50 := by
  rw [mem_closedBall, dist_eq_norm, Arc, add_sub_cancel_left]
  exact (bar.le_opNorm _).trans ((mul_le_mul bar_norm (show ‖x - X‖ ≤ 16 from hx) (norm_nonneg _)
    (by norm_num)).trans (by norm_num))

lemma arc_deriv (x) : HasFDerivAt (Arc X Y) bar x :=
  (bar.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const X)).const_add Y

lemma arc_jac (x) : jacobian (Arc X Y) x = bar := by
  rw [jacobian_eq_fderiv, (arc_deriv ..).fderiv]

variable {f : R3 → R3}

lemma curl_arc (hf : DifferentiableAt ℝ f (Arc X Y x)) :
    curl (viaArc X Y f) x = bar.inverse (curl f (Arc X Y x)) := by
  have h : ContDiffAt ℝ 2 (Arc X Y) x := by unfold Arc; fun_prop
  have e : viaArc X Y f = pullOne (Arc X Y) f := by
    funext z; simp [viaArc, pullOne, arc_jac]
  rw [e, curl_pullOne h hf, pullTwo_of_det_one (by rw [arc_jac, bar_det])]
  simp [pullVec, arc_jac]

lemma curl_arc_third (hf : DifferentiableAt ℝ f Y) :
    curl (viaArc X Y f) X 2 = curl f Y 2 := by
  rw [curl_arc X Y (by simpa), arc_center, bar_inv_apply]; simp

lemma pd_curl_arc_third (hf : ContDiff ℝ 2 f) {i} (hi : i ≠ 2) :
    partialDeriv i (curl (viaArc X Y f)) X 2 = partialDeriv i (curl f) Y 2 := by
  have hc : ContDiff ℝ 1 (curl f) := contDiff_curl hf (by decide)
  have e : curl (viaArc X Y f) = bar.inverse ∘ (curl f ∘ Arc X Y) :=
    funext fun _ => curl_arc X Y (hf.differentiable (by decide) _)
  rw [partialDeriv, e, (bar.inverse.hasFDerivAt.comp X
    ((hc.differentiable (by decide) _).hasFDerivAt.comp X (arc_deriv X Y X))).fderiv,
    arc_center, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    horizontal hi, bar_inv_apply]
  simp [partialDeriv]

lemma jet_arc (h : JetBoundAt 20 1 1 f (Arc X Y x) (p.D ^ (0.92 : ℝ))) :
    JetBoundAt 20 1 1 (viaArc X Y f) x (p.D ^ (0.91 : ℝ)) := by
  have e : Arc X Y = fun z => Y - bar X + bar z := by
    funext z; simp [Arc]; abel
  unfold viaArc
  rw [e] at h ⊢
  exact (((h.scale (show (1 : ℝ) ≤ 2 by norm_num)).pull bar (by simpa using bar_norm)).map
    (transp bar)).weaken (by payfund [barT_norm])

/-- Jet bound when averaging translations (local form). -/
lemma jet_shift {g : R3 → ℝ} {b : R3 → R3} {r a} {k : ℕ} {S : Set R3}
    (hw : Wash g r 1) (hb : Continuous b) (hs : IsOpen S) (ha : 0 ≤ a)
    (hx : ∀ w ∈ tsupport g, x + b w ∈ S)
    (hf : JetBoundOn k 1 1 f S a) :
    JetBoundAt k 1 1 (fun y => ∫ w, g w • f (y + b w)) x a := by
  obtain ⟨_, hx', hj⟩ := hw.right hb hs hx (nat_le_infty k) hf.contDiffOn
  simp_rw [fun y => Brush.cut g (fun w => f (y + b w))]
  refine ((SmoothIntegrand.integralJetAt hj hx').bound (A := fun w => |g w| * a)
    (hw.integrable.abs.mul_const a).integrableOn ?_).weaken ?_
  · filter_upwards [ae_restrict_mem hw.compact.measurableSet] with w hw
    have ht := hf _ (hx w hw)
    rw [add_comm x] at ht
    simpa only [Real.norm_eq_abs, add_comm (b w)] using ht.shift.const_smul (g w)
  · rw [integral_mul_const, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (mul_le_mul_of_nonneg_right hw.l1 ha).trans (one_mul _).le
    · intro w h; simp [image_eq_zero_of_notMem_tsupport h]

/-- Arc pull commutes with heat in `y`; the Jacobian fixes horizontal directions. -/
lemma arc_heat (p : TierBudgets) (hf : Continuous f) :
    viaArc X Y (p.heatY f) = p.heatY (viaArc X Y f) := by
  funext x
  dsimp only [viaArc, TierBudgets.heatY]
  rw [← (transp bar).integral_comp_comm]
  · have he (s : ℝ) : Arc X Y (x + s • unitVec 1) = Arc X Y x + s • unitVec 1 := by
      unfold Arc; rw [add_sub_right_comm, map_add, map_smul, horizontal (by decide), add_assoc]
    simp_rw [map_smul, p.mistY_apply, he]
  · apply p.snow_wash.integrable_smul
    exact (hf.comp (by fun_prop)).continuousOn

lemma heat_jet (p : TierBudgets) {a} (hf : JetBoundOn 20 1 1 f univ a) :
    JetBoundOn 20 1 1 (p.heatY f) univ a :=
  fun x _ => jet_shift (b := p.mistY)
    p.snow_wash (by fun_prop) isOpen_univ ((norm_nonneg _).trans (hf.everywhere x).norm_le)
    (by simp) hf

end

/-! ## Local proxy at exit -/

section

variable {p : TierBudgets} {d : Port}

variable {x y X Y : R3} {f g v : R3 → R3} {L : Log} {a : ℝ}

lemma Freeze.contract {o} (h : Freeze L p o false X)
    (hf : ContinuousOn f (ball x (o.radius p))) (hg : ContinuousOn g (ball x (o.radius p)))
    (ha : ∀ y ∈ ball x (o.radius p), ‖f y - g y‖ ≤ a) :
    ‖act (G L X) f x - act (G L X) g x‖ ≤ a := by
  have hr : 0 < o.radius p := by unfold Op.radius; split <;> payfund []
  rw [← h.wash.act_sub hf hg]
  exact (h.wash.norm_act ((norm_nonneg _).trans (ha x (mem_ball_self hr))) ha).trans (one_mul _).le

/-! ### Slide: compare the impulse through very narrow washes -/

lemma slide (hv : JetBoundOn 1 1 1 v univ (p.D ^ (0.95 : ℝ)))
    (h : Freeze L p (.shear .slide) false x)
    (hin : ∀ y ∈ ball x 1, ‖L.start.m y - v y‖ ≤ a) :
    ‖L.stop.m x - v x‖ ≤ p.E ^ (-19 : ℝ) + (a + p.E⁻¹) := by
  refine err_link (h.estimate false (mem_closedBall_self (by norm_num))) ?_
  have hu : ball x p.E⁻¹ ⊆ ball x 1 := ball_subset_ball (by payfund [])
  have e : act (G L x) (fun _ => v x) x = v x := by rw [act_const, h.mass, one_smul]
  rw [← e]
  apply h.contract ((h.cts false).mono (hu.trans (ball_subset_ball (by norm_num))))
    continuousOn_const
  intro y hy
  exact err_link (hin y (hu hy)) ((lip hv y x).trans
    (by payfund [show ‖y - x‖ ≤ p.E⁻¹ from (mem_ball.mp hy).le]))

variable {K : Set R3} {main quiet : SpectralBudget p} {s : ExitLog}

/-- Slide out and back: narrow washes nearly preserve `v`; even where label
switches are costly, `across` ensures quiet. -/
lemma slide_both (hd : d.OK p) (hs : s.Ready d K v main quiet)
    (hv : JetBoundOn 1 1 1 v univ (p.D ^ (0.95 : ℝ)))
    (hx : d.h * ‖x‖ ≤ p.tierBudget 32900) :
    ‖s.scrub.start.m x - v x‖ ≤ p.D ^ (1.85 : ℝ) := by
  rw [hs.joint]
  refine (slide (a := p.D ^ (1.86 : ℝ)) hv
    ⟨hs.back.report, room hd hx hs.back.subset (by payfund []), rfl⟩ ?_).trans (by payfund [])
  intro y hy
  have low : d.h * ‖y‖ ≤ p.tierBudget 33000 :=
    shift hd hx ((mem_ball.mp hy).le.trans (by payfund [])) (by payfund [])
  rcases hs.across y low with ⟨h, hv'⟩ | ⟨he, h, -⟩
  · have e : s.back.start.m y = s.out.stop.m y :=
      h y (mem_closedBall_self (by norm_num)) false
    rw [e]
    exact (slide hv ⟨hs.out.report, room hd low hs.out.subset (by payfund []), rfl⟩
      (fun z hz => hv' z ((mem_ball.mp hz).le.trans (by norm_num)))).trans (by payfund [])
  · rw [he, sub_zero]
    exact (h false y (mem_closedBall_self (by norm_num))).trans (by payfund [])

/-! ### Results of the last scrub -/

lemma scrub_jet {u} (hu : Fine p u)
    (hc : ContinuousOn f (ball x p.mist))
    (hf : ∀ y ∈ ball x p.mist, ‖f y‖ ≤ p.D ^ (0.94 : ℝ)) :
    JetBoundAt 20 1 1 (act u f) x (p.D ^ (0.92 : ℝ)) := by
  refine (JetBoundAt.one_of_two (((hu.smooths 20 hc hf).scale
    (a := p.tierBudget 196000) (by payfund [])).shrink (by payfund []))).weaken ?_
  have h20 : ((Nat.factorial 20 : ℕ) : ℝ) ≤ 2 ^ 64 := by
    exact_mod_cast (by decide : Nat.factorial 20 ≤ 2 ^ 64)
  payfund [h20]

/-- At a checkpoint between last Cartesian scrub and port exit:
* `f` is a local proxy for the true impulse and its curl to very high precision `ε`;
* `g` is the global, designed field; precision `δ` (medium) for the value.
Interpolation will let us compare curl-`z` and its horizontal derivatives at the end. -/
structure Compare (X : R3) (r size δ ε : ℝ) (f g : R3 → R3) (z : Pair) : Prop where
  here : JetBoundOn 20 1 1 f (closedBall X r) size
  there : JetBoundOn 20 1 1 g univ size
  error (x : R3) : x ∈ closedBall X r → ‖f x - g x‖ ≤ δ
  m (x : R3) : x ∈ closedBall X r → ‖z.m x - f x‖ ≤ ε
  W (x : R3) : x ∈ closedBall X r → ‖z.W x - curl f x‖ ≤ ε

/-- At end of Cartesian scrub. -/
abbrev Scrubbed (p : TierBudgets) (Y : R3) :=
  Compare Y 50 (p.D ^ (0.92 : ℝ)) (p.D ^ (1.84 : ℝ)) (p.E ^ (-19 : ℝ))

/-- Choose the frozen wash output as local proxy; its derivatives are cheap
by differentiating the kernel. -/
lemma scrubbed (hv : JetBoundOn 1 1 1 v univ (p.D ^ (0.95 : ℝ)))
    (h : Freeze L p .scrub false Y)
    (hin : ∀ y ∈ ball Y 200, ‖L.start.m y - v y‖ ≤ p.D ^ (1.85 : ℝ)) :
    ∃ f, Scrubbed p Y f (p.scrub v) L.stop := by
  have sub : closedBall Y 50 ⊆ closedBall Y 100 := closedBall_subset_closedBall (by norm_num)
  have vc := hv.contDiff.continuous
  refine ⟨act (G L Y) L.start.m, ?_, ?_, ?_, fun _ hy => h.estimate false (sub hy),
    fun _ hy => h.vortex (sub hy)⟩
  · intro x hx
    apply scrub_jet h.fine ((h.cts false).mono (mist_ball (sub hx)))
    intro y hy
    exact norm_chain (hin y (mist_ball (sub hx) hy)) (hv.everywhere y).norm_le (by payfund [])
  · exact fun _ _ => scrub_jet p.scrub_fine vc.continuousOn
      (fun y _ => (hv.everywhere y).norm_le.trans (by payfund []))
  · intro x hx
    have sub := mist_ball (p := p) (sub hx)
    exact err_chain (h.contract ((h.cts false).mono sub) vc.continuousOn
      (fun y hy => hin y (sub hy)))
      (h.near (by payfund []) vc.continuousOn
        (fun y _ => (hv.everywhere y).norm_le)) (by payfund [])

/-! ### Pull the results to port coordinates -/

/-- Just after the switch to port labels. -/
abbrev PreludePort (p : TierBudgets) (X : R3) :=
  Compare X 16 (p.D ^ (0.91 : ℝ)) (2 * p.D ^ (1.84 : ℝ)) (2 * p.E ^ (-19 : ℝ))

lemma twice {L : Mat 3 3} (hL : ‖L‖ ≤ 2) (h : ‖x - y‖ ≤ a) :
    ‖L x - L y‖ ≤ 2 * a :=
  (congrArg norm (map_sub L x y).symm).trans_le
    ((L.le_opNorm _).trans (mul_le_mul hL h (norm_nonneg _) (by norm_num)))

lemma prelude {z w : Pair}
    (h : Scrubbed p Y f g w) (st : Straight z X w Y) :
    PreludePort p X (viaArc X Y f) (viaArc X Y g) z := by
  have e (x) (hx : x ∈ closedBall X 16) :
      z.m x = transp bar (w.m (Arc X Y x)) ∧ z.W x = bar.inverse (w.W (Arc X Y x)) := by
    have e := st (x - X) ((mem_closedBall.mp hx).trans (by norm_num))
    rwa [add_sub_cancel] at e
  refine ⟨fun _ hx => jet_arc _ _ (h.here _ (arc_close X Y hx)),
    fun _ _ => jet_arc _ _ (h.there.everywhere _), ?_, ?_, ?_⟩
  · exact fun _ hx => twice barT_norm (h.error _ (arc_close X Y hx))
  · intro x hx; rw [(e x hx).1]; exact twice barT_norm (h.m _ (arc_close X Y hx))
  · intro x hx
    have hh := arc_close X Y hx
    rw [(e x hx).2, curl_arc X Y ((h.here.smooth hh).differentiableAt (by decide))]
    exact twice bar_inv_norm (h.W _ hh)

/-! ### Last heat -/

lemma footprint (hx : x ∈ closedBall X 1) :
    ball x p.mist ⊆ ball X 16 := by
  intro y hy
  exact mem_ball.mpr ((dist_triangle y x X).trans_lt
    ((add_lt_add_of_lt_of_le ((mem_ball.mp hy).trans_le mist_le)
      (mem_closedBall.mp hx)).trans (by norm_num)))

lemma heat_value (h : Freeze L p .finish false X)
    (hs : PreludePort p X f g L.start) (hx : x ∈ closedBall X 1) :
    ‖act (G L X) f x - p.heatY g x‖ ≤ p.D ^ (1.83 : ℝ) := by
  have sub := (footprint (p := p) hx).trans ball_subset_closedBall
  exact err_chain (h.contract (hs.here.contDiffOn.continuousOn.mono sub)
      hs.there.contDiff.continuous.continuousOn (fun y hy => hs.error y (sub hy)))
    (h.rep.heat rfl h.hx (by payfund []) (fun _ _ _ _ =>
      hs.there.norm_sub_le_unit (by decide) convex_univ trivial trivial)) (by payfund [])

lemma project (h : Freeze L p .finish false X) (j)
    (hx : x ∈ closedBall X 1)
    (hc : ContinuousOn f (ball X 16))
    (he : ∀ y ∈ closedBall X 16, ‖L.start.get j y - f y‖ ≤ 2 * p.E ^ (-19 : ℝ)) :
    ‖L.stop.get j x - act (G L X) f x‖ ≤ p.E ^ (-12 : ℝ) := by
  have hx' := closedBall_subset_closedBall (show (1 : ℝ) ≤ 100 by norm_num) hx
  have sub := footprint (p := p) hx
  exact err_chain (h.estimate j hx') (h.contract ((h.cts j).mono (mist_ball hx')) (hc.mono sub)
    (fun y hy => he y (ball_subset_closedBall (sub hy)))) (by payfund [])

/-- After final heat, at release. -/
abbrev Resonant (p : TierBudgets) (X : R3) :=
  Compare X 1 (p.D ^ (0.91 : ℝ)) (p.D ^ (1.83 : ℝ)) (p.E ^ (-12 : ℝ))

/-- Take the proxy itself through the frozen wash for final heat. -/
lemma resonant (h : Freeze L p .finish false X)
    (hs : PreludePort p X f g L.start) :
    ∃ F, Resonant p X F (p.heatY g) L.stop := by
  have hf := hs.here.subset ball_subset_closedBall
  refine ⟨act (G L X) f, ?_, heat_jet p hs.there, fun _ => heat_value h hs,
    fun _ hx => project h false hx hf.contDiffOn.continuousOn hs.m, ?_⟩
  · exact fun _ hx => jet_shift h.wash continuous_id isOpen_ball (by payfund [])
      (fun _ hw => footprint hx (h.wash.add_mem hw)) hf
  · intro x hx
    rw [h.wash.curl_act ((hf.subset (footprint hx)).contDiffOn.of_le (by decide))]
    exact project h true hx ((hf.curl zero_lt_one).contDiffOn.continuousOn) hs.W

/-! ### Compare with final pattern -/

variable {z : Pair}

lemma curl_diff (hc : interpCost 1 ≤ p.tierBudget 0) (h : Resonant p X f g z) :
    JetBoundAt 1 1 1 (fun y => curl f y - curl g y) X (p.D ^ (1.72 : ℝ)) := by
  have hh := (h.here.sub (h.there.subset (subset_univ _))).interp
    (θ := 0.1) (i := 2) zero_lt_one h.error (by norm_num) (by norm_num) (by norm_num)
  refine ((hh.curl zero_lt_one).congr ?_).weaken ?_
  · filter_upwards [closedBall_mem_nhds X zero_lt_one] with y hy
    exact (curl_op.sub ((h.here.smooth hy).differentiableAt (by decide))
      (h.there.contDiff.differentiable (by decide) _)).symm
  · rw [show pdCost 1 1 1 = 2 by norm_num]
    payfund [hc, interpCost_pos 1]

lemma curl_pd_diff (hc : interpCost 1 ≤ p.tierBudget 0) (h : Resonant p X f g z) (i) :
    ‖partialDeriv i (curl f) X - partialDeriv i (curl g) X‖ ≤ p.D ^ (1.72 : ℝ) := by
  have hx : X ∈ closedBall X 1 := mem_closedBall_self (by norm_num)
  rw [← partialDeriv_sub _ ((h.here.curl zero_lt_one).smooth hx |>.differentiableAt (by decide))
    ((h.there.curl zero_lt_one).contDiff.differentiable (by decide) _)]
  exact ((curl_diff hc h).partialDeriv i zero_lt_one).norm_le.trans (by simp)

open VortexLayer
variable {Λ : Finset ℝ} {u : Target}

/-- Required port test at center `X`. -/
abbrev Promised (p : TierBudgets) (d : Port) (Λ : Finset ℝ) (u : Target) (z : Pair) (X : R3) :=
  ∃ F, PortTest (p.D ^ (0.8 : ℝ)) (p.E ^ (-12 : ℝ)) (p.D ^ (1.66 : ℝ))
    d Λ u z.m z.W X F

lemma third_coord {x y : R3} (h : ‖x - y‖ ≤ a) : ‖x 2 - y 2‖ ≤ a :=
  (PiLp.norm_apply_le (x - y) 2).trans h

lemma compare (hc : interpCost 1 ≤ p.tierBudget 0) (h : Resonant p X f g z)
    (hv : |curl g X 2 - signal Λ u (d.cart X)| ≤ p.D ^ 2)
    (hd : ∀ i, i ≠ 2 → |partialDeriv i (curl g) X 2 -
      partialDeriv i (signal Λ u) (d.cart X)| ≤ p.D ^ 2) :
    Promised p d Λ u z X := by
  have hf := h.here.order (show 3 ≤ 20 by decide)
  refine ⟨f, (hf.order (by decide)).weaken (by payfund []),
    (hf.curl zero_lt_one).weaken ?_, h.m, h.W, ?_, fun i hi => ?_⟩
  · rw [show pdCost 2 1 1 = 3 by norm_num]
    payfund []
  · exact err_chain (third_coord (curl_diff hc h).norm_le) hv (by payfund [])
  · exact err_chain (third_coord (curl_pd_diff hc h i)) (hd i hi) (by payfund [])

variable {M : ℝ → Amp.Packet}

/-- Put together local comparison on straight leg and horizontal signal estimate. -/
lemma straight_promise (hc : interpCost 1 ≤ p.tierBudget 0)
    (h : Freeze L p .finish false X) (hpat : FinalPattern p K Λ u M v)
    (hs : Scrubbed p (d.cart X) f (p.scrub v) z) (st : Straight L.start X z (d.cart X)) :
    Promised p d Λ u L.stop X := by
  have he := arc_heat X (d.cart X) p hs.there.contDiff.continuous
  have hj := heat_jet p hs.there
  obtain ⟨F, hr⟩ := resonant h (prelude hs st)
  rw [← he] at hr
  apply compare hc hr
  · rw [curl_arc_third X (d.cart X) (hj.contDiff.differentiable (by decide) _)]
    exact hpat.chord _
  · intro i hi
    rw [pd_curl_arc_third _ _ (hj.contDiff.of_le (by decide)) hi]
    exact hpat.chord_pd _ i

lemma silent_signal (hu : RequestOK p d K Λ u)
    (hfar : ∀ y ∈ K, 100 ≤ dist X y) :
    signal Λ u =ᶠ[𝓝 X] (fun _ => 0) := by
  have zero (k) (hk : k ∈ Λ) : u k =ᶠ[𝓝 X] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds X (show (0 : ℝ) < 100 by norm_num)] with y hy
    by_contra h
    exact (mem_ball.mp hy).not_ge (by rw [dist_comm]; exact hfar _ (hu.support k hk y h).1)

  have z : ∀ᶠ y in 𝓝 X, ∀ k ∈ Λ, u k y = 0 := (eventually_all_finset _).mpr zero
  filter_upwards [z, eventually_eventually_nhds.mpr z] with y hy hy'
  apply Finset.sum_eq_zero
  intro k hk
  split
  · subst k
    have hu : u 0 =ᶠ[𝓝 y] (fun _ => 0) := hy'.mono fun _ h => h 0 hk
    rw [partialDeriv_eq_of_eventuallyEq hu]; simp
  · rw [hy k hk]; simp

lemma silent_promise (h : Freeze L p .finish false X) (hu : RequestOK p d K Λ u)
    (hfar : ∀ y ∈ K, 100 ≤ dist (d.cart X) y)
    (ht : PairBound L.start (closedBall X 100) (p.V ^ (-200 : ℝ))) :
    Promised p d Λ u L.stop X := by
  have near (j) (x) (hx : x ∈ closedBall X 1) :
      ‖L.stop.get j x - 0‖ ≤ p.E ^ (-12 : ℝ) := by
    have h' := project h j hx (f := fun _ => 0) continuousOn_const (fun y hy => by
      rw [sub_zero]
      exact (ht j y (closedBall_subset_closedBall (by norm_num) hy)).trans (by payfund []))
    rwa [act_const, smul_zero] at h'
  have silent := silent_signal hu hfar
  refine ⟨fun _ => 0, (fun _ _ => JetBoundAt.zero.weaken (by payfund [])), ?_, near false, ?_, ?_, ?_⟩
  · rw [show curl (fun _ => (0 : R3)) = _ from curl_op.zero]
    exact fun _ _ => JetBoundAt.zero.weaken (by payfund [])
  · intro x hx
    rw [curl_op.const]
    exact near true x hx
  · rw [curl_op.const, silent.eq_of_nhds]
    simpa using (show 0 ≤ p.D ^ (1.66 : ℝ) by payfund [])

  · intro i _
    rw [show curl (fun _ => (0 : R3)) = (fun _ => 0) from curl_op.zero,
      partialDeriv_eq_of_eventuallyEq silent]
    simpa using (show 0 ≤ p.D ^ (1.66 : ℝ) by payfund [])

/-- Exit: Signal fidelity and local proxies, including dead regions. -/
theorem promise (hc : interpCost 1 ≤ p.tierBudget 0)
    (hd : d.OK p) (hu : RequestOK p d K Λ u) (hpat : FinalPattern p K Λ u M v)
    (hs : s.Ready d K v main quiet) (X) (hX : X ∈ d.inside) :
    Promised p d Λ u s.port.stop X := by
  have h : Freeze s.port p .finish false X :=
    ⟨(hs.port X hX).report, ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by payfund [])).trans (hs.port X hX).subset), rfl⟩
  rcases hs.window X hX with st | ⟨ht, hf⟩
  · have low := (hs.slices X hX X (mem_closedBall_self (by payfund []))).1
    obtain ⟨f, hf⟩ := scrubbed hpat.jet (L := s.scrub)
      ⟨hs.scrub.report, room hd low hs.scrub.subset (by payfund []), rfl⟩
      (fun _ hy => slide_both hd hs hpat.jet (shift hd low
        ((mem_ball.mp hy).le.trans (by payfund [])) (by payfund [])))
    exact straight_promise hc h hpat hf st
  · exact silent_promise h hu hf ht

end

/-! ## Spectrum at exit -/

section

variable {p : TierBudgets} {d : Port}

open VortexLayer.Spec

variable {X Y x y : R3} {w : Weight} {a b c : ℝ}

lemma axis_dist (x : R3) (t : ℝ) : dist (x + t • unitVec 0) x = |t| := by
  simp [dist_eq_norm, norm_smul]

lemma from_axis {A B : Pair} (h : From A x B y c) (t : ℝ) (ht : |t| ≤ 100)
    (hb : B.Cost w .x (y + t • unitVec 0) b) :
    A.Cost w .x (x + t • unitVec 0) (c * b) := by
  intro j
  obtain ⟨m, hm, he⟩ := h j
  refine ((hb j).map_le m hm).congr ?_
  rintro ⟨z, hz⟩
  change m (B.get j (y + t • unitVec 0 + z 0 • unitVec 0)) =
    A.get j (x + t • unitVec 0 + z 0 • unitVec 0)
  rw [add_assoc, ← add_smul, ← he _ ((abs_add_le _ _).trans
    ((add_le_add ht hz.1).trans (by norm_num))), add_smul, add_assoc]

lemma from_center {A B : Pair} (h : From A x B y c) (hb : B.Cost w .x y b) :
    A.Cost w .x x (c * b) := by
  simpa using from_axis h 0 (by norm_num) (w := w) (b := b) (by simpa)

/-- Guard quiet threshold through n operations back from X. -/
def guardX (p : TierBudgets) (X : R3) (n : ℕ) (x : R3) : Prop :=
  X 0 ≤ x 0 + n * p.V ^ (0.656 : ℝ)

lemma move {n} (he : guardX p X n x) (hy : dist y x ≤ p.V ^ (0.656 : ℝ)) :
    guardX p X (n + 1) y := by
  have h : x 0 - y 0 ≤ p.V ^ (0.656 : ℝ) :=
    (le_abs_self _).trans ((PiLp.norm_apply_le (x - y) 0).trans
      (show dist x y ≤ _ by rwa [dist_comm]))
  unfold guardX at *
  push_cast
  linarith

lemma prop {g : Log} {o : Op}
    (hg : g.tape.Report p o false g.fog)
    (sub : o.reach p x ⊆ g.tape.dom) (hw : Nice p w) (ha : Tape.priceOK p a)
    (hin : ∀ y ∈ o.reach p x, g.start.Cost w .x y a) (hb : 2 * a ≤ b) :
    g.stop.Cost w .x x b :=
  fun j => ((hg.propagate rfl (fun _ => rfl) sub hw ha hin hg.right).1 j).mono hb

lemma dist_reach {o : Op} (h : y ∈ o.reach p x) : dist y x ≤ p.V ^ (0.656 : ℝ) :=
  h.1.trans (by payfund [])

/-- Field-pair spectra uniformly priced at `w`, on the given height range and to the
right (in x) of `X` up to a buffer. Thus we can do both general and quiet estimates. -/
def Guarded (p : TierBudgets) (d : Port) (X : R3) (n : ℕ) (r : ℝ)
    (z : Pair) (w : Weight) (a : ℝ) : Prop :=
  ∀ x, d.h * ‖x‖ ≤ r → guardX p X n x → z.Cost w .x x a

/-- Standard propagation through PM stage consumes one buffer step. -/
lemma advanceGuard {n s r} {o : Op} {g : Log}
    (hd : d.OK p) (hg : g.Good p o (hall p d))
    (hw : Nice p w) (ha : Tape.priceOK p a)
    (hin : Guarded p d X (n + 1) r g.start w a)
    (hs : s + 1 ≤ r) (hr : r ≤ p.tierBudget 39000) :
    Guarded p d X n s g.stop w (2 * a) := by
  intro x hx he
  exact prop hg.report
    (fun _ hy => hg.subset (shift hd hx (dist_reach hy) (hs.trans hr))) hw ha
    (fun y hy => hin y (shift hd hx (dist_reach hy) hs) (move he (dist_reach hy))) le_rfl

variable {Λ : Finset ℝ} {K : Set R3} {v : R3 → R3}
    {g : ExitLog} {main quiet B : SpectralBudget p}

/-- Transfer prices across slide. When labels can change, x-slices still transfer
(with constant matrix, preserving buffer); exploit small physical sizes of both fields. -/
lemma pay_back (hd : d.OK p) (hg : g.Ready d K v main quiet)
    (ha : Account Λ B)
    (hs : Guarded p d X 5 (p.tierBudget 36000) g.out.start (B.head p.rounds) (p.b ^ (-101 : ℝ))) :
    Guarded p d X 3 (p.tierBudget 33000) g.back.start B.exit (p.b ^ (-102 : ℝ)) := by
  have out : Guarded p d X 4 (p.tierBudget 35501)
      g.out.stop (B.head p.rounds) (2 * p.b ^ (-101 : ℝ)) :=
    advanceGuard hd hg.out ha.final_nice (by constructor <;> payfund []) hs
      (by payfund []) (by payfund [])
  intro x hx he j
  rcases hg.across x hx with ⟨h, _⟩ | ⟨_, tiny, y, hy, hxy, h⟩
  · have h1 := out x (hx.trans (by payfund [])) (move he (by rw [dist_self]; payfund []))
    refine ((ha.exit_cheaper.sheet (h1 j)).mono (by payfund [])).congr ?_
    rintro ⟨z, hz⟩
    exact (h (x + z 0 • unitVec 0) (by
      rw [mem_closedBall, axis_dist]; exact hz.1.trans (by norm_num)) j).symm
  · refine (ha.exit_tiny ?_ ?_).mono (by payfund [])
    · intro t ht
      have hyq : guardX p X 3 y := he.trans (add_le_add hxy le_rfl)
      have ht' : dist (y + t • unitVec 0) y ≤ p.V ^ (0.656 : ℝ) := by
        rw [axis_dist]; exact ht.trans (by payfund [])
      exact (from_axis h t ht (out _ (shift hd hy ht' (by payfund []))
        (move hyq ht')) j).mono (by payfund [])
    · intro t ht
      exact (tiny j _ (by rw [mem_closedBall, axis_dist]; exact ht.trans (by norm_num))).trans
        (by payfund [])

/-- Continue through final switch to port labels, again using slice transfer.
Final heat creates y regularity yielding exit prices. -/
lemma pay_exit (hd : d.OK p) (hg : g.Ready d K v main quiet)
    (ha : Account Λ B) (hX : X ∈ d.inside)
    (hs : Guarded p d X 5 (p.tierBudget 36000) g.out.start (B.head p.rounds) (p.b ^ (-101 : ℝ)))
    (hw : ReleasePrice p Λ w) :
    g.port.stop.Cost w .xy X (p.b ^ (-250 : ℝ)) := by
  have back : Guarded p d X 2 (p.tierBudget 32900) g.scrub.start B.exit (2 * p.b ^ (-102 : ℝ)) := by
    rw [hg.joint]
    exact advanceGuard hd hg.back ha.exit_nice (by constructor <;> payfund [])
      (pay_back hd hg ha hs) (by payfund []) (by payfund [])
  have scrub := advanceGuard (s := p.tierBudget 32000) (n := 1) hd hg.scrub ha.exit_nice
    (by constructor <;> payfund []) back (by payfund []) (by payfund [])
  have port (x) (hx : x ∈ closedBall X (p.V ^ (0.655 : ℝ))) :
      g.port.start.Cost B.exit .x x (p.b ^ (-103 : ℝ)) := by
    obtain ⟨hc, h0, h⟩ := hg.slices X hX x hx
    have he : guardX p X 1 (d.cart x) := by
      unfold guardX; rw [h0]
      exact move (by simp [guardX] : guardX p X 0 X)
        ((mem_closedBall.mp hx).trans (by payfund []))
    exact fun j => (from_center h (scrub _ hc he) j).mono (by payfund [])
  have hp := hg.port X hX
  have sub {Y} (hY : Y ∈ closedBall X 100) :
      Op.finish.reach p Y ⊆ closedBall X (p.V ^ (0.655 : ℝ)) :=
    fun _ hy => plus hY (mem_closedBall.mpr hy.1) (by payfund [])
  have dom {Y} (hY : Y ∈ closedBall X 100) :
      Op.finish.reach p Y ⊆ g.port.tape.dom :=
    (sub hY).trans ((closedBall_subset_closedBall (by payfund [])).trans hp.subset)
  intro j
  apply ha.pay hw
  · exact fun Y hY => prop hp.report (dom hY) ha.exit_nice (by constructor <;> payfund [])
      (fun y hy => port y (sub hY hy)) (by payfund []) j
  · exact fun Y hY v hv hc => hp.report.create_y rfl (.inr rfl) (dom hY) hv hc j

/-- Exit: horizontal spectral prices, with quiet improvement. -/
theorem pay_release (hd : d.OK p) (hg : g.Ready d K v main quiet)
    (hm : Account Λ main) (hq : Account {0} quiet) :
    ReleaseGauge p d Λ g.port.stop (p.b ^ (-250 : ℝ)) := by
  intro X hX w h
  rcases h with h | ⟨h0, h⟩
  · exact pay_exit hd hg hm hX (fun x hx _ => (hg.stamp x hx).1) h
  · refine pay_exit hd hg hq hX (fun x hx he => (hg.stamp x hx).2 ?_) h
    have hi := h0.trans (mul_le_mul_of_nonneg_left he (hpos hd).le)
    have hh : d.h * (5 * p.V ^ (0.656 : ℝ)) ≤ 0.4 * d.e := by
      unfold Port.e; payfund [hd.cell.1, hd.size.2]
    linarith

end

/-! ## Conclusion -/

/-- Release at port: get both fidelity and spectrum. -/
public theorem exit :
    ∀ᶠ p in funded, ∀ (d : Port) K Λ f M v (main quiet : SpectralBudget p),
      d.OK p → RequestOK p d K Λ f →
      FinalPattern p K Λ f M v →
      Account Λ main → Account {0} quiet →
      ∀ g : ExitLog, g.Ready d K v main quiet →
        RawPortrait p d Λ f g.port.stop := by
  filter_upwards [pennies (interpCost 1)] with
    p hc d K Λ f M v main quiet hd hu hpat hm hq g hs
  exact ⟨promise hc hd hu hpat hs, pay_release hd hs hm hq⟩

end VorticityPreparation.LayerGeneration.Purify.Edges

end

end OAI.MathematicalPhysics.NavierStokes
