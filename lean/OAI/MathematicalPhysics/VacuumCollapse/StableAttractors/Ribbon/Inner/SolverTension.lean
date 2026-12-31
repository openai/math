module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner.SolverTrial
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.SolverConstraintLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Raw.WaveEinsteinSymbolRing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.LinValid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyc.ThirdRibbonCycBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic

/-!
# The tension and the defect channel

Along a trial, expand the tension in null frame components. In the linear
carrier term, exhibit the leading angular derivative of defect; prove
its remainder suitable for the defect step (extra power in nn from the
null Lorenz formula). In the nonlinear interaction the pure ee metric
change is estimated in a boost, allowing the much smaller cost for mean
tension.

We obtain:

* `Spot.tension`, `Spot.tension_mean`, `Spot.c_add`: fused bounds;
* `Spot.defect_src`, `Spot.defect_src_n`: fused bounds for the oscillatory
  defect source;
* `Spot.defect_identity`: exact source near each spot;
* `Spot.con_err_of`: sharpens the con/Lorenz difference from bounds on
  the corresponding noise without the mean condition;
* `Crew.next_defect`, `Crew.next_nn`: enhanced bounds for defect after
  a step;
* `Spot.next_whirl`: exact relation next vs current.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate

@[expose] public noncomputable section

open scoped Dominance Est TensRing

open ER Filter Topology

open ER.Raw Phase

/-! ## Exact expansion -/

lemma frame_zero : Uframe 0 = nullTen := by
  rw [Uframe, add_zero, invTen_nullTen]

lemma lorenz_sub_left (u v : Ten ℝ) (p : GradTen) :
    lorenz (u-v) p = lorenz u p - lorenz v p := by
  funext
  have hu : unpack (u-v) = unpack u - unpack v := rfl
  simp only [lorenz, Pi.sub_apply, hu]
  tens_ring

abbrev lorenzL := bundle (lorenz_linear nullTen)

lemma lorenz_single (r : ℝ) (h : Ten ℝ) :
    lorenzL (Pi.single 0 (r • h)) = -r • defect h := by
  change lorenz nullTen _ = _
  rw [← symC_axis, ← lorenz_symbol]
  congr 1
  funext i
  simp only [Pi.single_apply]
  split
  · rfl
  · rw [zero_smul]

lemma lorenz_change_boost {w : ℝ} (hw : w ≠ 0) (u v : Ten ℝ) (p : GradTen) (i : Fin 4) :
    lorenz (Uframe u - Uframe v) p i = (Boost.wt w i)⁻¹ *
      lorenz (Uframe (inFrame (Boost.frame w) u) - Uframe (inFrame (Boost.frame w) v))
        (gradFrame (Boost.frame w) p) i := by
  rw [lorenz_sub_left, lorenz_sub_left, ← Boost.lorenz_boost hw, ← Boost.lorenz_boost hw,
    Boost.transpose, ← Mat.mv_sub, Boost.vec, inv_mul_cancel_left₀ (Boost.nonzero hw _)]

section
variable (s : Span) (g : Tube)

/-- Scaling a constraint to frame and depth. -/
def tie (x : X 4) : X 4 →L[ℝ] X 4 :=
  LinearMap.toContinuousLinearMap {
    toFun v := s.dep x • (g.frm x).tp.mv v
    map_add' := by intros; rw [Mat.mv_add, smul_add]
    map_smul' := by intros; rw [Mat.mv_smul, smul_comm]; rfl }

def untie (x : X 4) (v : X 4) : X 4 :=
  (s.dep x)⁻¹ • (g.frm x).inv.tp.mv v

lemma untie_tie {s : Span} {g : Tube} {x : X 4} (h : Tube.Regular s g x) (v : X 4) :
    untie s g x (tie s g x v) = v := by
  change (s.dep x)⁻¹ • (g.frm x).inv.tp.mv (s.dep x • (g.frm x).tp.mv v) = _
  rw [Mat.mv_smul, inv_smul_smul₀ (s.dep_ne _), ← Mat.mm_mv, ← Mat.tp_mm,
    Mat.mm_inv h.point.frame_det, Mat.tp_one, Mat.one_mv]

/-- Linear Lorenz gauge operator, contracting in the frame with *unperturbed*
inverse null Gram. With `eD`, so includes scaling by depth and phase shift. -/
def flat (f : CirclePt → Ten ℝ) (z : CirclePt) :=
  lorenzL (g.eD s f z)

/-- Its remainder after extracting the angular derivative on defect. -/
def flatErr (f : CirclePt → Ten ℝ) (z : CirclePt) :=
  lorenzL (g.eD s f z - fast s g f z)

/-- Potential change (everything algebraic in the perturbation). -/
def jump (x : X 4) (u v : Ten ℝ) :=
  tie s g x (g.tensionPot x u - g.tensionPot x v)

/-- Angular derivative of defect. -/
def whirl (f : CirclePt → Ten ℝ) :=
  Phase.spin (fun z => defectL (f z))

lemma flat_diag {f : CirclePt → Ten ℝ} {z : CirclePt} (hf : CAt 1 f z) :
    flat s g f z = flatErr s g f z - fastCoef s g z.1 • whirl f z := by
  simp only [flatErr, map_sub, fast, lorenz_single, whirl, Phase.spin, pd_clm _ _ hf.diff1]
  rw [neg_smul, sub_neg_eq_add]; exact (add_sub_cancel_right _ _).symm

lemma flatErr_n {f : CirclePt → Ten ℝ} {z : CirclePt} (hf : CAt 1 f z) :
    let r := fun y => defectL (f y)
    let p := g.eD s r z - fast s g r z
    flatErr s g f z 3 = p 1 1 - p 0 3 + p 2 2 - p 3 0 := by
  change lorenz nullTen _ 3 = _
  rw [lorenz_n, neg_add_eq_sub]
  simp only [Pi.sub_apply, eD_clm _ _ hf, fast_clm _ _ hf]
  rw [defect_linear.map_sub]
  rfl

lemma flat_pure {u : CirclePt → ℝ} {z : CirclePt} (h : CAt 1 u z) :
    flat s g (fun w => pureEE (u w)) z = Pi.single 0 (- (g.eD s u z 3)) := by
  change lorenz nullTen (g.eD s (fun w => pureL (u w)) z) = _
  rw [show g.eD s (fun w => pureL (u w)) z = (fun i => pureEE (g.eD s u z i)) from
    funext fun i => eD_clm _ _ h pureL i, lorenz_pure]

def basal (f : X 4 → Ten ℝ) (y : X 4) : X 4 :=
  lorenzL (fun i => ∑ k, g.djFrame s y k i • pd k f y)

lemma flat_base {f : X 4 → Ten ℝ} {z : CirclePt} (h : CAt 1 (fun w : CirclePt => f w.1) z) :
    flat s g (fun w => f w.1) z = basal s g f z.1 := by
  have hc (i) : cov s i (fun w => f w.1) z = pd i f z.1 :=
    (pd_eval_cov s i h.diff1).symm
  apply congrArg lorenzL
  funext i
  simp only [Tube.eD, hc]

variable (q : State)

/-- Actual tension change, in frame and with depth scaling. -/
def torque (z : CirclePt) := tie s g z.1 (g.tension s q.toFields z)

/-- Correction to flat, using the change in inverse metric. -/
def twist (z : CirclePt) :=
  lorenz (Uframe (q.total z) - Uframe 0) (g.eD s q.total z)

/-- Difference `con` vs flat carrier term; both dry, i.e. angular mean zero locally. -/
def conErr (z : CirclePt) := g.con s q z - flat s g q.h z

/-- `conErr` modulo angle-independent `conBias`. Keeping only *this* jump matters:
carrier smaller than total perturbation. -/
def noise (z : CirclePt) :=
  jump s g z.1 (q.total z) (q.p z.1) + twist s g q z - tie s g z.1 (q.c z)

def conBias (y : X 4) :=
  jump s g y (q.p y) 0 + basal s g q.p y -
    tie s g y (Cyc.mean (g.tension s q.toFields) y)

variable {s g q} {z : CirclePt}

/-- The tension expansion. Thus `torque = flat h + jump + flat p + twist`. -/
lemma torque_sub (reg : Tube.Regular s g z.1) (hv : g.ValidMetric z.1 (q.total z))
    (hp : CAt 1 (fun w : CirclePt => q.p w.1) z) (hh : CAt 1 q.h z) :
    torque s g q z - flat s g q.h z =
      jump s g z.1 (q.total z) 0 + flat s g (fun w => q.p w.1) z + twist s g q z := by
  have he : torque s g q z = jump s g z.1 (q.total z) 0 +
      lorenz (Uframe (q.total z)) (g.eD s q.total z) :=
    reg.tension_frame (hp.add hh) hv
  have he' : g.eD s q.total z = g.eD s (fun w => q.p w.1) z + g.eD s q.h z :=
    eD_add _ _ hp hh
  rw [he, twist, lorenz_sub_left, frame_zero, he', (lorenz_linear nullTen).map_add]
  change _ = _ + (_ - (flat s g _ z + flat s g _ z))
  abel

lemma con_eq (s : Span) (g : Tube) (q : State) (z : CirclePt) :
    g.con s q z = tie s g z.1 (g.tension s q.toFields z - g.cAdd s q z) := rfl

lemma con_err (reg : Tube.Regular s g z.1) (hv : g.ValidMetric z.1 (q.total z))
    (hp : CAt 1 (fun w : CirclePt => q.p w.1) z) (hh : CAt 1 q.h z) :
    conErr s g q z = conBias s g q z.1 + noise s g q z := by
  rw [conErr, con_eq, map_sub, sub_right_comm]
  change torque s g q z - _ - _ = _
  rw [torque_sub reg hv hp hh, flat_base _ _ hp]
  simp only [Tube.cAdd, conBias, noise, jump, map_add, map_sub]
  abel

end

/-! ## Local mean-free slices

A condition tying mean-zero to actual angular integrability makes it easy to
pass to components or linear combinations.
-/

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

lemma tone_spin [CompleteSpace E] {y : X 4} {f : CirclePt → E}
    (h : Cyc.Per f) (hf : ∀ t, CAt 2 f (y, t)) : Cyc.Tone (Phase.spin f) y := by
  have hc : Continuous (fun t => Phase.spin f (y, t)) :=
    continuous_line fun t => (hf t).pd _ (by decide : (0 : ℕ∞) + 1 ≤ 2)
  exact ⟨hc.intervalIntegrable ..,
    Cyc.mean_of_deriv (fun t => spin_deriv ((hf t).lower (by decide))) (h y) hc⟩

lemma defect_id {s : Span} {g : Tube} {q : State} {z : CirclePt}
    (h : Cyc.Tone (whirl q.h) z.1) (hc : Cyc.Tone (g.con s q) z.1) :
    defectSrc s g q z = whirl q.h z + (fastCoef s g z.1)⁻¹ • g.con s q z := by
  have h' : Cyc.Tone (fun w => whirl q.h w + (fastCoef s g w.1)⁻¹ • g.con s q w) z.1 :=
    (h.add (hc.smul ((fastCoef s g z.1)⁻¹))).congr fun _ => rfl
  unfold defectSrc
  simp only [fastCoef, inv_div] at h' ⊢
  exact h'.osc_eq z.2

lemma tone_con {s : Span} {g : Tube} {q : State} {y : X 4}
    (hc : Cyc.Tone q.c y) (ht : Cyc.IntAt (g.tension s q.toFields) y) :
    Cyc.Tone (g.con s q) y := by
  refine (((Cyc.tone_osc ht).sub hc).map (tie s g y)).congr fun t => ?_
  rw [con_eq, Tube.cAdd, ← sub_sub, Pi.sub_apply, Cyc.osc]

lemma defect_reduce {s : Span} {g : Tube} {q : State} {z : CirclePt}
    (hh : CAt 1 q.h z) (hn : fastCoef s g z.1 ≠ 0) :
    whirl q.h z + (fastCoef s g z.1)⁻¹ • g.con s q z =
      (fastCoef s g z.1)⁻¹ • (conErr s g q z + flatErr s g q.h z) := by
  rw [conErr, flat_diag _ _ hh, smul_add, smul_sub, smul_sub, inv_smul_smul₀ hn]
  abel

variable {P ι : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]

variable {T : Test ι} {p : ℋ P} {g : ℋ (P → Tube)} {b : ℋ (P → Incoming)}
  {q : ℋ (P → State)} {x : ℋ (X 4)} {j : ℕ}

namespace Phase
variable {C : Phase P ι (X 4) (Fin 4)}
  {f r : ℋ (P → CirclePt → E)} {a c : ℋ ℝ}

/-- Mean-free around base. -/
def Dry (C : Phase P ι (X 4) (Fin 4)) (f : ℋ (P → CirclePt → E)) : Prop :=
  C.Here fun z => Cyc.Tone (f z.1) z.2

lemma J.dry (h : C.J f a) (hm : Ev (∀ v, Cyc.mean (f v) = 0)) :
    C.Dry f := by
  evt [h.integrable, hm] with h hm
  exact h.mono fun _ hz => ⟨hz, by rw [hm]; rfl⟩

lemma Dry.from_osc (h : C.Dry f) (hc : C.J (fun v => Cyc.osc (f v)) a) : C.J f a := by
  apply hc.congr
  evt [Here.lift h] with h
  exact h.mono fun z hz => (hz.osc_eq z.2.2).symm

lemma Dry.sharpen [Finite ι] [CompleteSpace E] (h : C.Dry f) (hr : C.J r a)
    (u : ℋ (P → X 4 → E))
    (he : C.Around fun z => f z.1 z.2 = u z.1 z.2.1 + r z.1 z.2) :
    C.J f a :=
  h.from_osc (hr.osc_of u he)

omit [NormedSpace ℝ P] [Axes P ι] in
lemma Dry.map [CompleteSpace E] [CompleteSpace H] (h : C.Dry f) (L : E →L[ℝ] H) :
    C.Dry (fun v z => L (f v z)) := by
  evt [h]
  exact h.mono fun _ hz => hz.map _

omit [NormedSpace ℝ P] [Axes P ι] in
lemma Dry.sub (h : C.Dry f) (hr : C.Dry r) : C.Dry (fun v z => f v z - r v z) := by
  evt [h, hr]
  filter_upwards [h, hr] with z hf hr
  exact hf.sub hr

lemma J.lorenz {u : ℋ (P → CirclePt → Ten ℝ)} {v : ℋ (P → CirclePt → GradTen)}
    (hu : C.J u a) (hv : C.J v c) :
    C.J (fun w z => Raw.lorenz (u w z) (v w z)) (a*c) := by
  intro t
  unfold Box.J
  est [hu t, hv t]

end Phase

local notation "A" => (Fuse T p x)
local notation "ℓ" => (T.s.ℓ)
local notation "R" => (T.R)
local notation "d" => (T.s.dep x)
local notation "W" => (T.s.W R x)
local notation "F" => (fee T)
local notation "D" => (purse T x j)
local notation "Pu" => (pRad T x j)

namespace Site
variable {f : ℋ (P → CirclePt → X 4)} {a : ℋ ℝ} (S : Site T p g x)
include S

lemma tied (h : (A).J f a) :
    (A).J (fun v z => tie T.s (g v) z.1 (f v z)) (d*F*a) := by
  change (A).J (fun v z => T.s.dep z.1 • ((g v).frm z.1).tp.mv (f v z)) _
  intro t
  unfold Box.J
  est_core [h t, S.dep (S.sky t), S.frm (S.sky t)]
  dominance only

lemma untied (h : (A).J (fun v z => tie T.s (g v) z.1 (f v z)) a) :
    (A).J f (F*a/d) := by
  have h' : (A).J (fun v z =>
      untie T.s (g v) z.1 (tie T.s (g v) z.1 (f v z))) (F*a/d) := by
    intro t
    unfold Box.J untie
    est_core [h t, S.idep (S.sky t), S.frm_inv (S.sky t)]
    dominance only
  apply h'.congr
  evt [S.regular_around] with h
  exact h.mono fun _ hz => (untie_tie hz _).symm

lemma unboost_twist
    {u : ℋ (P → CirclePt → Ten ℝ)} {v : ℋ (P → CirclePt → GradTen)} {c : ℋ ℝ}
    (L : S.Link (fun w z => inFrame (Boost.frame W) (u w z)) (fun _ _ => 0) a)
    (h : (A).J (fun w z => gradFrame (Boost.frame W) (v w z)) c) (i) :
    (A).J (fun w z => lorenz (Uframe (u w z) - Uframe 0) (v w z) i)
      ((Boost.wt W i)⁻¹ * (a * c)) := by
  apply (((L.frame_gap.lorenz h).slot i).scale ((Boost.wt W i)⁻¹)).equal
  have hw : Ev (0 < W) := by dominance only [S.basic]
  evt [hw]
  intro w z
  rw [lorenz_change_boost hw.ne', (inFrame_linear _).map_zero, smul_eq_mul]

end Site

lemma Site.Link.jump_gap
    {S : Site T p g x} {u v : ℋ (P → CirclePt → Ten ℝ)} {a : ℋ ℝ} (L : S.Link u v a) :
    (A).J (fun w z => jump T.s (g w) z.1 (u w z) (v w z)) (F^11 * a) :=
  (S.tied L.tension_gap).mono (by dominance only [S.basic])

/-! ## The nonlinear interaction

Subtract the change against pure ee; the remainder in the inverse is
smaller in ordinary frame. The pure-ee change is even smaller in boost.
The n slot gains in boost for the whole term.
-/

namespace Spot
variable [fι : Fintype ι] (S : Spot T p g b q x j)
include fι S

lemma eD_total :
    (A).J (fun v => (g v).eD T.s (q v).total)
      (D * ℓ ^ (0.5 : ℝ) * W * R ^ (2 * 10 ^ 10 : ℝ)) := by
  refine (((S.eD_base S.mean_metric).mono ?_).add
    ((S.eD_bound S.h).mono ?_)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  · evt [S.mean_metric.lift.cat 1, S.h.cat 1] with h k
    filter_upwards [h, k] with z hp hh
    exact eD_add _ _ hp hh

lemma less_pe :
    (A).J (fun v z => Uframe ((q v).total z) - Uframe ((q v).pe z.1))
      (D * ℓ ^ (0.5 : ℝ) / W * R ^ (2 * 10 ^ 10 : ℝ)) := by
  refine ((S.total_p.frame_gap.mono ?_).add (S.p_pe.frame_gap.mono ?_)).equal ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  · evt []; intros; abel

lemma twist_bound :
    (A).J (fun v => twist T.s (g v) (q v)) (D^2 * ℓ * R ^ (10 ^ 11 : ℝ)) := by
  have hpe : (A).J (fun v z =>
      lorenz (Uframe ((q v).pe z.1) - Uframe 0) ((g v).eD T.s (q v).total z))
      (D^2 * ℓ * R ^ (10 ^ 11 : ℝ)) :=
    .arr fun i => (S.unboost_twist S.boost_pe_zero S.grad_total i).mono
      (by dominance only [S.budget, S.wt_price i])
  refine (((S.less_pe.lorenz S.eD_total).mono ?_).add hpe).equal ?_
  · dominance only [S.budget]
  · evt []
    intro v z
    simp only [twist, lorenz_sub_left]
    abel

lemma twist_n :
    (A).J (fun v z => twist T.s (g v) (q v) z 3)
      (D^2 * ℓ ^ 2 * R ^ (3 * 10 ^ 16 : ℝ)) := by
  apply (S.unboost_twist S.boost_total_zero S.grad_total 3).mono
  change T.K.g.Dom (W⁻¹ * _) _
  dominance only [S.budget]

lemma noise_bound :
    (A).J (fun v => noise T.s (g v) (q v)) (D * ℓ * R ^ (10 ^ 11 : ℝ)) := by
  refine ((S.total_p.jump_gap.mono ?_).add (S.twist_bound.mono ?_)).sub
    ((S.tied S.c).mono ?_)
  all_goals dominance only [S.budget]

lemma noise_n :
    (A).J (fun v z => noise T.s (g v) (q v) z 3)
      (D * ℓ ^ (1.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ)) := by
  refine (((S.total_p.jump_gap.slot 3).mono ?_).add (S.twist_n.mono ?_)).sub
    (((S.tied S.c).slot 3).mono ?_)
  all_goals dominance only [S.budget]

/-! ## Linear carrier part -/

lemma err_h :
    (A).J (fun v => flatErr T.s (g v) (q v).h)
      (D * ℓ ^ (0.5 : ℝ) * R ^ (2 * 10 ^ 10 : ℝ)) :=
  ((S.eD_error S.h).clm lorenzL).mono (by dominance only [S.budget])

lemma err_h_n :
    (A).J (fun v z => flatErr T.s (g v) (q v).h z 3)
      (D * ℓ ^ (1.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ)) := by
  have h := S.eD_error S.h_defect
  have h' := ((((h.slot 1).slot 1).sub ((h.slot 0).slot 3)).add
    ((h.slot 2).slot 2)).sub ((h.slot 3).slot 0)
  refine (h'.mono ?_).congr ?_
  · dominance only [S.budget]
  evt [S.h.cat 1] with k
  exact k.mono fun _ hh => flatErr_n _ _ hh

lemma flat_h :
    (A).J (fun v => flat T.s (g v) (q v).h)
      (D * ℓ ^ (0.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ)) := by
  refine ((S.err_h.mono ?_).sub (((S.fast_bound S.h_defect).slot 0).mono ?_)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  · evt [S.h.cat 1] with h
    filter_upwards [h] with z hh
    rw [fast, Pi.single_eq_same]
    exact flat_diag _ _ hh

lemma dry_flat :
    (A).Dry (fun v => flat T.s (g v) (q v).h) := by
  evt [S.h.line S.h_per 2, S.h_per, S.h_mean] with h hp hm
  filter_upwards [h] with z hh
  exact Cyc.Tone.map
    ⟨(eD_cont T.s (g z.1) _ hh).intervalIntegrable .., mean_eD _ _ _ (hp _) (hm _) hh⟩ lorenzL

/-! ## Linear angle-independent part

Here we also need one cancellation: for pure ee, only the n derivative
contributes.
-/

lemma pure_pe :
    (A).J (fun v => flat T.s (g v) (fun z => (q v).pe z.1)) (Pu * R^4) := by
  have h := S.mean_metric.lift.slot s(0, 0)
  let singleton : ℝ →L[ℝ] X 4 := .single ℝ (fun _ : Fin 4 => ℝ) 0
  apply ((S.eD_n h).clm (-singleton)).congr
  evt [h.cat 1] with h
  filter_upwards [h] with z hz
  rw [neg_apply, ← map_neg]
  exact flat_pure _ _ hz

lemma flat_p :
    (A).J (fun v => flat T.s (g v) (fun z => (q v).p z.1)) (Pu * R^4) := by
  refine ((((S.eD_base S.rest).clm lorenzL).mono ?_).add S.pure_pe).congr ?_
  · dominance only [S.budget]
  evt [S.mean_metric.lift.cat 1, S.pe.lift.cat 1] with h k
  filter_upwards [h, k] with z hp he
  rw [flat, flat]
  unfold State.rest
  rw [eD_sub _ _ hp he, map_sub, sub_add_cancel]

/-! ## Full and mean tension estimates -/

lemma torque_gap :
    (A).J (fun v z => torque T.s (g v) (q v) z - flat T.s (g v) (q v).h z)
      (D * ℓ * R ^ (2 * 10 ^ 16 : ℝ)) := by
  refine (((S.total_zero.jump_gap.mono ?_).add (S.flat_p.mono ?_)).add
    (S.twist_bound.mono ?_)).congr ?_
  · dominance only [S.budget]
  · dominance only [S.budget]
  · dominance only [S.budget]
  evt [S.regular_around, S.valid_metric, S.mean_metric.lift.cat 1, S.h.cat 1] with h k l m
  filter_upwards [h, k, l, m] with z hr hv hp hh
  exact torque_sub hr hv hp hh

lemma torque_full :
    (A).J (fun v => torque T.s (g v) (q v))
      (D * ℓ ^ (0.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ)) := by
  refine ((S.torque_gap.mono ?_).add S.flat_h).equal ?_
  · dominance only [S.budget]
  evt []
  exact fun _ _ => (sub_add_cancel ..).symm

lemma tension :
    (A).J (fun v => (g v).tension T.s (q v).toFields)
      (D * ℓ ^ (0.5 : ℝ) * R ^ (10 ^ 12 : ℝ) / d) := by
  refine (S.untied S.torque_full).mono ?_
  dominance only [S.budget]

lemma torque_mean :
    (A).Base (fun v y => tie T.s (g v) y
      (Cyc.mean ((g v).tension T.s (q v).toFields) y))
      (D * ℓ * R ^ (2 * 10 ^ 16 : ℝ)) := by
  apply (S.torque_full.mean_sub S.torque_gap).congr
  evt [S.dry_flat, S.tension.integrable] with h k
  filter_upwards [h, k] with z hf ht
  rw [hf.van, sub_zero, ← Cyc.mean_clm_int ht]
  exact Cyc.mean_congr fun _ => rfl

lemma tension_mean :
    (A).Base (fun v => Cyc.mean ((g v).tension T.s (q v).toFields))
      (D * ℓ * R ^ (10 ^ 17 : ℝ) / d) := by
  refine ((S.untied (f := fun v z => Cyc.mean ((g v).tension T.s (q v).toFields) z.1)
    S.torque_mean.lift).slice 0).mono ?_
  dominance only [S.budget]

lemma c_add :
    (A).J (fun v => (g v).cAdd T.s (q v))
      (D * ℓ * R ^ (10 ^ 17 : ℝ) / d) :=
  S.tension_mean.lift.add (S.c.mono (by dominance only [S.budget]))

/-! ## The defect source -/

lemma dry_con : (A).Dry (fun v => (g v).con T.s (q v)) := by
  evt [S.c.dry S.c_mean, S.tension.integrable] with h k
  filter_upwards [h, k] with z hc ht
  exact tone_con hc ht

omit fι in
lemma dry_whirl : (A).Dry (fun v => whirl (q v).h) := by
  have hp : Ev (∀ v, Cyc.Per (fun z => defect ((q v).h z))) := by
    evt [S.h_per] with h
    exact fun v y t => congrArg defect (h v y t)
  evt [hp, S.h_defect.line hp 2] with h k
  exact k.mono fun _ hz => tone_spin (h _) hz

lemma dry_con_err : (A).Dry (fun v => conErr T.s (g v) (q v)) :=
  S.dry_con.sub S.dry_flat

lemma bias_eq :
    (A).Around fun z =>
      conErr T.s (g z.1) (q z.1) z.2 =
        conBias T.s (g z.1) (q z.1) z.2.1 + noise T.s (g z.1) (q z.1) z.2 := by
  evt [S.regular_around, S.valid_metric, S.mean_metric.lift.cat 1, S.h.cat 1] with h k l m
  filter_upwards [h, k, l, m] with z hr hv hp hh
  exact con_err hr hv hp hh

lemma con_err_of {a : ℋ ℝ} (h : (A).J (fun v => noise T.s (g v) (q v)) a) :
    (A).J (fun v => conErr T.s (g v) (q v)) a :=
  S.dry_con_err.sharpen h (fun v => conBias T.s (g v) (q v)) S.bias_eq

lemma con_err_n :
    (A).J (fun v z => conErr T.s (g v) (q v) z 3)
      (D * ℓ ^ (1.5 : ℝ) * R ^ (2 * 10 ^ 11 : ℝ)) := by
  apply (S.dry_con_err.map (.proj 3)).sharpen S.noise_n
    (fun v y => conBias T.s (g v) (q v) y 3)
  evt [S.bias_eq] with h
  exact h.mono fun _ hz => congrFun hz 3

omit fι in
lemma fast_nonzero : (A).Around fun z => fastCoef T.s (g z.1) z.2.1 ≠ 0 := by
  evt [S.valid.lam_pos, S.regular_around] with h k
  exact k.mono fun _ hz => div_ne_zero hz.point.e_transv h.ne'

lemma defect_identity : (A).Around fun z =>
    defectSrc T.s (g z.1) (q z.1) z.2 =
      whirl (q z.1).h z.2 + (fastCoef T.s (g z.1) z.2.1)⁻¹ • (g z.1).con T.s (q z.1) z.2 := by
  evt [Here.lift S.dry_whirl, Here.lift S.dry_con] with h k
  filter_upwards [h, k] with z hw hc
  exact defect_id hw hc

lemma defect_cancel : (A).Around fun z =>
    defectSrc T.s (g z.1) (q z.1) z.2 =
      (fastCoef T.s (g z.1) z.2.1)⁻¹ •
        (conErr T.s (g z.1) (q z.1) z.2 + flatErr T.s (g z.1) (q z.1).h z.2) := by
  evt [S.defect_identity, S.h.cat 1, S.fast_nonzero] with h k l
  filter_upwards [h, k, l] with z he hh hn
  exact he.trans (defect_reduce hh hn)

lemma defect_src :
    (A).J (fun v => defectSrc T.s (g v) (q v))
      (D * ℓ ^ (2.5 : ℝ) * R ^ (3 * 10 ^ 10 : ℝ)) := by
  refine ((S.fast_inv_bound.lift.smul
    (((S.con_err_of S.noise_bound).mono ?_).add S.err_h)).mono ?_).congr S.defect_cancel
  · dominance only [S.budget]
  · unfold Span.lam
    dominance only [S.valid.sep]

lemma defect_src_n :
    (A).J (fun v z => defectSrc T.s (g v) (q v) z 3)
      (D * ℓ ^ (3.5 : ℝ) * R ^ (3 * 10 ^ 11 : ℝ)) := by
  refine ((S.fast_inv_bound.lift.smul (S.con_err_n.add S.err_h_n)).mono ?_).congr ?_
  · unfold Span.lam
    dominance only [S.valid.sep]
  evt [S.defect_cancel] with h
  exact h.mono fun _ hz => congrFun hz 3

end Spot

/-! ## Angular primitive in the step -/

local notation "q₁" => (nextState T g b q)

namespace Crew
variable (k : Crew T p g b q)
include k

lemma defect_src_per : Ev (∀ v, Cyc.Per (defectSrc T.s (g v) (q v))) := by
  evt [k.clean] with h
  exact fun v => (h v).defect_src_per _ _

lemma next_clean : Ev (∀ v, Clean (q₁ v)) := by
  evt [k.clean] with h
  exact fun v => (h v).next _ _ _

variable [Fintype ι]

/-- Push a component estimate through angular primitive and osc to a carrier estimate. -/
lemma defect_project [CompleteSpace E] (L : X 4 →L[ℝ] E) {e l : ℝ}
    (h : ∀ ⦃x : ℋ (X 4)⦄ ⦃j⦄, Spot T p g b q x j →
      (Fuse T p x).J (fun v z => L (defectSrc T.s (g v) (q v) z)) (purse T x j * ℓ ^ e * R ^ l)) :
    T.H p (fun v z => L (defectStep T.s (g v) (q v) z)) (carrier T e l) := by
  apply h_iff.mpr
  intro x hx j
  have S := k.spot hx j
  let src : ℋ (P → CirclePt → X 4) := fun v => defectSrc T.s (g v) (q v)
  have hp := k.defect_src_per
  -- Through primitive: still a Fuse estimate.
  have hu : (Fuse T p x).J (fun v z => L (Cyc.prim (src v) z))
      (purse T x j * ℓ ^ e * R ^ l) := by
    apply (h S).prim.congr
    evt [(S.defect_src.cont hp).lift] with hc
    filter_upwards [hc] with z hc
    exact (Cyc.prim_clm hc L z.2.2).symm
  -- Through osc: gain Core localization.
  refine (core_osc k.valid hx j
    (hu.mono (by dominance only [carrier_rate T x j e l])) ?_).congr ?_
  · evt [hp]
    exact fun v y t => congrArg L ((hp v).prim y t)
  evt [S.defect_src.prim.integrable.lift] with hi
  filter_upwards [hi] with z hi
  rw [defectStep, Cyc.osc, Cyc.osc, map_sub]
  exact congrArg (_ - ·) (Cyc.mean_clm_int hi L).symm

lemma next_defect :
    T.H p (fun v => defectStep T.s (g v) (q v)) (carrier T 2.5 (3*10^10)) :=
  k.defect_project (.id ..) (fun {_} {_} S => S.defect_src)

lemma next_nn :
    T.H p (fun v z => defectStep T.s (g v) (q v) z 3) (carrier T 3.5 (3*10^11)) :=
  k.defect_project (.proj 3) (fun {_} {_} S => S.defect_src_n)

end Crew

lemma Spot.next_whirl [Fintype ι] (S : Spot T p g b q x j) :
    (A).Around fun z =>
      whirl (q₁ z.1).h z.2 = defectSrc T.s (g z.1) (q z.1) z.2 := by
  evt [S.defect_src.spin_osc_prim S.defect_src_per] with h
  filter_upwards [h] with z hz
  have e : (fun y => defectL ((q₁ z.1).h y)) = defectStep T.s (g z.1) (q z.1) :=
    funext fun _ => defect_step ..
  rw [whirl, e, defectStep, hz]
  exact congrFun (Cyc.osc_osc _) z.2

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ribbon.Inner
