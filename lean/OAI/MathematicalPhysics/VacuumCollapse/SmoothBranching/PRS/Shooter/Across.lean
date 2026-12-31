module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter.Span
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Crossing the similarity horizon

Near the horizon, in matched families. We use the nonlinear phase
chart. Its two-sided data along the physical solution have a simple
form in the potential coordinate: an equilibrium label, the
potential, a one-sided power on each side times a fixed functional,
and a zero. In particular the implicit function theorem gives joint
regularity of the phase through the horizon.

From this we obtain:

* the full states continuously, including control of the low
  moment, and verification of radial dynamics;
* high regularity at small rates;
* additional regularity of some fields even for large rates.

We also verify the radial interface for the result of sewing in
a matched pair, including the horizon gas estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped DecArith RealArith

open Filter Set Topology
open scoped ContDiff FastInstances FastInstances.Normed Sphere.Shooting.Normed Spec.Tempo

section

open Sphere Sphere.Shooting

/-! ## One-sided powers -/

def wing (q p : ℝ) := if 0 < q then q ^ p else 0

namespace Wing

private def W (k : ℕ) (z : ℝ × ℝ) := Real.log z.1 ^ k * wing z.1 z.2

variable {q p : ℝ} {k : ℕ} {z : ℝ × ℝ}

theorem bright (hq : 0 < q) (p : ℝ) : wing q p = q ^ p := ite_eq_left hq

theorem off (hq : q ≤ 0) (p : ℝ) : wing q p = 0 := ite_eq_right hq.not_gt

theorem zero (p : ℝ) : wing 0 p = 0 := off le_rfl p

theorem add (q p r : ℝ) : wing q (p+r) = wing q p * wing q r := by
  rcases le_or_gt q 0 with h|h
  · rw [off h,off h,zero_mul]
  rw [bright h,bright h,bright h,Real.rpow_add h]

theorem step (q p : ℝ) : q * wing q (p-1) = wing q p := by
  rcases le_or_gt q 0 with h|h
  · rw [off h,off h,mul_zero]
  rw [bright h,bright h,Real.rpow_sub h,Real.rpow_one,mul_div_cancel₀ _ h.ne']

theorem cont (hp : 0 < z.2) : ContinuousAt (Function.uncurry wing) z := by
  have c : ContinuousAt (fun y : ℝ × ℝ => max y.1 0 ^ y.2) z :=
    (continuousAt_fst.max continuousAt_const).rpow continuousAt_snd (.inr hp)
  refine c.congr ?_
  filter_upwards [continuousAt_snd.eventually (eventually_gt_nhds hp)] with y hy
  change _ = wing _ _
  rcases le_or_gt y.1 0 with h|h
  · rw [off h,max_eq_right h,Real.zero_rpow hy.ne']
  · rw [bright h,max_eq_left h.le]

private theorem cont_log (hp : 0 < p) (x : ℝ) :
    ContinuousAt (fun t => Real.log t * wing t p) x := by
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt,zero,mul_zero,← nhdsLE_sup_nhdsGT,tendsto_sup,nhdsLE_sup_nhdsGT]
    refine ⟨tendsto_const_nhds.congr' ?_, (tendsto_log_mul_rpow_nhdsGT_zero hp).congr' ?_⟩
    · filter_upwards [eventually_mem_nhdsWithin] with _ ht; rw [off ht,mul_zero]
    · filter_upwards [eventually_mem_nhdsWithin] with _ ht; rw [bright ht]
  · exact (continuousAt_id.log hx).mul ((cont hp).comp (f := (·,p)) (continuousAt_id.prodMk continuousAt_const))

private theorem contW (hp : 0 < z.2) : ContinuousAt (W k) z := by
  induction k generalizing z with
  | zero =>
    exact (cont hp).congr (.of_forall fun _ => by rw [W,pow_zero,one_mul]; rfl)
  | succ k ih =>
    obtain ⟨b,p,r⟩ := exists_between hp
    have c := (ih (sub_pos.mpr r)).comp (f := fun y : ℝ × ℝ => (y.1,y.2-b))
      (continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const))
    refine (c.mul ((cont_log p _).comp continuousAt_fst)).congr (.of_forall fun y => ?_)
    simp only [Pi.mul_apply,W,Function.comp_apply,pow_succ]
    rw [mul_mul_mul_comm,← add,sub_add_cancel]

open ContinuousLinearMap in
private def dW (k : ℕ) (y : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (y.2 * W k (y.1,y.2-1) + k * W (k-1) (y.1,y.2-1)) • fst .. +
    W (k+1) y • snd ..

open ContinuousLinearMap in
private theorem derivW (hp : 1 < z.2) : HasFDerivAt (W k) (dW k z) z := by
  rcases lt_or_ge 0 z.1 with h|h
  · have d := ((hasFDerivAt_fst.log h.ne').pow k).mul (hasFDerivAt_fst.rpow hasFDerivAt_snd h)
    refine (d.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq ?_
    · simp only [dW,W,add_apply,smul_apply,smul_eq_mul,nsmul_eq_mul,
        bright h,pow_succ,Real.rpow_sub h,Real.rpow_one,div_eq_mul_inv]
      rarith
    · filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds h)] with y hy
      rw [W,bright hy]; rfl
  rw [show dW k z = 0 by simp [dW,W,off h]]
  have c := (contW (k := k) (sub_pos.mpr hp)).comp
    (f := fun y : ℝ × ℝ => (y.1,y.2-1)) (continuousAt_fst.prodMk (continuousAt_snd.sub continuousAt_const))
  have c : Tendsto (fun y : ℝ × ℝ => ‖W k (y.1,y.2-1)‖) (𝓝 z) (𝓝 0) := by
    simpa [W,off h] using c.tendsto.norm
  refine hasFDerivAt_iff_tendsto.mpr (squeeze_zero (fun _ => by positivity) (fun y => ?_) c)
  rw [zero_apply,sub_zero,show W k z = 0 by rw [W,off h,mul_zero],sub_zero]
  rcases le_or_gt y.1 0 with g|g
  · rw [W,off g,mul_zero,norm_zero,mul_zero]; exact norm_nonneg _
  have lo : y.1 ≤ ‖y-z‖ :=
    (show y.1 ≤ ‖(y-z).1‖ from (by rarith [h] : y.1 ≤ y.1 - z.1).trans (le_abs_self _)).trans
      (norm_fst_le _)
  rw [show W k y = y.1 * W k (y.1,y.2-1) by rw [W,W,mul_left_comm y.1,step],
      norm_mul,Real.norm_of_nonneg g.le,inv_mul_le_iff₀ (g.trans_le lo)]
  exact mul_le_mul_of_nonneg_right lo (norm_nonneg _)

private theorem cdW {n : ℕ} (hp : (n : ℝ) < z.2) : ContDiffAt ℝ n (W k) z := by
  induction n generalizing k z with
  | zero =>
    rw [Nat.cast_zero] at hp ⊢
    exact contDiffAt_zero.mpr ⟨_,continuousAt_snd.eventually (eventually_gt_nhds hp),
      fun _ hy => (contW hy).continuousWithinAt⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hp ⊢
    refine contDiffAt_succ_iff_hasFDerivAt.mpr
      ⟨dW k, ⟨_,continuousAt_snd.eventually (eventually_gt_nhds
          (show 1 < z.2 by rarith [hp,Nat.cast_nonneg (α := ℝ) n])), fun _ hy => derivW hy⟩,?_⟩
    have a (i : ℕ) : ContDiffAt ℝ n (fun y : ℝ × ℝ => W i (y.1,y.2-1)) z :=
      (ih (lt_sub_iff_add_lt.mpr hp)).comp (f := fun y : ℝ × ℝ => (y.1,y.2-1)) z
        (contDiffAt_fst.prodMk (contDiffAt_snd.sub contDiffAt_const))
    exact (((contDiffAt_snd.mul (a k)).add (contDiffAt_const.mul (a (k-1)))).smul contDiffAt_const).add
      ((ih (by rarith [hp])).smul contDiffAt_const)

theorem cd {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {n : ℕ} {f g : U → ℝ} {x : U}
    (cf : ContDiffAt ℝ n f x) (cg : ContDiffAt ℝ n g x) (hp : (n : ℝ) < g x) :
    ContDiffAt ℝ n (fun y => wing (f y) (g y)) x := by
  refine ((cdW (k := 0) hp).comp (f := fun y => (f y,g y)) x
    (cf.prodMk cg)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp [W]

end Wing

open Sphere.Shooting.Primary
namespace Frame

def sew (F : Frame) (i : Bool) (y : ℝ) :=
  if y ≤ F.c i then left (F.par i) y else F.bridge i y

def Z (F : Frame) (i : Bool) (y : ℝ) := project (F.sew i y)

def q (F : Frame) (i : Bool) (y : ℝ) := (F.sew i y).o.q

def p (F : Frame) (i : Bool) := (hit (F.par i)).p

variable {F : Frame} {i : Bool} {y d : ℝ}

theorem sewn_left (hy : y ≤ F.c i) : F.sew i y = left (F.par i) y := ite_eq_left hy

theorem peak (F : Frame) (i : Bool) : F.sew i (F.c i) = base.peak (F.par i) :=
  sewn_left le_rfl

theorem sewn_bridge (hy : F.c i < y) : F.sew i y = F.bridge i y := ite_eq_right hy.not_ge

theorem near_bridge (hy : F.c i < y) : F.sew i =ᶠ[𝓝 y] F.bridge i :=
  (eventually_gt_nhds hy).mono fun _ => sewn_bridge

namespace Works

variable (h : F.Works)
include h

theorem Z_root (i : Bool) : F.Z i (F.c i) = Phase.X (goal (F.par i)) := by
  rw [Z,peak,(h.clear i).goal_eq,(h.clear i).peak_X]

theorem q_root (i : Bool) : F.q i (F.c i) = 0 := by
  rw [q,peak,(h.clear i).success.root]

theorem p_one (i : Bool) : 1 ≤ F.p i := by
  rw [p,(h.clear i).hit_p]
  exact (one_le_inv₀ (h.clear i).success.κ_pos).mpr (h.clear i).success.κ_le

theorem p_iff (i : Bool) : 1 < F.p i ↔ (F.par i).2 ≠ 0 := by
  rw [p,(h.clear i).hit_p,one_lt_inv₀ (h.clear i).success.κ_pos]
  exact (h.clear i).success.live

theorem dim (ha : Anchor (F.par i) d) (hp : ¬1 < F.p i) :
    F.bright i = 0 ∧ dark d (F.par i) = 0 := by
  have m := not_ne_iff.mp ((h.p_iff i).not.mp hp)
  rw [← occ_empty, h.bright_occ, prim_empty _ ((h.agree i _).mp m),
      ← occ_empty (dark d _),ha.dark_occ,prim_empty _ m]
  exact ⟨rfl,rfl⟩

end Works

/-- In a collar, with a choice of anchor. -/
structure Neck (F : Frame) (i : Bool) (d y : ℝ) : Prop where
  works : F.Works
  anchor : Anchor (F.par i) d
  lo : base.yin (F.par i) d ≤ y
  hi : y < F.far i

def plume (F : Frame) (i : Bool) (d y : ℝ) :=
  if 0 < F.q i y then F.bright i else dark d (F.par i)

/-- Chart tail mass in terms of the potential. -/
def veil (F : Frame) (i : Bool) (d q : ℝ) : Mass :=
  (wing q (2*F.p i) : ℂ) • mol (F.bright i) +
    (wing (-q) (2*F.p i) : ℂ) • mol (dark d (F.par i))

def code (F : Frame) (i : Bool) (d q : ℝ) : Phase :=
  (((q:ℂ), F.veil i d q),0,goal (F.par i))

namespace Neck

variable (h : Neck F i d y)
include h

theorem lip (hy : y ≤ F.c i) : Lip (F.par i) y := h.anchor.lip y ⟨h.lo,hy⟩

theorem neg (hy : y < F.c i) : F.q i y < 0 := by
  rw [q,sewn_left hy.le]
  exact (h.lip hy.le).neg hy

theorem pos (hy : F.c i < y) : 0 < F.q i y := by
  rw [q,sewn_bridge hy]
  exact h.works.qp i y

theorem punctured (hy : y ≠ F.c i) : F.q i y ≠ 0 :=
  hy.lt_or_gt.elim (fun l => (h.neg l).ne) (fun l => (h.pos l).ne')

variable [Primaries]

theorem run (hy : y ≠ F.c i) : State.Run (F.sew i) y := by
  rcases hy.lt_or_gt with l|r
  · exact (h.lip l.le).run.congr ((eventually_le_nhds l).mono fun _ => sewn_left)
  · exact (h.works.run ⟨r,h.hi⟩).congr (near_bridge r)

/-- A one-sided derivative for free at the attachment. -/
theorem dr :
    HasDerivWithinAt (fun t => (F.sew i t).o.r) (-(F.sew i y).o.l) (Iic y) y := by
  by_cases hy : y = F.c i
  · subst y
    rw [peak]
    refine ((h.lip le_rfl).run.point.dr.hasDerivWithinAt).congr_of_mem ?_ self_mem_Iic
    intro t ht
    rw [sewn_left ht]
  exact (h.run hy).point.dr.hasDerivWithinAt

theorem profile :
    Profile (F.sew i y) y (hit (F.par i)) (F.plume i d y) := by
  rw [plume]
  rcases le_or_gt y (F.c i) with l|r
  · have n : F.q i y ≤ 0 := l.eq_or_lt.elim (fun e => e.symm ▸ (h.works.q_root i).le) (fun a => (h.neg a).le)
    rw [ite_eq_right n.not_gt,sewn_left l]
    exact h.anchor.profile ⟨h.lo,l⟩
  · rw [ite_eq_left (h.pos r),sewn_bridge r]
    exact h.works.profile ⟨r,h.hi⟩

theorem k_eq : (F.sew i y).o.k = (F.Z i y).k.re :=
  congrArg Complex.re (h.profile.k h.profile.lock).symm

theorem y_eq : F.c i - (F.Z i y).Y.re = y := by
  have e := h.profile.y_eq.symm
  rw [h.anchor.clear.hit_c] at e
  exact e

theorem encoded : (F.Z i y).chart = F.code i d (F.q i y) := by
  rw [Z,h.profile.chart]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (↑(|F.q i y| ^ (2*F.p i)) : ℂ) • mol _ = F.veil i d (F.q i y)
  rw [veil,plume]
  rcases lt_trichotomy (F.q i y) 0 with n|e|p
  · rw [ite_eq_right n.not_gt,abs_of_neg n,Wing.off n.le,Wing.bright (neg_pos.mpr n),
      Complex.ofReal_zero,zero_smul,zero_add]
  · rw [e,abs_zero,Real.zero_rpow (by rarith [h.works.p_one i])]
    simp [Wing.zero]
  · rw [ite_eq_left p,abs_of_pos p,Wing.off (neg_nonpos.mpr p.le),Wing.bright p,
      Complex.ofReal_zero,zero_smul,add_zero]

end Neck

private theorem implicit {z : ℝ × ℝ} {f q : ℝ × ℝ → ℝ} {n : WithTop ℕ∞} {r : ℝ}
    (hn : n ≠ 0) (cf : ContDiffAt ℝ n f (z.1,q z))
    (ev : ∀ᶠ t in 𝓝 z, f (t.1,q t) = t.2) (cq : ContinuousAt q z)
    (dq : HasDerivWithinAt (fun y => q (z.1,y)) r (Iic z.2) z.2) :
    ContDiffAt ℝ n q z := by
  have d := ((cf.comp (f := (z.1,·)) (q z) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt hn).hasDerivAt
  have g := d.comp_hasDerivWithinAt z.2 dq
  have g' : HasDerivAt (fun y => f (z.1,q (z.1,y))) 1 z.2 :=
    (hasDerivAt_id z.2).congr_of_eventuallyEq
      ((continuousAt_const (y := z.1)).prodMk_nhds continuousAt_id |>.eventually ev)
  have e := (g.derivWithin (uniqueDiffWithinAt_Iic z.2)).symm.trans
    (g'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic z.2))
  let F (w : (ℝ × ℝ) × ℝ) := f (w.1.1,w.2)-w.1.2
  have c : ContDiffAt ℝ n F (z,q z) :=
    (cf.comp (f := fun w : (ℝ × ℝ) × ℝ => (w.1.1,w.2)) (z,q z)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  obtain ⟨v,-,cv,-,ve⟩ := Pair.implicitScalar hn c (d.sub_const z.2) (left_ne_zero_of_mul_eq_one e)
  refine cv.congr_of_eventuallyEq ?_
  filter_upwards [ev,(continuousAt_id.prodMk_nhds cq).eventually ve] with t et h
  exact (h.mp ((sub_eq_zero.mpr et).trans (sub_eq_zero.mpr ev.self_of_nhds).symm)).symm

/-! ## Parameter dependence -/

def root (G : ℝ → Frame) (i : Bool) (x : ℝ) := (x,(G x).c i)

def S (G : ℝ → Frame) (i : Bool) (z : ℝ × ℝ) := (G z.1).sew i z.2

def P (G : ℝ → Frame) (i : Bool) (z : ℝ × ℝ) := (G z.1).Z i z.2

namespace Path

variable [Primaries]

variable {G : ℝ → Frame} {x : ℝ} (g : Path G x)
include g

theorem on_neck (ha : ∀ᶠ t in 𝓝 x, Anchor ((G t).par i) d) :
    ∀ᶠ z in 𝓝 (root G i x), (G z.1).Neck i d z.2 := by
  have a := ha.self_of_nhds
  have c := (g.comp (v := root G i x) contDiffAt_fst)
  have cy := ((a.clear.yin_cd a.pos).comp (f := fun z : ℝ × ℝ => (G z.1).par i) (root G i x) (c.par i)).continuousAt
  filter_upwards [c.ev,continuousAt_fst.eventually ha,cy.eventually_lt continuousAt_snd a.lt,
    continuousAt_snd.eventually_lt (c.far_cd i).continuousAt (g.works.lt i)]
    with z h b l r
  exact ⟨h,b,l.le,r⟩

theorem neck (i : Bool) :
    ∃ d, ∀ᶠ z in 𝓝 (root G i x), (G z.1).Neck i d z.2 := by
  obtain ⟨d,h⟩ := (g.works.clear i).anchor
  exact ⟨d,g.on_neck ((g.par i).continuousAt.eventually h)⟩

theorem P_cont (i : Bool) : ContinuousAt (P G i) (root G i x) := by
  obtain ⟨d,n⟩ := g.neck i
  let f (z : ℝ × ℝ) := project (left ((G z.1).par i) z.2)
  have c := g.comp (v := root G i x) contDiffAt_fst
  have cl : ContinuousAt f (root G i x) := by
    have h := (g.works.clear i).success.hit.here.cont.comp
      (f := fun z : ℝ × ℝ => ((G z.1).par i,z.2)) (x := root G i x)
      ((c.par i).continuousAt.prodMk continuousAt_snd)
    have r := project_cd.continuous.continuousAt.comp h
    exact r
  intro W hW
  change W ∈ 𝓝 ((G x).Z i ((G x).c i)) at hW
  have h0 : W ∈ 𝓝 (f (root G i x)) := by rw [Z,peak] at hW; exact hW
  rw [g.works.Z_root] at hW
  change ∀ᶠ z in _, P G i z ∈ W
  filter_upwards [n,cl h0,c.late hW continuousAt_snd rfl] with z h l r
  rcases le_or_gt z.2 ((G z.1).c i) with m|m
  · rw [P,Z,sewn_left m]; exact l
  rw [P,Z,sewn_bridge m,h.works.projection]
  exact r ⟨m,h.hi⟩

end Path

namespace Path

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [Primaries]
  {G : U → Frame} {x : U} (g : Path G x)
include g

theorem goal_cd (i : Bool) :
    ContDiffAt ℝ ∞ (fun u => goal ((G u).par i)) x :=
  mol_cd.comp_contDiffAt x (g.hit_cd i).snd.snd

theorem dark_cd (a : Anchor ((G x).par i) d) :
    ContDiffAt ℝ ∞ (fun u => dark d ((G u).par i)) x :=
  a.dark_cd.comp (f := fun u => (G u).par i) x (g.par i)

theorem dark_fiber (a : Anchor ((G x).par i) d) (n : ℕ) :
    Fiber n (fun u => dark d ((G u).par i)) x :=
  (a.dark_fiber n).comp (f := fun u => (G u).par i) ((g.par i).of_le (nat_le_inf n))

theorem p_cd (i : Bool) :
    ContDiffAt ℝ ∞ (fun u => (G u).p i) x := by
  have h := g.works.clear i
  have c := h.κ_cd.comp (f := fun u => (G u).par i) x (g.par i)
  exact (c.inv h.success.κ_pos.ne').congr_of_eventuallyEq
    (g.ev.mono fun _ k => (k.clear i).hit_p)

theorem code_cd [CompleteSpace U] (a : Anchor ((G x).par i) d) {n : ℕ}
    (hn : (n:ℝ) < 2*(G x).p i) {f : U → ℝ} (cf : ContDiffAt ℝ n f x) :
    ContDiffAt ℝ n (fun u => (G u).code i d (f u)) x := by
  have le := nat_le_inf n
  have cp := (contDiffAt_const (c := (2:ℝ))).mul ((g.p_cd i).of_le le)
  have w := Complex.ofRealCLM.contDiff.comp_contDiffAt x (Wing.cd cf cp hn)
  have v := Complex.ofRealCLM.contDiff.comp_contDiffAt x (Wing.cd cf.neg cp hn)
  have m := ((mol_cd.comp_contDiffAt x (g.bright_cd i))).of_le le
  have l := ((mol_cd.comp_contDiffAt x (g.dark_cd a))).of_le le
  have r := ((Complex.ofRealCLM.contDiff.comp_contDiffAt x cf).prodMk
    ((w.smul m).add (v.smul l))).prodMk
    ((contDiffAt_const (c := (0:ℂ))).prodMk ((g.goal_cd i).of_le le))
  exact r

end Path

def Q (G : ℝ → Frame) (i : Bool) (z : ℝ × ℝ) := (G z.1).q i z.2

namespace Path

variable [Primaries] {G : ℝ → Frame} {x : ℝ} (g : Path G x)
include g

omit [Primaries] in
theorem stable (i : Bool) : (P G i (root G i x)).Stable := by
  change ((G x).Z i ((G x).c i)).Stable
  rw [g.works.Z_root]
  exact Phase.stableX (g.works.clear i).goal_fair

private theorem phase {n : ℕ} (hn : (n:ℝ) < 2*(G x).p i) (ne : (n:WithTop ℕ∞) ≠ 0) :
    ContDiffAt ℝ n (P G i) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have h0 := h.self_of_nhds
  let z := root G i x
  have c := g.P_cont i
  have cq : ContinuousAt (Q G i) z := Complex.continuous_re.continuousAt.comp c.fst.fst
  have dq : HasDerivWithinAt (fun y => Q G i (z.1,y))
      (-(base.peak ((G x).par i)).o.k) (Iic z.2) z.2 := by
    refine (h0.lip le_rfl).run.point.dq.hasDerivWithinAt.congr_of_mem ?_ self_mem_Iic
    intro t ht
    change ((G x).sew i t).o.q = _
    rw [sewn_left ht]; rfl
  have eq : P G i z = Phase.X (goal ((G x).par i)) := g.works.Z_root i
  have fair := (g.works.clear i).goal_fair
  obtain ⟨M,v,w⟩ := Phase.inverse_chart fair
  rw [← Phase.chartX fair,← eq] at w
  rw [← eq] at v
  let N (t : ℝ × ℝ) := M ((G t.1).code i d t.2)
  let f (t : ℝ × ℝ) := (G t.1).c i - (N t).Y.re
  have ev : ∀ᶠ t in 𝓝 z, N (t.1,Q G i t) = P G i t := by
    filter_upwards [h,c.eventually v] with t r e
    exact (congrArg M r.encoded.symm).trans e
  have gp := g.comp (v := (z.1,Q G i z)) contDiffAt_fst
  have le := nat_le_inf n
  have cm := (hol_real (w.mono fun _ h => h.1)).of_le le
  rw [show (P G i z).chart = _ from h0.encoded] at cm
  have cn : ContDiffAt ℝ n N (z.1,Q G i z) :=
    cm.comp (f := fun t : ℝ × ℝ => (G t.1).code i d t.2) _ (gp.code_cd h0.anchor hn contDiffAt_snd)
  have s : (N (z.1,Q G i z)).Stable := ev.self_of_nhds.symm ▸ g.stable i
  have cf : ContDiffAt ℝ n f (z.1,Q G i z) :=
    ((gp.c_cd i).of_le le).sub (cd_re ((s.cdY.of_le le).comp _ cn))
  have e : ∀ᶠ t in 𝓝 z, f (t.1,Q G i t) = t.2 := by
    filter_upwards [h,ev] with t r e
    dsimp only [f]
    rw [e]; exact r.y_eq
  have cdq := implicit ne cf e cq dq
  have m := cn.comp (f := fun t : ℝ × ℝ => (t.1,Q G i t)) z (contDiffAt_fst.prodMk cdq)
  exact m.congr_of_eventuallyEq (ev.mono fun _ e => e.symm)

omit [Primaries] in
private theorem one (i : Bool) : ((1:ℕ):ℝ) < 2*(G x).p i := by
  rw [Nat.cast_one]; rarith [g.works.p_one i]

variable {n : ℕ}

theorem P_cd (hn : (n:ℝ) < 2*(G x).p i) :
    ContDiffAt ℝ n (P G i) (root G i x) := by
  cases n with
  | zero => exact (g.phase (g.one i) (by simp)).of_le (by simp)
  | succ n => exact g.phase hn (by simp)

theorem q_cd (hn : (n:ℝ) < 2*(G x).p i) :
    ContDiffAt ℝ n (fun z => (S G i z).o.q) (root G i x) :=
  cd_re (g.P_cd hn).fst.fst

theorem k_cd (hn : (n:ℝ) < 2*(G x).p i) :
    ContDiffAt ℝ n (fun z => (S G i z).o.k) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have ck := (hol_real (x := P G i (root G i x)) (.of_forall Phase.diff_k)).of_le (nat_le_inf n)
  exact (cd_re (ck.comp _ (g.P_cd hn))).congr_of_eventuallyEq (h.mono fun _ b => b.k_eq)

theorem r_cd (hn : (n:ℝ) < 2*(G x).p i) :
    ContDiffAt ℝ n (fun z => (S G i z).o.r) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have le := nat_le_inf n
  have r := cd_re (((g.stable i).cdR.of_le le).comp _ (g.P_cd hn))
  have a := ((g.comp (v := root G i x) contDiffAt_fst).hit_cd i).of_le le
  exact (a.snd.fst.sub r).congr_of_eventuallyEq (h.mono fun _ b => b.profile.r_eq)

theorem l_cd (hn : (n:ℝ)+1 < 2*(G x).p i) :
    ContDiffAt ℝ n (fun z => (S G i z).o.l) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have r := g.r_cd (n := n+1) (i := i) (by simpa only [Nat.cast_add,Nat.cast_one])
  refine (((r.fderiv_right (by rw [Nat.cast_add_one])).clm_apply
    (contDiffAt_const (c := (0,1)))).neg).congr_of_eventuallyEq ?_
  filter_upwards [h,r.eventually (by simp)] with z b c
  have D := (c.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id _))
  have e := (b.dr.derivWithin (uniqueDiffWithinAt_Iic z.2)).symm.trans
    (D.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic z.2))
  exact neg_eq_iff_eq_neg.mp e

theorem ok (i : Bool) : ∀ᶠ z in 𝓝 (root G i x), (S G i z).Ok :=
  let ⟨_,h⟩ := g.neck i
  h.mono fun _ b => b.profile.ok

theorem a_fiber (hn : (n:ℝ) < 2*(G x).p i) :
    Fiber n (fun z => (S G i z).a) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have m := ((g.stable i).cdM.of_le (nat_le_inf n)).comp _ (g.P_cd hn)
  have f := act_fiber (g.r_cd hn).neg m.neg
    ((g.comp (v := root G i x) contDiffAt_fst).hit_fiber i n)
  exact f.congr (h.mono fun _ b => b.profile.a_eq)

end Path

/-! ## The tail and its division by q -/

private theorem wing_div {q : ℝ} (p : ℝ) (j : ℕ) (hp : 0 < p) (u v : Packet) :
    (q^j)⁻¹ • (|q| ^ p • (if 0 < q then u else v)) =
      wing q (p-j) • u + (-1:ℝ)^j • (wing (-q) (p-j) • v) := by
  rw [smul_smul,smul_smul]
  rcases lt_trichotomy q 0 with n|e|r
  · rw [ite_eq_right n.not_gt,abs_of_neg n,Wing.off n.le,zero_smul,zero_add,Wing.bright (neg_pos.mpr n),
      Real.rpow_sub (neg_pos.mpr n),Real.rpow_natCast,← mul_div_assoc]
    congr 1
    rw [eq_div_iff (pow_ne_zero _ (neg_ne_zero.mpr n.ne))]
    rw [neg_pow]
    field_simp [n.ne]
  · simp [e,Wing.zero,hp.ne']
  · rw [ite_eq_left r,abs_of_pos r,Wing.bright r,Wing.off (neg_nonpos.mpr r.le),
      Real.rpow_sub r,Real.rpow_natCast,mul_zero,zero_smul,add_zero,div_eq_inv_mul]

private def dress (s : State) := act (-s.o.r) (-(project s).L)

private def recv (s : State) (j : ℕ) := (s.o.q ^ j)⁻¹ • s.b

private theorem Neck.recv_eq [Primaries] (h : F.Neck i d y) (j : ℕ) :
    recv (F.sew i y) j =
      wing (F.q i y) (F.p i-j) • dress (F.sew i y) (F.bright i) +
      (-1:ℝ)^j • (wing (-F.q i y) (F.p i-j) • dress (F.sew i y) (dark d (F.par i))) := by
  rw [recv,h.profile.b_eq,plume,apply_ite (act _ _)]
  exact wing_div _ _ h.profile.pos _ _

/-- At the borderline, continuity uses vanishing at vacuum. -/
private theorem wing_cont {U : Type} [TopologicalSpace U] {x : U}
    {q p : U → ℝ} {b : U → Packet}
    (cq : ContinuousAt q x) (cp : ContinuousAt p x) (cb : ContinuousAt b x)
    (z : q x = 0) (h : ∀ᶠ t in 𝓝 x, 0 ≤ p t) (e : ¬ 0 < p x → b x = 0) :
    ContinuousAt (fun t => wing (q t) (p t) • b t) x := by
  by_cases a : 0 < p x
  · have c := (Wing.cont (z := (q x,p x)) a).comp (f := fun t => (q t,p t)) (cq.prodMk cp)
    exact c.smul cb
  rw [ContinuousAt,z,Wing.zero,zero_smul]
  have c := cb.tendsto.norm
  rw [e a,norm_zero] at c
  refine squeeze_zero_norm' ?_ c
  filter_upwards [h,cq.eventually (eventually_le_nhds (z.trans_lt one_pos))] with t hp l
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rcases le_or_gt (q t) 0 with n|p
  · rw [Wing.off n,abs_zero]; exact zero_le_one
  rw [Wing.bright p,abs_of_nonneg (Real.rpow_nonneg p.le _)]
  exact Real.rpow_le_one p.le l hp

namespace Path

variable [Primaries] {G : ℝ → Frame} {x : ℝ} (g : Path G x) {n : ℕ}
include g

private theorem recv_fiber {j : ℕ} (hn : (n:ℝ) + j < (G x).p i) :
    Fiber n (fun z => recv (S G i z) j) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have le := nat_le_inf n
  have sn : (n:ℝ) < 2*(G x).p i := by rarith [hn,g.works.p_one i,Nat.cast_nonneg (α := ℝ) j]
  have gp := g.comp (v := root G i x) contDiffAt_fst
  have l := (((g.stable i).cdL.of_le le).comp _ (g.P_cd sn)).neg
  have r := (g.r_cd sn).neg
  have u := act_fiber r l (gp.bright_fiber i n)
  have v := act_fiber r l (gp.dark_fiber h.self_of_nhds.anchor n)
  have q := g.q_cd sn
  have b := ((gp.p_cd i).of_le le).sub (contDiffAt_const (c := (j:ℝ)))
  have a := lt_sub_iff_add_lt.mpr hn
  have f := (u.smul (Wing.cd q b a)).add
    ((v.smul (Wing.cd q.neg b a)).smul (contDiffAt_const (c := (-1:ℝ)^j)))
  exact f.congr (h.mono fun _ k => k.recv_eq j)

private theorem recv_cont (i : Bool) :
    ContinuousAt (fun z => recv (S G i z) 1) (root G i x) := by
  obtain ⟨d,h⟩ := g.neck i
  have gp := g.comp (v := root G i x) contDiffAt_fst
  have a := h.self_of_nhds.anchor
  have le := nat_le_inf 1
  have l := (((g.stable i).cdL.of_le le).comp _ (g.P_cd (g.one i))).neg
  have r := (g.r_cd (g.one i)).neg
  have u := (act_cd le r l ((gp.bright_cd i).of_le le)).continuousAt
  have v := (act_cd le r l ((gp.dark_cd a).of_le le)).continuousAt
  have q := (g.q_cd (g.one i)).continuousAt
  have p := (gp.p_cd i).continuousAt.sub (continuousAt_const (y := ((1:ℕ):ℝ)))
  have h0 := g.works.q_root i
  have pos := gp.ev.mono fun _ k => sub_nonneg.mpr ((Nat.cast_one (R := ℝ)).trans_le (k.p_one i))
  refine ((wing_cont q p u h0 pos ?_).add ((continuousAt_const (y := (-1:ℝ)^1)).smul
    (wing_cont q.neg p v (neg_eq_zero.mpr h0) pos ?_))).congr (h.mono fun _ k => (k.recv_eq 1).symm)
  · simp only [Pi.sub_apply,Nat.cast_one,sub_pos]
    intro e
    rw [(gp.works.dim a e).1,act_zero]
  · simp only [Pi.sub_apply,Nat.cast_one,sub_pos]
    intro e
    rw [(gp.works.dim a e).2,act_zero]

theorem b_fiber (hn : (n:ℝ) < (G x).p i) :
    Fiber n (fun z => (S G i z).b) (root G i x) := by
  simpa only [recv,pow_zero,inv_one,one_smul] using
    g.recv_fiber (i := i) (j := 0) (n := n) (by simpa only [Nat.cast_zero, add_zero])

theorem sew_cd (hn : (n:ℝ) < (G x).p i) :
    ContDiffAt ℝ n (S G i) (root G i x) := by
  have sn : (n:ℝ) < 2*(G x).p i := by rarith [hn,g.works.p_one i]
  exact State.cdMk (g.q_cd sn) (g.k_cd sn) (g.r_cd sn)
    (g.l_cd (n := n) (i := i) (by rarith [hn,g.works.p_one i]))
    ((g.a_fiber sn).cd ((g.ok i).mono fun _ h => h.a.supp))
    ((g.b_fiber hn).cd ((g.ok i).mono fun _ h => h.b.supp))

theorem sew_cont (i : Bool) : ContinuousAt (S G i) (root G i x) :=
  (g.sew_cd (n := 0) (i := i) (by rw [Nat.cast_zero]; rarith [g.works.p_one i])).continuousAt

theorem high (hn : (n:ℝ) + depth n < (G x).p i) :
    State.High n (S G i) (root G i x) := by
  have l := (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) (depth n))).trans_lt hn
  exact ⟨g.ok i,g.sew_cd l,g.a_fiber (i := i) (n := n) (by rarith [l,g.works.p_one i]),
    g.recv_fiber hn⟩

theorem D_cont (i : Bool) :
    ContinuousAt (fun z => (S G i z).o.D) (root G i x) := by
  have c := g.sew_cont i
  have d := (State.D0_cont (g.ok i).self_of_nhds.zone).comp c
  refine (d.add (mass_cont (State.cR c) (g.recv_cont i))).congr ?_
  filter_upwards [g.ok i] with z h
  rw [h.D,Pi.add_apply,recv,pow_one,mass_smul,inv_pow,← div_eq_inv_mul]
  rfl

theorem low (n : ℕ) (i : Bool) : State.Low n (S G i) (root G i x) := by
  refine ⟨g.ok i,g.sew_cont i,?_,fun h => (h (g.works.q_root i)).elim⟩
  obtain ⟨H,hH,b⟩ := State.Safe.local_bd (g.recv_cont i).norm
  refine ⟨H,hH,?_⟩
  filter_upwards [g.ok i,b] with z h hz
  by_cases e : (S G i z).o.q = 0
  · rw [e,h.zero e]; simp
  rw [recv,pow_one,norm_smul,Real.norm_eq_abs,abs_inv,inv_mul_le_iff₀ (abs_pos.mpr e)] at hz
  exact hz.trans_eq (mul_comm ..)

end Path

namespace Works

variable (h : F.Works)
include h

theorem neck (a : Anchor (F.par i) d) : ∀ᶠ y in 𝓝 (F.c i), F.Neck i d y := by
  filter_upwards [eventually_ge_nhds a.lt,eventually_lt_nhds (h.lt i)] with _ l r
  exact ⟨h,a,l,r⟩

private theorem path : Path (fun _ : ℝ => F) 0 := Path.const _ h

variable [Primaries]

theorem low (n : ℕ) (i : Bool) : State.Low n (F.sew i) (F.c i) :=
  (h.path.low n i).comp (f := (0,·)) (contDiffAt_const.prodMk contDiffAt_id)

variable {n : ℕ}

theorem a_fiber (hn : (n:ℝ) < 2*F.p i) :
    Fiber n (fun y => (F.sew i y).a) (F.c i) :=
  (h.path.a_fiber hn).comp (f := (0,·)) (contDiffAt_const.prodMk contDiffAt_id)

theorem Z_cd (hn : (n:ℝ) < 2*F.p i) : ContDiffAt ℝ n (F.Z i) (F.c i) :=
  (h.path.P_cd hn).comp (f := (0,·)) (F.c i) (contDiffAt_const.prodMk contDiffAt_id)

theorem q_cd (hn : (n:ℝ) < 2*F.p i) : ContDiffAt ℝ n (F.q i) (F.c i) :=
  cd_re (h.Z_cd hn).fst.fst

theorem k_cd (hn : (n:ℝ) < 2*F.p i) : ContDiffAt ℝ n (fun y => (F.sew i y).o.k) (F.c i) :=
  (h.path.k_cd hn).comp (f := (0,·)) (F.c i) (contDiffAt_const.prodMk contDiffAt_id)

theorem f_cd (hn : (n:ℝ) < 2*F.p i) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ n (State.gas (F.sew i)) (F.c i,z) := by
  have c := h.low n i
  by_cases he : State.label (F.sew i) (F.c i,z) ∈ shelf
  · have ev := (State.branch c.cont c.ok hz he).resolve_right (fun a => a.1 (h.q_root i))
    have cq := (h.q_cd hn).comp (F.c i,z) contDiffAt_fst
    have ce := Radial.contDiffAt_energy cq contDiffAt_snd hz.ne'
    have l : ContDiffAt ℝ n (State.label (F.sew i)) (F.c i,z) := by
      unfold State.label
      simp_rw [← Real.sqrt_sq_eq_abs]
      exact (ce.pow 2).sqrt (pow_ne_zero _ (abs_pos.mp (band_pos (shelf_band he))))
    exact ((h.a_fiber hn _ (shelf_in he)).comp (f := fun r : ℝ × ℝ => (r.1, State.label (F.sew i) r))
      (F.c i,z) (contDiffAt_fst.prodMk l)).congr_of_eventuallyEq ev
  · exact contDiffAt_const.congr_of_eventuallyEq (State.local_zero c.cont c.ev hz he)

theorem sew_run (i : Bool) : State.Run (F.sew i) (F.c i) := by
  obtain ⟨d,v⟩ := (h.clear i).anchor
  have e := (h.neck v.self_of_nhds).filter_mono (nhdsWithin_le_nhds (s := {F.c i}ᶜ))
  have c := h.low 1 i
  refine State.run_zero c.ev c.cont (h.q_root i) ?_ ?_ ?_
    (c.safe.qD_zero c.ev c.cont (h.q_root i))
  · filter_upwards [e,eventually_mem_nhdsWithin] with _ b l using b.punctured l
  · filter_upwards [e,eventually_mem_nhdsWithin] with _ b l using b.run l
  · intro t ht
    have g := h.a_fiber (n := 1) (i := i) (by rw [Nat.cast_one]; rarith [h.p_one i]) t ht
    exact (g.differentiableAt (by simp)).comp (f := (F.c i,·)) t
      (differentiableAt_const _ |>.prodMk differentiableAt_id)

end Works

/-! ## Full radial solutions -/

open Sphere.Radial

def pt (F : Frame) (i : Bool) (y : ℝ) :=
  if y ≤ F.c i then base.incoming (F.par i) y else (F.bridge i y).o

def pair (F : Frame) : Pair where
  rad i := Point.radial (F.pt i)
  c := F.c
  m := F.mid
  ehi i := upper (F.par i)
  w := F.offset

variable {F : Frame} {y : ℝ} {i : Bool}

theorem Y (F : Frame) : F.pair.Y = F.sum := by
  change F.mid false + F.mid true = _
  simp only [mid,far,Bool.not_true,Bool.not_false]
  rarith

theorem end_eq (F : Frame) (i : Bool) : F.pair.Y - F.pair.c (!i) = F.far i := by rw [Y]; rfl

theorem pt_left (hy : y ≤ F.c i) : F.pt i y = base.incoming (F.par i) y := ite_eq_left hy

theorem pt_bridge (hy : F.c i < y) : F.pt i y = (F.bridge i y).o := ite_eq_right hy.not_ge

theorem Neck.pt {d} (h : F.Neck i d y) : F.pt i y = (F.sew i y).o := by
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l,sewn_left l,(h.lip l).point]
  rw [pt_bridge r,sewn_bridge r]

theorem coreAt (c : (F.pt i y).Core y) : (F.pair.rad i).CoreAt y :=
  ⟨c.q,c.k,c.R,c.l,congrFun c.f⟩

theorem near_left (hy : y < F.c i) : F.pt i =ᶠ[𝓝 y] base.incoming (F.par i) :=
  (eventually_le_nhds hy).mono fun _ => pt_left

namespace Works

variable (h : F.Works)
include h

theorem near_sew (i : Bool) : F.pt i =ᶠ[𝓝 (F.c i)] fun t => (F.sew i t).o :=
  let ⟨_,a⟩ := (h.clear i).anchor
  (h.neck a.self_of_nhds).mono fun _ b => b.pt

theorem success (i : Bool) : base.Success (F.par i) := (h.clear i).success

theorem pt_root (i : Bool) : F.pt i (F.c i) = (base.peak (F.par i)).o :=
  (pt_left le_rfl).trans (h.success i).peak_eq

theorem κ (i : Bool) : F.pair.κ i = base.κ (F.par i) := by
  change -(F.pt i (F.c i)).k = _
  rw [h.pt_root]; rfl

theorem b_eq (i : Bool) : F.pair.b i = F.p i := by rw [Pair.b,h.κ,p,(h.clear i).hit_p]

theorem live (i : Bool) : F.pair.Live ↔ (F.par i).2 ≠ 0 := by
  rw [Pair.Live,h.κ,(h.success false).live]
  exact (h.agree false i).not

theorem band (i : Bool) (e : ℝ) :
    e ∈ prim (F.par i) ↔ F.pair.Live ∧ e ∈ F.pair.Band i := by
  rw [h.live i]
  by_cases hp : (F.par i).2 = 0
  · simp [prim_empty _ hp,hp]
  rw [band_eq _ hp,and_iff_right (show (F.par i).2 ≠ 0 from hp)]
  rfl

theorem gas (i : Bool) (y : ℝ) {z : ℝ} (hz : 0 < z) :
    0 < (F.pt i y).f z ↔ F.pair.Live ∧
      (energy (F.pt i y).q z ∈ F.pair.Band i ∨ -energy (F.pt i y).q z ∈ F.pair.Band (!i)) := by
  rw [and_or_left,← h.band,← h.band]
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l,(h.success i).gas l hz,or_iff_left]
    have g := energy_pos ((h.success i).q l) hz
    intro b
    rarith [g,(prim_sub _ b).1,Real.sqrt_nonneg 3]
  rw [pt_bridge r,(h.tight i y).ok.gas_positive (h.qp i y).le hz,h.occ_a,h.occ_b]

theorem lock (i : Bool) (y : ℝ) : (F.pt i y).Lock := by
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l]; exact ((h.success i).point l).lock
  rw [pt_bridge r]; exact (h.clean i y).lock

theorem q_neg (hy : y < F.c i) : (F.pt i y).q < 0 := by
  rw [pt_left hy.le]
  exact (h.success i).q_neg hy

theorem k_neg (hy : y ≤ F.c i) : (F.pt i y).k < 0 := by
  rw [pt_left hy]
  exact ((h.success i).point hy).k

theorem q_pos (hy : F.c i < y) : 0 < (F.pt i y).q := by
  rw [pt_bridge hy]
  exact h.qp i y

theorem q_c (i : Bool) : (F.pt i (F.c i)).q = 0 := by rw [h.pt_root,(h.success i).root]

theorem q_bound (i : Bool) (hy : -6 ≤ y) : (F.pt i y).q ∈ Ioo (-20) 20 := by
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l]
    exact ⟨(h.success i).q_floor hy l, ((h.success i).q l).trans_lt (by rarith)⟩
  rw [pt_bridge r]
  exact ⟨by rarith [h.qp i y],by rarith [h.small i y]⟩

theorem q_near (hy : F.c i - 0.05 ≤ y) : -1 < (F.pt i y).q := by
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l]; exact (h.success i).q_near hy l
  rarith [h.q_pos r]

theorem l_le (i : Bool) : (F.pt i (F.c i)).l ≤ 1/2 := by
  rw [h.pt_root]; exact (h.success i).peak_interior.l_upper

theorem c_lower (i : Bool) : -3.5 < F.c i := (h.success i).c_lower

theorem core (i : Bool) (hy : y ≤ -3.5) : (F.pt i y).Core y := by
  rw [pt_left (hy.trans (h.c_lower i).le)]
  exact (h.success i).core35 hy

theorem l_opp (hy : y ∈ F.span i) :
    (F.pt (!i) (F.sum-y)).l = (F.pt i y).p / (F.pt i y).q := by
  rw [pt_bridge (F.reflect hy).1,h.matching hy,pt_bridge hy.1, State.rev_l]

variable [Primaries]

theorem pt_run (hy : y < F.far i) : Point.Run (F.pt i) y := by
  rcases lt_trichotomy y (F.c i) with l|rfl|r
  · exact ((h.success i).run l.le).congr (near_left l)
  · exact (h.sew_run i).point.congr (h.near_sew i)
  · exact (h.run ⟨r,hy⟩).point.congr ((eventually_gt_nhds r).mono fun _ => pt_bridge)

theorem paired (hy : y ∈ F.span i) : F.pair.Match i y := by
  have e : F.pt (!i) (F.pair.Y-y) = ((F.bridge i y).rev (F.offset i y)).o := by
    rw [Y,pt_bridge (F.reflect hy).1,h.matching hy]
  constructor
  · change (F.pt _ _).q = (F.pt i y).q
    rw [e,pt_bridge hy.1,State.rev_q]
  · change (F.pt _ _).k = -(F.pt i y).k
    rw [e,pt_bridge hy.1,State.rev_k]
  · change (F.pt _ _).R = _ * (F.pt i y).R
    rw [e,pt_bridge hy.1,State.rev_R]; rfl
  · rw [Y]; exact h.l_opp hy
  · intro z hz
    change (F.pt _ _).f (2 * (F.pt i y).q / z) = _ * (F.pt i y).f z
    rw [e,pt_bridge hy.1]
    exact State.rev_f _ _ (h.qp i y) (h.tight i y).ok hz
  · change HasDerivAt _ (1 / (F.pt i y).q) y
    rw [pt_bridge hy.1]; exact h.offset_deriv hy
  · rw [Y]; exact F.rev_offset i y

end Works

def fields (G : ℝ → Frame) (i : Bool) (z : ℝ × ℝ) := (G z.1).pt i z.2

namespace Path

variable [Primaries] {G : ℝ → Frame} {x : ℝ} (g : Path G x)
include g

theorem through (i : Bool) :
    fields G i =ᶠ[𝓝 (root G i x)] fun z => (S G i z).o :=
  let ⟨_,h⟩ := g.neck i
  h.mono fun _ b => b.pt

theorem high_off (hy : y < (G x).far i) (ne : y ≠ (G x).c i) (n : ℕ) :
    Point.High n (fields G i) (x,y) := by
  have gp := g.comp (v := (x,y)) contDiffAt_fst
  rcases ne.lt_or_gt with l|r
  · have e := continuousAt_snd.eventually_lt (gp.c_cd i).continuousAt l
    have a := ((g.works.clear i).high l n).comp
      (f := fun z : ℝ × ℝ => ((G z.1).par i,z.2)) (y := (x,y))
      (((gp.par i).of_le (nat_le_inf n)).prodMk contDiffAt_snd)
    exact a.congr (e.mono fun _ l => pt_left l.le)
  have e := (gp.c_cd i).continuousAt.eventually_lt continuousAt_snd r
  exact (gp.bridge_high contDiffAt_snd ⟨r,hy⟩ n).point.congr (e.mono fun _ r => pt_bridge r)

theorem pointD (hy : y < (G x).far i) :
    ContinuousAt (fun z => (fields G i z).D) (x,y) := by
  by_cases e : y = (G x).c i
  · subst y
    exact (g.D_cont i).congr (ecomp (g.through i).symm Point.D)
  exact ((g.high_off hy e 2).D le_rfl).continuousAt

theorem smooth : Pair.SmoothAt (fun s => (G s).pair) x where
  c := g.c_cd
  κ i := (((g.works.clear i).κ_cd).comp (f := fun s => (G s).par i) x (g.par i)).congr_of_eventuallyEq
    (g.ev.mono fun _ h => h.κ i)
  m := g.mid_cd
  ehi i := (contDiffAt_infty.mpr fun _ => upper_cd _).comp (f := fun s => (G s).par i) x (g.par i)
  w i y l r := (g.comp (v := (x,y)) contDiffAt_fst).offset_cd contDiffAt_snd
    ⟨l,(G x).end_eq i ▸ r⟩
  low n i y hy := by
    rw [end_eq] at hy
    refine Point.Low.lowAt (F := fun s => (G s).pt i) ?_ (show n ≤ n+2 by omega)
    by_cases e : y = (G x).c i
    · subst y
      exact (g.low _ i).point.congr (g.through i)
    exact (g.high_off hy e (n+2)).low (by omega)
  D _ _ hy := g.pointD ((G x).end_eq _ ▸ hy)
  high n i y hn hy := by
    rw [end_eq] at hy
    refine Point.High.regularAt (F := fun s => (G s).pt i) ?_ le_rfl
    by_cases e : y = (G x).c i
    · subst y
      rw [Pair.Small,g.works.b_eq] at hn
      exact (g.high (i := i) (n := n) (by
        unfold depth
        push_cast
        rarith [hn,Nat.cast_nonneg (α := ℝ) n])).point.congr (g.through i)
    exact g.high_off hy e n

end Path

namespace Works

variable [Primaries] (h : F.Works)
include h

theorem high_off (hy : y < F.far i) (ne : y ≠ F.c i) (n : ℕ) : Point.High n (F.pt i) y :=
  (h.path.high_off hy ne n).comp (f := (0,·)) (contDiffAt_const.prodMk contDiffAt_id)

theorem focus (hy : y < F.far i) : Point.Focus (F.pt i) y :=
  (h.pt_run hy).focus_cont ((h.path.pointD hy).comp (f := (0,·))
    (continuousAt_const.prodMk continuousAt_id))

/-- Looking from the opposite end, we can find arbitrarily large
positive l's. Here it suffices to obtain l > 1. -/
theorem later (hy : y < F.far i) :
    ∃ t ∈ F.span i, y < t ∧ 1 < (F.pt i t).l := by
  have g := h.pt_run (h.lt (!i))
  have e : (F.pt (!i) (F.c (!i))).q < (F.pt (!i) (F.c (!i))).p := by
    rw [Point.p,h.q_c]; simp
  have v := g.dq.continuousAt.eventually_lt g.dp.continuousAt e
  obtain ⟨z,m,c,l⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (h.lt (!i)))).and
    (((eventually_lt_nhds (lt_sub_comm.mp hy)).and v).filter_mono nhdsWithin_le_nhds)).exists
  have s : z ∈ F.span (!i) := m
  have b := F.reflect s
  have e := h.l_opp s
  rw [Bool.not_not] at b e
  exact ⟨_,b,lt_sub_comm.mp c,e.symm ▸ (one_lt_div (h.q_pos m.1)).mpr l⟩

theorem l_pos (hy : y < F.far i) : 0 < (F.pt i y).l := by
  obtain ⟨z,r,yz,l⟩ := h.later hy
  have g := upper_slope (fun t => (F.pt i t).R * (F.pt i t).l) 0 yz.le (fun t ht =>
    let b := ht.2.trans_lt r.2
    ⟨_,(h.pt_run b).dr.exp.mul (h.focus b),by
      rw [Point.dl,← Point.R]
      rarith [(F.pt i t).R_pos*(F.pt i t).D_nn]⟩)
  rw [zero_mul, sub_nonpos] at g
  exact pos_of_mul_pos_right ((mul_pos (F.pt i z).R_pos (zero_lt_one.trans l)).trans_le g)
    (F.pt i y).R_pos.le

theorem positive (hy : y < F.far i) : (F.pt i y).Positive := by
  rcases le_or_gt y (F.c i) with l|r
  · rw [pt_left l]; exact (h.success i).positive l
  have g := h.l_pos (F.reflect ⟨r,hy⟩).2
  rw [h.l_opp ⟨r,hy⟩,div_pos_iff_of_pos_right (h.q_pos r)] at g
  exact ⟨h.l_pos hy,g⟩

theorem length (i : Bool) : 1 < F.far i - F.c i := by
  obtain ⟨z,r,_,l⟩ := h.later (h.lt i)
  have g := lower_slope (fun t => (F.pt i t).l⁻¹) (-1) r.1.le (fun t ht =>
    let b := ht.2.trans_lt r.2
    let p := h.l_pos b
    ⟨_,(h.focus b).inv p.ne', by
      rw [le_div_iff₀ (sq_pos_of_pos p),Point.dl]
      rarith [(F.pt i t).D_nn]⟩)
  have e : 2 ≤ (F.pt i (F.c i)).l⁻¹ := by
    rw [← one_div, le_div_iff₀ (h.l_pos (h.lt i))]
    rarith [h.l_le i]
  rarith [e,g,inv_lt_one_of_one_lt₀ l,r.2]

theorem vac_core (v : ¬ F.pair.Live) (hy : y < F.far i) : (F.pt i y).Core y := by
  refine Point.core_extend (convex_Iio _) ?_
    ((h.c_lower i).trans (h.lt i)) (h.core i le_rfl) hy
  intro t ht
  have g := h.pt_run ht
  refine ⟨g.toRates,h.lock i t,h.positive ht,?_⟩
  ext z; by_contra n
  exact v ((h.gas i t (g.good.support _ n).1).mp
    ((g.good.nonneg z).lt_of_ne (Ne.symm n))).1

theorem vac_c (v : ¬ F.pair.Live) (i : Bool) : F.c i = -2 := by
  have c := h.vac_core v (h.lt i)
  apply mul_left_cancel₀ c.lt.ne
  rarith [c.q,h.q_c i]

theorem vac_m (v : ¬ F.pair.Live) (i : Bool) : F.mid i = -1 := by
  have s := h.seam_span i
  have e := (h.paired s).k
  rw [Y] at e
  change (F.pt (!i) _).k = -(F.pt i _).k at e
  rw [(h.vac_core v s.2).k,(h.vac_core v (F.reflect s).2).k] at e
  rw [mid,far,h.vac_c v,h.vac_c v]
  rarith [e]

theorem k_two (hy : y < F.far i) : ContDiffAt ℝ 2 (fun t => (F.pt i t).k) y := by
  by_cases v : F.pair.Live
  · by_cases e : y = F.c i
    · subst y
      have a := (h.p_iff i).mpr ((h.live i).mp v)
      exact (h.k_cd (n := 2) (i := i) (by push_cast; rarith [a])).congr_of_eventuallyEq
        (ecomp (h.near_sew i) Point.k)
    exact (h.high_off hy e 2).k
  exact (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq
    ((eventually_lt_nhds hy).mono fun _ ht => (h.vac_core v ht).k)

theorem f_two (hy : y < F.far i) {z : ℝ} (hz : 0 < z) :
    ContDiffAt ℝ 2 (fun r : ℝ × ℝ => (F.pt i r.1).f r.2) (y,z) := by
  by_cases v : F.pair.Live
  · by_cases e : y = F.c i
    · subst y
      have a := (h.p_iff i).mpr ((h.live i).mp v)
      exact (h.f_cd (n := 2) (i := i) (by push_cast; rarith [a]) hz).congr_of_eventuallyEq
        (efiber (h.near_sew i) Point.f z)
    exact (h.high_off hy e 2).f z
  exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    ((continuousAt_fst.eventually (eventually_lt_nhds hy)).mono
      fun _ ht => congrFun (h.vac_core v ht).f _)

end Works

private theorem dsmooth {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (c : ContDiffAt ℝ (n+1) f x) : ContDiffAt ℝ n (dslope f x) x := by
  have o : IsOpen {t | ContDiffAt ℝ (n+1) f t} :=
    isOpen_iff_mem_nhds.mpr fun _ c => ContDiffAt.eventually c (by simp)
  obtain ⟨K,k,h,m⟩ := exists_compact_subset o (x := x) c
  obtain ⟨S,d,e,g⟩ := PDE.exists_secant n k (fun _ hy => m hy)
  refine (((d.contDiffAt.comp x (contDiffAt_id.prodMk
    (contDiffAt_const (c := x)))).clm_apply (contDiffAt_const (c := 1)))).congr_of_eventuallyEq ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
  change _ = S (y,x) 1
  by_cases r : y = x
  · rw [r,dslope_same,g x (interior_subset h)]; rfl
  · rw [dslope_of_ne _ r,slope_def_field,e y hy x (interior_subset h),div_eq_iff (sub_ne_zero.mpr r)]
    simpa [mul_comm] using (S (y,x)).map_smul (y-x) 1

private theorem dkReg (p : Pair) (i : Bool) (n : ℕ)
    (zero : (p.rad i).q (p.c i) = 0)
    (ne : (p.rad i).k (p.c i) ≠ 0)
    (d : HasDerivAt (p.rad i).q (-(p.rad i).k (p.c i)) (p.c i))
    (ck : ContDiffAt ℝ (n+1) (p.rad i).k (p.c i))
    (cq : ContDiffAt ℝ (n+1) (p.rad i).q (p.c i)) :
    ContDiffAt ℝ n (p.kReg i) (p.c i) := by
  have a : -dslope (p.rad i).q (p.c i) (p.c i) = (p.rad i).k (p.c i) := by
    rw [dslope_same,d.deriv,neg_neg]
  refine ((dsmooth ck).div (dsmooth cq).neg (a.trans_ne ne)).congr_of_eventuallyEq
    (.of_forall fun t => ?_)
  simp only [Pi.div_apply,Pair.kReg]
  split_ifs with h
  · rw [h,dslope_same,a]
  · rw [dslope_of_ne _ h,dslope_of_ne _ h,slope_def_field,slope_def_field,
      zero,sub_zero,← neg_div,div_div_div_cancel_right₀ (sub_ne_zero.mpr h)]

namespace Works

variable [Primaries] (h : F.Works)
include h

theorem valid_of_packets (t : ∀ i, F.pair.Tail i) (tr : ∀ i, F.pair.Transverse i) :
    F.pair.Valid where
  frozen i y r :=
    let l := (F.end_eq i ▸ r : y < F.far i)
    (h.pt_run l).frozen (h.lock i y) (h.positive l)
  dl i y r := h.focus (F.end_eq i ▸ r)
  core i _ hy := coreAt (h.core i hy)
  matching i _ l r := h.paired ⟨l,F.end_eq i ▸ r⟩
  c_lower := h.c_lower
  m_lower i := by
    change F.c i + 0.5 < F.mid i
    rw [mid]
    darith [h.length i]
  l_le i := (h.l_le i).trans (by darith)
  κ_pos i := by rw [h.κ]; exact (h.success i).κ_pos
  κ_le i := by rw [h.κ]; exact (h.success i).κ_le
  k_neg _ _ l := h.k_neg l
  q_neg _ _ l := h.q_neg l
  q_c := h.q_c
  q_pos _ _ l _ := h.q_pos l
  q_bound i _ l _ := h.q_bound i l
  q_near _ _ l _ := h.q_near l
  ehi_bounds _ := ⟨upper_lo _,upper_lt _⟩
  live i := by rw [h.κ,(h.success i).live,h.live i]
  gas i y _ _ hz := h.gas i y hz
  vacuum v i := ⟨h.vac_c v i,h.vac_m v i,fun _ r => coreAt (h.vac_core v (F.end_eq i ▸ r))⟩
  smooth := h.path.smooth
  k_two i _ r := h.k_two (F.end_eq i ▸ r)
  f_two i _ r _ hz := h.f_two (F.end_eq i ▸ r) hz
  kReg i n hn := by
    have s : ((n+1:ℕ):ℝ) < 2 * F.p i := by
      rcases hn with rfl|l
      · rw [zero_add,Nat.cast_one]; rarith [h.p_one i]
      rw [Pair.Small,h.b_eq] at l
      rw [Nat.cast_add_one]; rarith [l,Nat.cast_nonneg (α := ℝ) n]
    refine dkReg _ _ _ (h.q_c i) (h.k_neg le_rfl).ne (h.pt_run (h.lt i)).dq ?_ ?_ <;>
      rw [← Nat.cast_add_one]
    · exact (h.k_cd s).congr_of_eventuallyEq (ecomp (h.near_sew i) Point.k)
    · exact (h.q_cd s).congr_of_eventuallyEq (ecomp (h.near_sew i) Point.q)
  tail := t
  transverse := tr

end Works
end Frame

end

/-!
## Gas in the horizon phase chart

Formula for the first-order jet on each branch (in fact holomorphic in
the data, to be used on spectral arcs). The fixed invariants feed in
through values and energy derivatives of packets. Powers are factored
out, so all other operations are regular.

This also completes the two-sided radial construction for matched pairs.
-/

open Sphere Sphere.Shooting
open Sphere.Radial

namespace Probe

abbrev Jet := ℂ × ℂ

/-- Energy together with evaluation functionals (and derivative).
Kept together to have holomorphic formulas on both spectral arcs
and in the real problem. -/
abbrev Test := ℂ × Mass × Mass

def point (e : ℝ) : Test := (e,dirac e,deriv dirac e)

def jet (a : Packet) (e : ℝ) : Jet := (band.lift a e, deriv (fun t => (band.lift a t : ℂ)) e)

def boost (r : ℂ) (f : Disk) (t : Test) := Complex.exp (r + t.2.1 f /2)

def twist (r : ℂ) (f : Disk) (t : Test) (j : Jet) : Jet :=
  (j.1 * boost r f t, (j.2 + j.1 * t.2.2 f /2) * boost r f t)

theorem diff_twist {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] {x : U}
    {r : U → ℂ} {f : U → Disk} {t : U → Test} {j : U → Jet}
    (dr : DifferentiableAt ℂ r x) (df : DifferentiableAt ℂ f x)
    (dt : DifferentiableAt ℂ t x) (dj : DifferentiableAt ℂ j x) :
    DifferentiableAt ℂ (fun u => twist (r u) (f u) (t u) (j u)) x := by
  have m := dt.snd.fst.clm_apply df
  have d := dt.snd.snd.clm_apply df
  simp only [twist, boost, div_eq_mul_inv]
  have db := (dr.add (m.mul (differentiableAt_const (2:ℂ)⁻¹))).cexp
  exact (dj.fst.mul db).prodMk ((dj.snd.add ((dj.fst.mul d).mul
    (differentiableAt_const (2:ℂ)⁻¹))).mul db)

variable {a : Packet} {e : ℝ} {f : Disk}

theorem boost_point (r : ℝ) (h : mirror f = f) (e : ℝ) :
    boost r f (point e) = gain r f e := by
  rw [gain,Complex.ofReal_exp,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,dirac_real _ h]
  rfl

theorem lift_act (r : ℝ) (h : mirror f = f) (ha : Supported a) (e : ℝ) :
    (band.lift (act r f a) e : ℂ) = band.lift a e * boost r f (point e) := by
  rw [boost_point _ h,← Complex.ofReal_mul,Complex.ofReal_inj]
  by_cases he : e ∈ shelf
  · have m := shelf_band he
    let z : band.S := ⟨e,m⟩
    change band.lift _ z = band.lift _ z * _
    rw [band.lift_val,band.lift_val]
    exact act_eval ..
  · have s : Supported (act r f a) := ha.mul _
    rw [s.lift he,ha.lift he,zero_mul]

theorem jet_act (r : ℝ) (h : mirror f = f) (ha : Supported a)
    (d : DifferentiableAt ℝ (band.lift a) e) :
    jet (act r f a) e = twist r f (point e) (jet a e) := by
  refine Prod.ext (lift_act r h ha e) ?_
  let L := (ContinuousLinearMap.apply ℂ ℂ f).restrictScalars ℝ
  have g : HasDerivAt (fun z => boost r f (point z))
      (boost r f (point e) * ((point e).2.2 f / 2)) e := by
    have v := L.hasFDerivAt.comp_hasDerivAt e (dirac_cd.differentiable (by simp) e).hasDerivAt
    exact ((v.div_const 2).const_add (r:ℂ)).cexp
  have j := d.hasDerivAt.ofReal_comp
  have j' : HasDerivAt (fun z => (band.lift a z : ℂ)) (jet a e).2 e :=
    j.differentiableAt.hasDerivAt
  refine (((j'.mul g).congr_of_eventuallyEq (.of_forall (lift_act r h ha))).congr_deriv ?_).deriv
  change _ + (jet a e).1 * _ = (_ + _)*(boost r f (point e))
  ring

theorem jet_smul (w : ℝ) (a : Packet) (e : ℝ) : jet (w • a) e = (w:ℂ) • jet a e := by
  have g : (fun z => (band.lift (w • a) z : ℂ)) = fun z => (w:ℂ) * (band.lift a z : ℂ) :=
    funext fun _ => Complex.ofReal_mul ..
  rw [jet,g,deriv_const_mul_field]
  exact Prod.ext (congrFun g _) rfl

def Soft (a : Packet) : Prop := Supported a ∧ ContDiff ℝ ∞ (band.lift a)

theorem Soft.diff (h : Soft a) (e : ℝ) : DifferentiableAt ℝ (band.lift a) e :=
  h.2.differentiable (by simp) e

theorem Soft.jet_cd (h : Soft a) : ContDiff ℝ ∞ (jet a) := by
  have c := Complex.ofRealCLM.contDiff.comp h.2
  exact c.prodMk (contDiff_infty_iff_deriv.mp c).2

theorem point_cd : ContDiff ℝ ∞ point :=
  Complex.ofRealCLM.contDiff.prodMk
    (dirac_cd.prodMk (contDiff_infty_iff_deriv.mp dirac_cd).2)

theorem soft_here {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {x : U} {a : U → Packet}
    (ha : ∀ n : ℕ, Fiber n a x) (s : Supported (a x)) : Soft (a x) := by
  refine ⟨s,contDiff_infty.mpr fun n => contDiff_iff_contDiffAt.mpr fun e => ?_⟩
  have h : Fiber n (fun _ : ℝ => a x) e := (ha n).comp (f := fun _ => x) contDiffAt_const
  exact (h.all (.of_forall fun _ => s) e).comp (f := (e,·)) e (contDiffAt_const.prodMk contDiffAt_id)

-- Holomorphic gas formula

def tri (q k e : ℂ) (j : Jet) : Seed.G :=
  let d := Kernel.root q e
  let z := d * j.2
  (j.1, (j.1 + k*z)/((e+d)*d), z)

/-- Here the middle component will represent `-q*fy`. -/
def trailing (q k e : ℂ) (j : Jet) : Seed.G :=
  let d := Kernel.root q e
  let z := -d * j.2
  (j.1, -(j.1 + k*z)*(e+d)/(2*d), z)

theorem trailing_smul (q k e : ℂ) (j : Jet) (c : ℂ) :
    trailing q k e (c • j) = c • trailing q k e j := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
    simp only [trailing, Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- Input data for evaluating normalized gas formulas: phase,
horizon log-radius, energy test, jet of the corresponding invariant packet. -/
abbrev Data := Phase × ℂ × Test × Jet

def ahead (w : Data) : Seed.G :=
  tri w.1.q w.1.k w.2.2.1.1
    (twist (-(w.2.1 - w.1.R)) (-w.1.M) w.2.2.1 w.2.2.2)

def behind (w : Data) : Seed.G :=
  trailing w.1.q w.1.k w.2.2.1.1
    (twist (-(w.2.1 - w.1.R)) (-w.1.L) w.2.2.1 w.2.2.2)

structure Zone (w : Data) : Prop where
  stable : w.1.Stable
  energy : w.2.2.1.1 ∈ Plate.D

namespace Zone

variable {w : Data} (h : Zone w)
include h

theorem ev : ∀ᶠ t in 𝓝 w, Zone t := by
  filter_upwards [continuousAt_fst.eventually h.stable.near,
    continuousAt_snd.snd.fst.fst.eventually (Metric.isOpen_ball.mem_nhds h.energy)]
    with _ s e using ⟨s,e⟩

theorem diff : DifferentiableAt ℂ ahead w ∧ DifferentiableAt ℂ behind w := by
  have s : DifferentiableAt ℂ Prod.snd w := differentiableAt_snd
  have f : DifferentiableAt ℂ Prod.fst w := differentiableAt_fst
  have k := (Phase.diff_k w.1).comp w f
  have b := (s.fst.sub (h.stable.diffR.comp w f)).neg
  have a := diff_twist b (h.stable.diffM.comp w f).neg s.snd.fst s.snd.snd
  have l := diff_twist b (h.stable.diffL.comp w f).neg s.snd.fst s.snd.snd
  have q := h.stable.ok
  have m := Plate.sub h.energy
  have e := s.snd.fst.fst
  have d := (Kernel.diff_root q m).comp (f := fun v : Data => (v.1.q,v.2.2.1.1)) w
    (f.fst.fst.prodMk e)
  have p := e.add d
  have n := Kernel.root_ne q m
  have u := d.mul a.snd
  have v := d.neg.mul l.snd
  have y := (a.fst.add (k.mul u)).mul ((p.mul d).inv (mul_ne_zero (Kernel.plus_ne q m) n))
  have z := (((l.fst.add (k.mul v)).neg).mul p).mul
    (((differentiableAt_const (2:ℂ)).mul d).inv (mul_ne_zero (by norm_num) n))
  have ht := a.fst.prodMk (y.prodMk u)
  have hb := l.fst.prodMk (z.prodMk v)
  unfold ahead behind
  simp only [tri,trailing,div_eq_mul_inv]
  exact ⟨ht,hb⟩

theorem cd_ahead : ContDiffAt ℝ ∞ ahead w :=
  hol_real (h.ev.mono fun _ g => g.diff.1)

theorem cd_behind : ContDiffAt ℝ ∞ behind w :=
  hol_real (h.ev.mono fun _ g => g.diff.2)

end Zone

structure Line (p : ℝ → Point) (y : ℝ) (s : State) : Prop where
  ray : Point.Ray p y
  pt : p y = s.o
  good : Kernel.Good s.o.q

variable {p : ℝ → Point} {y z : ℝ} {s : State}

namespace Line

variable (h : Line p y s)
include h

theorem valA (he : e ∈ strip) :
    (p y).f (plus s.o.q e) = band.lift s.a e := by
  have b := strip_pos he
  have d := strip_sq he h.good
  rw [h.pt,s.f_eq (plus_pos _ b),energy_plus b d.le]
  dsimp only
  rw [ite_eq_right b.not_gt,plus,ite_eq_left (lt_add_of_pos_right _ (disc_pos d))]

theorem valB (hq : s.o.q ≠ 0) (he : e ∈ strip) :
    (p y).f |minus s.o.q e| = band.lift s.b e := by
  have b := strip_pos he
  have d := strip_sq he h.good
  rw [h.pt,s.f_eq (abs_pos.mpr (minus_ne hq b))]
  rcases abs_choice (minus s.o.q e) with g|g
  · rw [g,energy_minus hq b d.le]
    have l : minus s.o.q e < e := sub_lt_self _ (disc_pos d)
    dsimp only
    rw [ite_eq_right b.not_gt,ite_eq_right l.not_gt]
  · rw [g,energy_neg,energy_minus hq b d.le]
    dsimp only
    rw [ite_eq_left (neg_neg_of_pos b),neg_neg]

theorem y_law (hz : 0 < z) :
    (Seed.gas p y z).1 + s.o.k * (Seed.gas p y z).2.2 =
      (↑(z^2 / 2 + s.o.q : ℝ) : ℂ) * (Seed.gas p y z).2.1 := by
  have v := h.ray.trans z hz
  rw [← h.pt]
  rw [dir_split] at v
  change _ * Pair.fy (Point.radial p) y z + _ * Pair.fz (Point.radial p) y z = _ at v
  simp only [Seed.gas]
  norm_cast
  rarith [v]

private theorem z_law {a : Packet} {f : ℝ → ℝ} {d : ℝ}
    (hz : 0 < f e) (dne : d ≠ 0)
    (df : HasDerivAt f (f e / d) e)
    (ev : ∀ᶠ t in 𝓝 e, (p y).f (f t) = band.lift a t) :
    (Seed.gas p y (f e)).2.2 = d * (jet a e).2 := by
  have g := dir_pair (h.ray.diff (f e) hz) (hasDerivAt_const e y) df
  rw [dir_split,zero_mul,zero_add] at g
  have m : HasDerivAt (band.lift a) (f e / d * Pair.fz (Point.radial p) y (f e)) e :=
    g.congr_of_eventuallyEq (ev.mono fun _ h => h.symm)
  simp only [Seed.gas,jet,m.ofReal_comp.deriv,← Complex.ofReal_mul,← mul_assoc,mul_div_cancel₀ _ dne]

theorem zA (he : e ∈ strip) :
    (Seed.gas p y (plus s.o.q e)).2.2 = disc s.o.q e * (jet s.a e).2 := by
  have b := strip_pos he
  have d := strip_sq he h.good
  refine h.z_law (f := plus s.o.q) (plus_pos _ b) (disc_pos d).ne' ?_
    (eventually_of_mem (isOpen_Ioo.mem_nhds he) fun _ => h.valA)
  simpa using deriv_plus (hasDerivAt_const e s.o.q) (hasDerivAt_id' _) d

theorem zB (hq : s.o.q ≠ 0) (he : e ∈ strip) :
    (Seed.gas p y |minus s.o.q e|).2.2 = -(disc s.o.q e : ℂ) * (jet s.b e).2 := by
  have b := strip_pos he
  have d := strip_sq he h.good
  rw [← Complex.ofReal_neg]
  refine h.z_law (f := fun t => |minus s.o.q t|) (abs_pos.mpr (minus_ne hq b))
    (neg_ne_zero.mpr (disc_pos d).ne') ?_
    (eventually_of_mem (isOpen_Ioo.mem_nhds he) fun _ => h.valB hq)
  have g : HasDerivAt (minus s.o.q) (minus s.o.q e / -disc s.o.q e) e := by
    simpa [neg_div,div_neg] using deriv_minus (hasDerivAt_const e s.o.q) (hasDerivAt_id' _) d
  rcases (minus_ne hq b).lt_or_gt with n|r
  · rw [abs_of_neg n,neg_div]
    exact g.neg.congr_of_eventuallyEq ((g.continuousAt.eventually
      (eventually_lt_nhds n)).mono fun _ => abs_of_neg)
  · rw [abs_of_pos r]
    exact g.congr_of_eventuallyEq ((g.continuousAt.eventually
      (eventually_gt_nhds r)).mono fun _ => abs_of_pos)

theorem formulaA (he : e ∈ strip) :
    Seed.gas p y (plus s.o.q e) = tri s.o.q s.o.k e (jet s.a e) := by
  have d := strip_sq he h.good
  have b := plus_pos s.o.q (strip_pos he)
  have k : plus s.o.q e ^ 2 / 2 + s.o.q = plus s.o.q e * disc s.o.q e := by
    rw [plus]; rarith [disc_sq d.le]
  rw [tri,strip_root he h.good,← Complex.ofReal_add,← plus]
  have v : (Seed.gas p y (plus s.o.q e)).1 = (jet s.a e).1 := congrArg Complex.ofReal (h.valA he)
  rw [← v,← h.zA he,h.y_law b,k,← Complex.ofReal_mul,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (mul_pos b (disc_pos d)).ne')]

end Line

def weighted (q : ℝ) (g : Seed.G) : Seed.G := (g.1,-(q:ℂ)*g.2.1,g.2.2)

theorem Line.formulaB (h : Line p y s) (hq : s.o.q ≠ 0) (he : e ∈ strip) :
    weighted s.o.q (Seed.gas p y |minus s.o.q e|) = trailing s.o.q s.o.k e (jet s.b e) := by
  have d := strip_sq he h.good
  have b := abs_pos.mpr (minus_ne hq (strip_pos he))
  have k : (|minus s.o.q e| ^ 2 / 2 + s.o.q) * plus s.o.q e = s.o.q * (2 * disc s.o.q e) := by
    have g : minus s.o.q e ^ 2 / 2 + s.o.q = -(minus s.o.q e * disc s.o.q e) := by
      rw [minus]; rarith [disc_sq d.le]
    rw [sq_abs,g]
    rarith [plus_mul_minus d.le * disc s.o.q e]
  have v : (Seed.gas p y |minus s.o.q e|).1 = (jet s.b e).1 := congrArg Complex.ofReal (h.valB hq he)
  rw [trailing,strip_root he h.good,← Complex.ofReal_add,← plus,← v,
      ← h.zB hq he,h.y_law b,weighted]
  have e' := congrArg Complex.ofReal k
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] at e'
  simp only [Prod.mk.injEq,true_and,and_true]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (disc_pos d).ne'))]
  linear_combination (Seed.gas p y |minus s.o.q e|).2.1 * e'

def feed (r : ℝ) (a : Packet) (z : Phase) (e : ℝ) : Data := (z,r,point e,jet a e)

theorem feed_zone {z : Phase} (r : ℝ) (a : Packet) (h : z.Stable) (he : e ∈ strip) :
    Zone (feed r a z e) := ⟨h,plate_real he⟩

theorem feed_cd (r : ℝ) {a : Packet} (ha : Soft a) :
    ContDiff ℝ ∞ (Function.uncurry (feed r a)) :=
  contDiff_fst.prodMk (contDiff_const.prodMk
    ((point_cd.comp contDiff_snd).prodMk (ha.jet_cd.comp contDiff_snd)))

end Probe

open Probe

namespace Profile

variable {s : State} {y : ℝ} {a : Head} {b : Packet} {p : ℝ → Point} {e : ℝ}
    (h : Profile s y a b)
include h

theorem R_real : (a.2.1:ℂ) - (project s).R = s.o.r := by
  have e := h.stable.R_bar
  rw [projected_bar] at e
  rw [h.r_eq,Complex.ofReal_sub,ofReal_full e.symm]

theorem ahead_eq (l : Line p y s) (ha : Soft a.2.2) (he : e ∈ strip) :
    Seed.gas p y (plus s.o.q e) = ahead (feed a.2.1 a.2.2 (project s) e) := by
  rw [l.formulaA he,ahead,feed]
  dsimp only
  rw [projected_q,h.k h.lock,h.R_real,h.a_eq]
  rw [jet_act _ (by rw [map_neg,h.real_M]) ha.1 (ha.diff e),Complex.ofReal_neg]
  rfl

theorem behind_eq (l : Line p y s) (hb : Soft b) (hq : s.o.q ≠ 0) (he : e ∈ strip) :
    weighted s.o.q (Seed.gas p y |minus s.o.q e|) =
      (↑(|s.o.q| ^ a.p) : ℂ) • behind (feed a.2.1 b (project s) e) := by
  rw [l.formulaB hq he,behind,feed]
  dsimp only
  rw [projected_q,h.k h.lock,h.R_real,h.b_eq,jet_smul,trailing_smul]
  rw [jet_act _ (by rw [map_neg,h.real_L]) hb.1 (hb.diff e),Complex.ofReal_neg]
  rfl

end Profile

variable {p : Plane} {d : ℝ}

theorem Clear.soft [Primaries] (h : Clear p) : Soft (hit p).2.2 :=
  soft_here (a := fun x => (hit x).2.2) (x := p) h.hit_fiber h.hit_nice.supp

theorem Anchor.soft [Primaries] (h : Anchor p d) : Soft (dark d p) :=
  soft_here h.dark_fiber h.dark_nice.supp

namespace Frame

variable {F : Frame} {i : Bool} {y e : ℝ}

theorem Works.soft [Primaries] (h : F.Works) (i : Bool) : Soft (F.bright i) :=
  soft_here (a := fun _ => F.bright i) (x := (0:ℝ)) ((Path.const (0:ℝ) h).bright_fiber i) (h.bright_nice i).supp

theorem Neck.line [Primaries] (h : F.Neck i d y) : Line (F.pt i) y (F.sew i y) :=
  ⟨(h.works.pt_run h.hi).ray,h.pt,h.profile.good⟩

def realColumn (c : Seed.G) := (c.1.re,c.2.1.re,c.2.2.re)

private theorem realColumn_cd : ContDiff ℝ ∞ realColumn := by
  have r : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  exact (r.comp contDiff_fst).prodMk ((r.comp contDiff_snd.fst).prodMk (r.comp contDiff_snd.snd))

namespace Works

private def triple (p q : ℝ) := (q,wing q (2*p),wing (-q) (2*p))

private def record (F : Frame) (i : Bool) (d : ℝ) (t : ℝ × ℝ × ℝ) : Phase :=
  (((t.1:ℂ), (t.2.1:ℂ) • mol (F.bright i) + (t.2.2:ℂ) • mol (dark d (F.par i))),0,goal (F.par i))

private theorem record_cd (F : Frame) (i : Bool) (d : ℝ) : ContDiff ℝ ∞ (record F i d) := by
  have c : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
  exact ((c.comp contDiff_fst).prodMk
      (((c.comp contDiff_snd.fst).smul contDiff_const).add
        ((c.comp contDiff_snd.snd).smul contDiff_const))).prodMk contDiff_const

theorem transverse [Primaries] (h : F.Works) (i : Bool) : F.pair.Transverse i := by
  have c := h.clear i
  obtain ⟨M,v,w⟩ := Phase.inverse_chart c.goal_fair
  obtain ⟨d,a⟩ := c.anchor
  let K := triple (F.p i) ∘ F.q i
  let T := M ∘ record F i d
  let P := feed (hit (F.par i)).2.1 (hit (F.par i)).2.2
  have sn : ((0:ℕ):ℝ) < 2*F.p i := by rw [Nat.cast_zero]; rarith [h.p_one i]
  have cq := h.q_cd sn
  have cz := (h.Z_cd sn).continuousAt
  have ck : ContDiffAt ℝ (0:ℕ) K (F.c i) :=
    cq.prodMk ((Wing.cd cq contDiffAt_const sn).prodMk (Wing.cd cq.neg contDiffAt_const sn))
  rw [← Phase.chartX c.goal_fair, ← h.Z_root] at w
  rw [← h.Z_root] at v
  have cm : ∀ᶠ z in 𝓝 (F.Z i (F.c i)), ContDiffAt ℝ ∞ M z.chart := by
    have st := (h.neck a.self_of_nhds).self_of_nhds.profile.stable
    exact st.diff_chart.continuousAt.eventually
      (w.eventually_nhds.mono fun _ g => hol_real (g.mono fun _ t => t.1))
  refine ⟨K,fun z => realColumn (ahead (P (T z.1) z.2)),?_⟩
  filter_upwards [ck.eventually (by simp),h.neck a.self_of_nhds,
    cz.eventually v,cz.eventually cm] with y cy n m cm
  have e : (F.Z i y).chart = record F i d (K y) := n.encoded
  rw [e] at cm m
  have t : T (K y) = F.Z i y := m
  have ct := cm.comp _ (record_cd F i d).contDiffAt
  refine ⟨cy.continuousAt,fun b hb => ⟨?_,?_⟩⟩
  · have z : Zone (P (T (K y)) b) := by rw [t]; exact feed_zone _ _ n.profile.stable hb
    have cp := (feed_cd (hit (F.par i)).2.1 c.soft).comp_contDiffAt _
      ((ct.comp (K y,b) contDiffAt_fst).prodMk contDiffAt_snd)
    exact realColumn_cd.comp_contDiffAt _
      (z.cd_ahead.comp (f := fun z => P (T z.1) z.2) (K y,b) cp)
  · have q : (F.pair.rad i).q y = (F.sew i y).o.q := congrArg Point.q n.pt
    rw [t,q]
    exact congrArg realColumn (n.profile.ahead_eq n.line c.soft hb).symm

end Works

private theorem middle {q c v p u : ℝ} (hq : 0 < c * q) (hc : |c|=1)
    (e : -q * v = |q| ^ p * u) : v = |q| ^ (p-1) * (-c * u) := by
  have a := (abs_of_pos hq).symm
  rw [abs_mul,hc,one_mul] at a
  have l : q ≠ 0 := right_ne_zero_of_mul hq.ne'
  apply mul_left_cancel₀ (neg_ne_zero.mpr l)
  rw [e,Real.rpow_sub (abs_pos.mpr l),Real.rpow_one]
  field_simp [abs_ne_zero.mpr l]
  rw [← a]; ring

def cargo (F : Frame) (i : Bool) (d c : ℝ) :=
  if 0 < c then F.bright i else dark d (F.par i)

private def dust (F : Frame) (i : Bool) (d c : ℝ) (r : ℝ × ℝ) :=
  let v := realColumn (behind (feed (hit (F.par i)).2.1 (F.cargo i d c) (F.Z i r.1) r.2))
  (v.1, -c*v.2.1,v.2.2)

theorem Works.cargo_soft [Primaries] (h : F.Works) (a : Anchor (F.par i) d) (c : ℝ) :
    Soft (F.cargo i d c) := by
  rw [cargo]; split
  · exact h.soft i
  · exact a.soft

private theorem Neck.dust_eq [Primaries] (h : F.Neck i d y) {c : ℝ}
    (he : e ∈ strip) (hq : 0 < c * F.q i y) (hc : |c| = 1) :
    let g := F.pair.rad i
    let z := Pair.zTail (g.q y) e
    let v := F.dust i d c (y,e)
    g.f y z = |g.q y| ^ F.p i * v.1 ∧
    Pair.fy g y z = |g.q y| ^ (F.p i-1) * v.2.1 ∧
    z * Pair.fz g y z = |g.q y| ^ F.p i * v.2.2 := by
  have q : (F.pair.rad i).q y = (F.sew i y).o.q := congrArg Point.q h.pt
  have p := h.profile
  have e : F.plume i d y = F.cargo i d c := by
    rcases mul_pos_iff.mp hq with ⟨a,b⟩|⟨a,b⟩
    · rw [plume,cargo,ite_eq_left b,ite_eq_left a]
    · rw [plume,cargo,ite_eq_right b.not_gt,ite_eq_right a.not_gt]
  rw [e] at p
  have v := congrArg realColumn
    (p.behind_eq h.line (h.works.cargo_soft h.anchor c) (right_ne_zero_of_mul hq.ne') he)
  simp only [weighted,Seed.gas, realColumn, Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
    neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.ofReal_re,Prod.mk.injEq] at v
  dsimp only
  rw [q]
  exact ⟨v.1,middle hq hc (by rw [neg_mul]; exact v.2.1),v.2.2⟩

namespace Works

private theorem dust_cd [Primaries] (h : F.Works) (a : Anchor (F.par i) d) (c : ℝ)
    {n : ℕ} (hn : (n:ℝ) < 2*F.p i) (he : e ∈ strip) :
    ContDiffAt ℝ n (F.dust i d c) (F.c i,e) := by
  have st : (F.Z i (F.c i)).Stable := by
    rw [h.Z_root]; exact Phase.stableX (h.clear i).goal_fair
  let r := (hit (F.par i)).2.1
  have z := feed_zone r (F.cargo i d c) st he
  have le := nat_le_inf n
  have f := ((feed_cd r (h.cargo_soft a c)).of_le le).comp_contDiffAt _
    (((h.Z_cd hn).comp (F.c i,e) contDiffAt_fst).prodMk contDiffAt_snd)
  have b := (z.cd_behind.of_le le).comp (f := fun t : ℝ × ℝ =>
    feed r (F.cargo i d c) (F.Z i t.1) t.2) (F.c i,e) f
  have v := (realColumn_cd.of_le le).comp_contDiffAt _ b
  exact v.fst.prodMk ((contDiffAt_const.mul v.snd.fst).prodMk v.snd.snd)

private theorem cap : Icc (1.6:ℝ) 1.9 ⊆ strip :=
  Icc_subset_Ioo (by darith) (by darith)

private theorem bd {x q p B u : ℝ} (eq : x = |q| ^ p * u) (b : ‖u‖ ≤ B) :
    |x| ≤ B * |q| ^ p := by
  have h := Real.rpow_nonneg (abs_nonneg q) p
  rw [eq,abs_mul,abs_of_nonneg h,mul_comm]
  exact mul_le_mul_of_nonneg_right b h

private theorem part {σ c : ℝ} (hc : |c|=1) (hs : ∀ q, 0 < σ*q ↔ 0 < c*q)
    {p : ℝ} {j n : ℕ} {g : Radial} {f : ℝ → ℝ → ℝ} {z : ℝ × ℝ} {u : ℝ × ℝ → ℝ}
    (cq : ContDiffAt ℝ n (fun r : ℝ × ℝ => g.q r.1) z)
    (cu : ContDiffAt ℝ n u z)
    (hn : (n:ℝ) < p - j)
    (ev : ∀ᶠ r in 𝓝 z, 0 < c * g.q r.1 →
      f r.1 (Pair.zTail (g.q r.1) r.2) = |g.q r.1| ^ p * u r) :
    ContDiffAt ℝ n (Function.uncurry (Pair.tailPart g f σ j)) z := by
  refine ((Wing.cd ((contDiffAt_const (c := c)).mul cq) contDiffAt_const hn).mul cu).congr_of_eventuallyEq ?_
  filter_upwards [ev] with r e
  simp only [Function.uncurry,Pair.tailPart,hs]
  split_ifs with q
  · have v := (abs_of_pos q).symm
    rw [abs_mul,hc,one_mul] at v
    rw [e q,Wing.bright q,v,Real.rpow_sub (v ▸ q),Real.rpow_natCast, div_mul_eq_mul_div]
  · rw [Wing.off (not_lt.mp q),zero_mul]

private theorem sign_cut {σ : ℝ} (n : σ ≠ 0) : ∃ c : ℝ, |c| = 1 ∧ ∀ q, 0 < σ*q ↔ 0 < c*q := by
  rcases n.lt_or_gt with l|r
  · exact ⟨-1,by simp, fun _ => by rw [mul_pos_iff]; simp [l,l.not_gt]⟩
  · exact ⟨1,by simp, fun _ => by rw [mul_pos_iff]; simp [r,r.not_gt]⟩

private theorem part_zero {g : Radial} {f : ℝ → ℝ → ℝ} {j n : ℕ} {z : ℝ × ℝ} :
    ContDiffAt ℝ n (Function.uncurry (Pair.tailPart g f 0 j)) z := by
  refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq (.of_forall fun _ => ?_)
  simp [Function.uncurry,Pair.tailPart]

variable [Primaries]

theorem tail (h : F.Works) (i : Bool) : F.pair.Tail i := by
  obtain ⟨d,k⟩ := (h.clear i).anchor
  have a := k.self_of_nhds
  constructor
  · have hn : ((0:ℕ):ℝ) < 2*F.p i := by rw [Nat.cast_zero]; rarith [h.p_one i]
    obtain ⟨B,-,v⟩ := bd_compact isCompact_Icc (fun _ he =>
      (h.dust_cd a 1 hn (cap he)).continuousAt.prodMk (h.dust_cd a (-1) hn (cap he)).continuousAt)
    rw [h.b_eq]
    refine ⟨B,?_⟩
    filter_upwards [h.neck a,v] with y n w q e he
    have m : F.q i y ≠ 0 := (congrArg Point.q n.pt).symm.trans_ne q
    obtain ⟨c,r,l,b⟩ : ∃ c : ℝ, |c| = 1 ∧ 0 < c * F.q i y ∧ ‖F.dust i d c (y,e)‖ ≤ B := by
      rcases m.lt_or_gt with l|l
      · exact ⟨-1,by simp, by simp [l],(norm_snd_le _).trans (w _ he)⟩
      · exact ⟨1,by simp, by simp [l],(norm_fst_le _).trans (w _ he)⟩
    obtain ⟨v,p,r⟩ := n.dust_eq (cap he) l r
    have b' := (norm_snd_le _).trans b
    exact ⟨bd v ((norm_fst_le _).trans b), bd p ((norm_fst_le _).trans b'), bd r ((norm_snd_le _).trans b')⟩
  · intro σ j n p e he
    by_cases l : σ = 0
    · subst σ; exact ⟨part_zero,part_zero,part_zero⟩
    obtain ⟨c,r,s⟩ := sign_cut l
    rw [h.b_eq] at p
    have u : (n:ℝ) < F.p i - j := by rarith [p]
    have v : (n:ℝ) < F.p i - 1 - j := by rarith [p]
    have w : (n:ℝ) < 2*F.p i := by rarith [u,h.p_one i,Nat.cast_nonneg (α := ℝ) j]
    have cd := h.dust_cd a c w (cap he)
    have cq : ContDiffAt ℝ n (F.pair.rad i).q (F.c i) :=
      (h.q_cd w).congr_of_eventuallyEq (ecomp (h.near_sew i) Point.q)
    have t := cq.comp (F.c i,e) contDiffAt_fst
    refine ⟨part r s t cd.fst u ?_,part r s t cd.snd.fst v ?_,part r s t cd.snd.snd u ?_⟩
    all_goals
      filter_upwards [continuousAt_fst.eventually (h.neck a),
        continuousAt_snd.eventually (isOpen_Ioo.mem_nhds (cap he))] with z g hz q
      have m := g.dust_eq hz (q.trans_eq (congrArg (c * ·) (congrArg Point.q g.pt))) r
    · exact m.1
    · exact m.2.1
    · exact m.2.2

theorem valid (h : F.Works) : F.pair.Valid :=
  h.valid_of_packets h.tail h.transverse

end Works
end Frame

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shooter
