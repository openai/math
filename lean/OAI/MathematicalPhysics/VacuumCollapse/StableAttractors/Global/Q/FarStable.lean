module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Exterior.FarModel
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.Gate -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Opt.QOpticsFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymSlope -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.HalfExtension -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Wedge.Compact.FarRound -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomReg -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.ProjectionFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalQCharBase -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort -- internal
import Mathlib.Analysis.Calculus.LineDeriv.Basic

-- internal

/-!
# End stability [V] Q7

From the double null solution and bounds (Far.Tame) to the desired
conformal extension. Also gate trace to match Cauchy data. Final result:
`Exterior.Model.ready`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

-- begin internal

open scoped Accelerate FastAdditive

namespace Wedge
open scoped EO

open Set Filter Topology
open DN
open Exterior
open StableAttractors.Gauge (Sym Dom Drift)
local infix:50 " ≪ " => ordinary.Dom

abbrev Event := X 4

/-- Points of Scri where estimates are required. -/
def edge (d : ℝ) := {x : Event | x 0 = 0 ∧ ret x < -1 + d}

/-- Anisotropic conormal costs. -/
def cost (x : Event) (i : Fin 4) : ℝ := if i = 0 then (-x 0)⁻¹ else 1

def loss (x : Event) : ℝ := (Real.sqrt (-x 0))⁻¹

abbrev Class {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (n : ℕ∞) (f : ℋ (Event → α)) (x : ℋ Event) (s : ℋ ℝ) :=
  ordinary.Sym n f x (cost x) s

/-- Conormal estimates through two normal derivatives, with k spare. -/
structure Bounds {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α]
    (k : ℕ∞) (H : Event → α) (x : ℋ Event) : Prop where
  zero : Class (k+2) H x 1
  one : Class (k+1) (pd 0 H) x 1
  two : Class k (pd 0 (pd 0 H)) x (loss x)

open HalfExtension (neg)

variable {x y : Event} {z : ℋ Event} {d G : ℝ}

lemma time_cv (hx : x 0 = 0) (h : Cv z x) : Cv (-z 0) 0 := by
  simpa [hx] using (h.post (continuous_apply 0).continuousAt).neg

lemma loss_ge (hx : x 0 = 0) (h : Cv z x) (hn : Ev (z ∈ neg)) :
    (1 : ℋ ℝ) ≪ loss z := by
  refine Dom.of_le ?_
  evt [hn, (time_cv hx h).ev (gt_mem_nhds zero_lt_one)] with hn hc
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hn)
  simpa only [norm_one, loss, abs_of_pos (inv_pos.mpr hs)] using
    (one_le_inv₀ hs).mpr (Real.sqrt_le_one.mpr hc.le)

/-! ## Regular region and edge -/

lemma base_strip (hd : d < 1/2) (x : Event) :
    x ∈ base (strip G d) ↔ -Real.exp G ≤ x 0 ∧ x 0 < 0 ∧ ret x ≤ -1+d := by
  by_cases h : ret x ≤ -1+d
  · have hr : ret x < 0 := by linarith
    simp only [base, strip, mem_ofPred, h, true_and, and_true, uncY, neg_mul,
      mul_div_cancel₀ _ hr.ne, lt_div_iff_of_neg hr, zero_mul]
    exact and_comm.trans (and_congr neg_le Iff.rfl)
  · exact iff_of_false (fun h' => h h'.1) (fun h' => h h'.2.2)

lemma base_edge (hd : d < 1/2) {x} (hx : x ∈ edge d) (G) :
    ∀ᶠ y in 𝓝 x, y 0 < 0 → y ∈ interior (base (strip G d)) := by
  have h0 : ∀ᶠ y : Event in 𝓝 x, -Real.exp G < y 0 ∧ ret y < -1+d :=
    ((continuous_apply 0).continuousAt.eventually
      (lt_mem_nhds (by dsimp; rw [hx.1]; exact neg_neg_of_pos (Real.exp_pos _)))).and
      (Opt.continuous_ret.continuousAt.eventually (gt_mem_nhds hx.2))
  filter_upwards [h0.eventually_nhds] with y hy h
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hy, (continuous_apply 0).continuousAt.eventually (gt_mem_nhds h)] with z hz hz'
  exact (base_strip hd z).mpr ⟨hz.1.le, hz', hz.2.le⟩

lemma region (G) (hd : d < 1/2) : Region (strip G d) := by
  refine ⟨?_, fun p hp => ⟨by linarith [hp.1], hp.2.1.le⟩⟩
  rintro p ⟨h, h', h''⟩
  let y := (-p.1)*p.2
  have hp : p.1 < 0 := by linarith
  have hy : 0 < y := mul_pos (by linarith) h'
  let c (t : ℝ) := (p.1 - t, (y-t)/(-(p.1-t)))
  have hc : Tendsto c (𝓝[>] 0) (𝓝 p) := by
    have hc : ContinuousAt c 0 := by
      unfold c
      fun_prop (disch := simp [hp.ne])
    simpa [c, y, hp.ne] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  refine mem_closure_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsGT hy] with t ht
  have hy' : - (c t).1 * (c t).2 < Real.exp G := by
    dsimp [c]
    rw [mul_div_cancel₀ _ (by linarith only [ht.1, hp])]
    unfold y
    exact (sub_lt_self _ ht.1).trans_le h''
  rw [mem_interior_iff_mem_nhds]
  have a : (c t).1 < -1 + d := (sub_lt_self _ ht.1).trans_le h
  have b : 0 < (c t).2 := div_pos (sub_pos.mpr ht.2) (neg_pos.mpr ((sub_lt_self _ ht.1).trans hp))
  filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds a),
    continuous_snd.continuousAt.eventually (lt_mem_nhds b),
    (continuous_fst.neg.mul continuous_snd).continuousAt.eventually (gt_mem_nhds hy')]
    with q a' b' hq using ⟨a'.le, b', hq.le⟩

namespace Scri

/-! ## Local formula for transverse derivative of metric

Work in a local spin section chosen to be constant along ∂₀. Define
`input` variables from outgoing fields and the more regular combinations
k and q. They suffice to compute not only the metric but also its ∂₀
derivative `speed`, by the frame propagation equations.
-/

abbrev Spin := Quaternion ℝ
abbrev Cut := X 3 → Spin

def lift (σ : Cut) (x : Event) : Shell := ((ret x, uncY x), σ (X.tail x))

structure Precise (σ : Cut) (x : Event) : Prop where
  ret : ret x < 0
  reg : CAt 8 (lift σ) x
  norm : ‖(lift σ x).2‖ = 1
  proj : project (lift σ x) = x

lemma precise {x} (hx : ret x < 0) :
    ∃ σ, ∀ᶠ y in 𝓝 x, Precise σ y := by
  obtain ⟨σ, hσ, h⟩ := theta_local (Opt.ret_neg_iff.mp hx)
  refine ⟨σ, ?_⟩
  have hr : CAt 8 (lift σ) x :=
    ((Opt.contDiffAt_ret hx).prodMk (Opt.contDiffAt_uncY hx)).prodMk
      ((hσ.lower le_top).comp x X.contDiff_tail.contDiffAt)
  filter_upwards [X.continuous_tail.continuousAt.eventually h, Opt.ev_ret_neg hx, hr.ev (by decide)]
    with y hy h hr
  refine ⟨h, hr, hy.1, ?_⟩
  change projectBasic _ _ _ = _
  dsimp [lift]
  rw [hy.2]
  exact Opt.projectBasic_self h

variable {σ : Cut}

def step (x : Event) (i : Fin 4) := fun t : ℝ => x + t • axis Event i

lemma tail_step (x) (t : ℝ) : X.tail (step x 0 t) = X.tail x := by
  ext i
  simp [X.tail_apply, step]

variable {α β : Type}
  [NormedAddCommGroup α] [NormedSpace ℝ α]
  [NormedAddCommGroup β] [NormedSpace ℝ β]

lemma line {f : Event → α} (hf : DifferentiableAt ℝ f x) (i) :
    HasDerivAt (fun t : ℝ => f (step x i t)) (pd i f x) 0 :=
  hf.hasFDerivAt.hasLineDerivAt _

lemma Precise.diff (hx : Precise σ x) : DifferentiableAt ℝ (lift σ) x :=
  hx.reg.diff (by decide)

def coeff (s : Shell) := s.1.1⁻¹

def normal (s : Shell) : Shell := coeff s • ((0, 1), 0)

lemma lift_deriv (hx : Precise σ x) :
    pd 0 (lift σ) x = normal (lift σ x) := by
  have eq (t) : lift σ (step x 0 t) = lift σ x + t • normal (lift σ x) := by
    simp only [lift, normal, coeff, uncY, ret, tail_step]
    simp [step, div_eq_mul_inv, add_mul]
    ring
  refine (line hx.diff 0).unique ?_
  simp_rw [eq]
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (normal (lift σ x))).const_add (lift σ x)

/-! Low and horizontal evolution. -/

def filterL (ok : iz → Bool) : State →L[ℝ] State :=
  LinearMap.toContinuousLinearMap {
    toFun := fun s => (0, fun j => if ok j then s.2 j else 0)
    map_add' := by
      intro _ _
      ext
      · simp
      simp only [Prod.snd_add, Pi.add_apply]; split <;> simp
    map_smul' := by intro _ _; ext <;> simp
  }

abbrev basicL := filterL low

lemma filterL_eq (ok s) : filterL ok s = (0, fun j => if ok j then s.2 j else 0) := rfl

/-- Frame variables horizontally visible to metric. -/
def horizOnly : iz → Bool
  | .F => true
  | .b j | .E _ j => j != 2
  | _ => false

abbrev proj := filterL horizOnly

lemma proj_basic (s) : proj (basic s) = proj s := by
  ext j
  · rfl
  simp only [proj, filterL_eq, basic]
  split
  · rename_i h
    rw [ite_eq_left (by cases j <;> first | rfl | contradiction)]
  rfl

lemma F_proj (s) : F (proj s) = F s := rfl

lemma det_proj (s) : det (proj s) = det s := rfl

lemma metric_proj (x s) : metric x (proj s) = metric x s := by
  have hj (j : Fin 2) : j.castSucc ≠ 2 := by fin_cases j <;> decide
  have he : horiz (proj s) = horiz s := by
    ext i j; simp [horiz, E, proj, filterL_eq, horizOnly, hj]
  have hs : shift x (proj s) = shift x s := by
    simp [shift, b, proj, filterL_eq, horizOnly, hj]
  simp only [metric, basis, f, F_proj, hs, scr, he]

lemma basic_compress (r s) : basic (compress r s) = basic s := by
  ext j
  · rfl
  simp only [basic]
  split
  · simp only [compress, factor, Prod.snd_mul, Pi.mul_apply]
    rw [show z j = 0 by cases j <;> first | rfl | contradiction, zpow_zero, one_mul]
  rfl

lemma low_eq {v : DN.Field} {x} (hs : Sat v x) :
    basic (dy v x) = -basic (0, rhsL x.1.2 (v x)) := by
  ext j
  · simp [basic]
  simp only [basic, Prod.snd_neg, Pi.neg_apply]
  split
  · rename_i hj
    have hz (r i) : cross (v x) r i j = 0 := by cases i <;> cases j <;> first | rfl | contradiction
    have he := congrFun hs.2 j
    symm
    rw [neg_eq_iff_eq_neg]
    simpa [DN.coeff, Char.Coeff.rhs, Char.Coeff.cross, Char.Coeff.src, hz] using he.symm
  · simp

abbrev Rate := ℝ × X 2

def horizRhs (s : State) (r : Rate) : B
  | .F => r.1
  | .b j => f s * ∑ i, (r.2 i - P s i) * E s i j
  | .E i j => - ∑ t, chi s i t * E s t j
  | _ => 0

def motion (s : State) (r : Rate) := proj (0, horizRhs s r)

lemma smooth_motion : Smooth (fun x : State × Rate => motion x.1 x.2) := by
  refine proj.contDiff.comp (contDiff_const.prodMk (contDiff_pi.mpr fun j => ?_))
  cases j <;> simp only [horizRhs, f, F, E, chi, P] <;> fun_prop

lemma motion_eq (y s) :
    proj (0, rhsL y s) = motion (basic s) (rateK y s) := by
  ext j
  · rfl
  simp only [motion, proj, filterL_eq]
  split
  · rename_i hj
    cases j with
    | F => rfl
    | b j =>
      simp only [rhsL, ite_eq_right (show j ≠ 2 by simpa [horizOnly] using hj), add_zero]
      rfl
    | E i j =>
      simp only [rhsL, ite_eq_right (show j ≠ 2 by simpa [horizOnly] using hj), add_zero]
      rfl
    | _ => contradiction
  · rfl

abbrev Frame := Shell × State
abbrev Input := Shell × State × Rate

def input (σ : Cut) (v : DN.Field) (x : Event) : Input :=
  (lift σ x, basic (v (lift σ x)), rateK (uncY x) (v (lift σ x)))

def frame (i : Input) : Frame := (i.1, proj i.2.1)
def velocity (i : Input) : Frame :=
  (normal i.1, (-coeff i.1) • motion i.2.1 i.2.2)

def form (r : Frame) := metric r.1 r.2
def speed (i : Input) := (fderiv ℝ form (frame i)) (velocity i)

structure Sound (i : Input) : Prop where
  neg : i.1.1.1 < 0
  spin : ‖i.1.2‖ = 1
  pos : 0 < det (proj i.2.1)

variable {i : Input}

lemma Sound.reg (hi : Sound i) : CAt ⊤ form (frame i) :=
  metric_reg _ _ hi.neg hi.spin hi.pos

lemma smooth_frame : Smooth frame :=
  contDiff_fst.prodMk (proj.contDiff.comp contDiff_snd.fst)

lemma Sound.speed_reg (hi : Sound i) : CAt ⊤ speed i := by
  have hc : CAt ⊤ (fun i : Input => coeff i.1) i :=
    contDiffAt_fst.fst.fst.inv hi.neg.ne
  have hv : CAt ⊤ velocity i :=
    (hc.smul contDiffAt_const).prodMk (hc.neg.smul
      (smooth_motion.comp contDiff_snd).contDiffAt)
  exact ((hi.reg.fderiv_right (by norm_cast)).comp i smooth_frame.contDiffAt).clm_apply hv

def view (σ : Cut) (v : DN.Field) (x : Event) := frame (input σ v x)

variable {v : DN.Field} {s : Set Plane} {H : Event → Mat 4}

structure Valid (σ : Cut) (v : DN.Field) (x : Event) : Prop extends Precise σ x where
  diffV : DifferentiableAt ℝ v (lift σ x)
  eqn : DN.Perfect v (lift σ x)

lemma precise_valid {n : ℕ} (hv : Sol n v s) (hn : 1 ≤ n) (hp : Precise σ x)
    (hx : x ∈ base s) : Valid σ v x := by
  have h : lift σ x ∈ tube s := ⟨hx, hp.norm⟩
  exact ⟨hp, (hv.smooth _ h).diff (by exact_mod_cast hn), hv.perfect _ h⟩

lemma see (hm : Matches v H s) (hp : Precise σ x) (hx : x ∈ base s) :
    H x = form (view σ v x) := by
  have e := hm (lift σ x) ⟨hx, hp.norm⟩
  rw [hp.proj] at e
  simp only [view, frame, form, input, proj_basic, metric_proj, e]

namespace Valid

variable (h : Valid σ v x)
include h

lemma sound : Sound (input σ v x) :=
  ⟨h.ret, h.norm, by simpa only [input, proj_basic, det_proj] using h.eqn.out.det_pos⟩

lemma dv : DifferentiableAt ℝ (fun y => v (lift σ y)) x :=
  h.diffV.comp x h.toPrecise.diff

lemma db : DifferentiableAt ℝ (fun y => basic (v (lift σ y))) x :=
  basicL.differentiableAt.comp x h.dv

lemma dview : DifferentiableAt ℝ (view σ v) x :=
  h.toPrecise.diff.prodMk (proj.differentiableAt.comp x h.db)

lemma db_eq : pd 0 (fun y => basic (v (lift σ y))) x =
    (-coeff (lift σ x)) • basic (0, rhsL (uncY x) (v (lift σ x))) := by
  have he := pd_chain 0 h.diffV h.toPrecise.diff
  rw [lift_deriv h.toPrecise, normal, map_smul] at he
  change pd 0 (fun y => basicL (v (lift σ y))) x = _
  rw [pd_clm _ _ h.dv, he, map_smul]
  change _ • basic (dy v _) = _
  rw [low_eq h.eqn.sat, smul_neg, neg_smul]
  rfl

lemma velocity_eq : pd 0 (view σ v) x = velocity (input σ v x) := by
  have hb := pd_clm 0 proj h.db
  rw [h.db_eq, map_smul, proj_basic, motion_eq] at hb
  exact (pd_prod 0 h.toPrecise.diff (proj.differentiableAt.comp x h.db)).trans
    (Prod.ext (lift_deriv h.toPrecise) hb)

lemma speed_eq :
    pd 0 (fun y => form (view σ v y)) x = speed (input σ v x) := by
  have hd : DifferentiableAt ℝ form (view σ v x) := h.sound.reg.diff le_top
  rw [pd_chain 0 hd h.dview, h.velocity_eq]
  rfl

end Valid

/-! ### Gate trace

Frame state on the gate fixes both metric and speed there. The formula
gives ∂₀ derivative even if the system solves only on one side.
-/

lemma cv_step (x i) : Tendsto (step x i) (𝓝[≥] 0) (𝓝 x) := by
  have h : ContinuousAt (step x i) 0 := by unfold step; fun_prop
  simpa [step] using h.continuousWithinAt (s := Ici 0) |>.tendsto

lemma pd_ray {f g : Event → α} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (i) (h : ∀ᶠ t in 𝓝[≥] 0, f (step x i t) = g (step x i t)) :
    pd i f x = pd i g x :=
  (uniqueDiffWithinAt_Ici 0).eq_deriv _ (line hf i).hasDerivWithinAt
    ((line hg i).hasDerivWithinAt.congr_of_eventuallyEq h (h.self_of_nhdsWithin self_mem_Ici))

lemma speed_ray {n : ℕ} (hn : 1 ≤ n) (hv : Sol n v s) (hm : Matches v H s)
    (hd : DifferentiableAt ℝ H x)
    (hp : ∀ᶠ y in 𝓝 x, Precise σ y)
    (hs : ∀ᶠ t in 𝓝[≥] 0, step x 0 t ∈ base s) :
    pd 0 H x = speed (input σ v x) := by
  have hx : x ∈ base s := by simpa [step] using hs.self_of_nhdsWithin self_mem_Ici
  have h := precise_valid hv hn hp.self_of_nhds hx
  rw [← h.speed_eq]
  have hd' : DifferentiableAt ℝ form (view σ v x) := h.sound.reg.diff le_top
  refine pd_ray hd (hd'.comp x h.dview) 0 ?_
  filter_upwards [(cv_step x 0).eventually hp, hs] with t hp hs using see hm hp hs

/-- Metrics on two patches with same state on gate have equal first jets there. -/
lemma trace {v' : DN.Field} {H' : Event → Mat 4}
    (hv : Pack G d v) (hm : Matches v H (strip G d))
    (hv' : Sol 4 v' s) (hs : IsOpen s) (hs' : lip G d ⊆ s) (hm' : Matches v' H' s)
    (he : EqOn v v' (tube (lip G d)))
    (hx : x 0 = -Real.exp G) (hu : ret x < -1+d)
    (hd : DifferentiableAt ℝ H x) (hd' : DifferentiableAt ℝ H' x) :
    H x = H' x ∧ fderiv ℝ H x = fderiv ℝ H' x := by
  have hh := hv.margin.2
  obtain ⟨σ, hp⟩ := precise (by linarith only [hu, hh] : ret x < 0)
  have hg (y : Event) (hy : Precise σ y) (hy₀ : y 0 = x 0) (hy₁ : ret y < -1+d) :
      y ∈ base (lip G d) := by
    exact ⟨hy₁.le, by rw [neg_mul, Opt.ret_mul hy.ret, hy₀, hx, neg_neg]⟩
  have hi (y : Event) (hy : Precise σ y) (hy' : y ∈ base (lip G d)) :
      input σ v y = input σ v' y := by
    rw [input, input, he (show lift σ y ∈ _ from ⟨hy', hy.norm⟩)]

  have heq (y : Event) (hy : Precise σ y) (hy' : y ∈ base (lip G d)) : H y = H' y := by
    rw [see hm hy (lip_strip hh hy'), see hm' hy (hs' hy'), view, view, hi y hy hy']
  have hp' := hp.self_of_nhds
  have hl := hg x hp' rfl hu
  have hevent : ∀ᶠ y in 𝓝 x, ret y < -1+d := Opt.continuous_ret.continuousAt.eventually
    (gt_mem_nhds hu)
  have hpw (i) : pd i H x = pd i H' x := by
    by_cases h : i = 0
    · subst i
      have α : ∀ᶠ t in 𝓝[≥] 0, step x 0 t ∈ base s := by
        have hc := Opt.continuous_ret.continuousAt.prodMk
          (Opt.contDiffAt_uncY (k := 0) hp'.ret).continuousAt
        exact (cv_step x 0).eventually (hc.eventually (hs.mem_nhds (hs' hl)))
      have β : ∀ᶠ t in 𝓝[≥] 0, step x 0 t ∈ base (strip G d) := by
        filter_upwards [(cv_step x 0).eventually hevent,
          Ico_mem_nhdsGE (Real.exp_pos G)] with t hu ht
        rw [base_strip hh]
        have hy : step x 0 t 0 = -Real.exp G + t := by simp [step, hx]
        rw [hy]
        exact ⟨le_add_of_nonneg_right ht.1, by linarith only [ht.2], hu.le⟩
      rw [speed_ray (by decide) hv.sol hm hd hp β, speed_ray (by decide) hv' hm' hd' hp α,
        hi x hp' hl]
    · refine pd_ray hd hd' i ?_
      filter_upwards [(cv_step x i).eventually hp, (cv_step x i).eventually hevent] with t hp hu
      exact heq _ hp (hg _ hp (by simp [step, Ne.symm h]) hu)
  refine ⟨heq x hp' hl, ContinuousLinearMap.ext fun t => ?_⟩
  rw [fderiv_eq_sum, fderiv_eq_sum]
  simp only [hpw]

/-! ## Estimates approaching Scri -/

variable {ξ : ℋ Event} {n : ℕ∞}

lemma smooth [FiniteDimensional ℝ α] {f : ℋ (Event → α)} {g : α → β}
    (hf : Class n f ξ 1) (hg : ContDiff ℝ n g) :
    Class n (fun y => g (f y)) ξ 1 := by
  obtain ⟨_, hc⟩ := hf.val.exists_cv
  exact hf.drift.post_smooth_cv hc hg.contDiffAt

/-! ### Reweight to ordinary scale with m = y^(1/8) -/

structure Approach (σ : Cut) (x : Event) (ξ : ℋ Event) : Prop where
  zero : x 0 = 0
  localCut : ∀ᶠ y in 𝓝 x, Precise σ y
  cv : Cv ξ x
  neg : Ev (ξ 0 < 0)

def mass (x : Event) := Real.exp (Real.log (uncY x) / 8)

lemma mass_pos (x) : 0 < mass x := Real.exp_pos _

lemma mass_pow {x} (hx : 0 < uncY x) : mass x ^ 8 = uncY x := by
  rw [mass, ← Real.exp_nat_mul, ← Real.exp_log hx]
  rw [Real.log_exp]
  congr 1; push_cast; ring

lemma mass_sqrt {x} (hx : x 0 < 0) (hu : ret x < 0) :
    mass x ^ 4 = Real.sqrt (-x 0) / Real.sqrt (-ret x) := by
  rw [← Real.sqrt_div (by linarith), neg_div_neg_eq]
  change _ = Real.sqrt (uncY x)
  rw [← mass_pow (show 0 < uncY x from div_pos_of_neg_of_neg hx hu)]
  convert (Real.sqrt_sq (show 0 ≤ mass x ^ 4 by positivity)).symm using 2; ring

namespace Approach

variable (p : Approach σ x ξ)
include p

lemma cut : Precise σ x := p.localCut.self_of_nhds
lemma nearCut : Ev (∀ᶠ y in 𝓝 ξ, Precise σ y) := p.cv.ev p.localCut.eventually_nhds
lemma nearNeg : Ev (∀ᶠ y : Event in 𝓝 ξ, y 0 < 0) :=
  p.neg.mono fun hx => (continuous_apply 0).continuousAt.eventually (gt_mem_nhds hx)

lemma ret_cv : Cv (-ret ξ) (-ret x) := (p.cv.post Opt.continuous_ret.continuousAt).neg

lemma cost_ge (i) : (1 : ℋ ℝ) ≪ cost ξ i := by
  refine Dom.of_le ?_
  evt [p.neg, (time_cv p.zero p.cv).ev (gt_mem_nhds zero_lt_one)] with h h'
  unfold cost
  split
  · simpa [abs_of_neg h] using (one_le_inv₀ (neg_pos.mpr h)).mpr h'.le
  · simp

lemma smooth_here {g : Event → α} (hg : CAt 5 g x) : Class 5 g ξ 1 :=
  (CvJet.fixed hg p.cv).sym.cost p.cost_ge

abbrev Float (f : ℋ (Event → α)) (ξ : ℋ Event) :=
  ordinary.Drift 5 f ξ (cost ξ) 1

lemma log_ret : Class 5 (fun x => Real.log (-ret x)) ξ 1 :=
  p.smooth_here ((Opt.contDiffAt_ret p.cut.ret).neg.log (neg_pos.mpr p.cut.ret).ne')

lemma un_log : Float (fun x => Real.log (uncY x)) ξ := by
  have d : ordinary.Drift 5 (fun y => y 0) ξ (cost ξ) (ξ 0) :=
    Drift.coord_self 0 (Dom.of_le (by
      evt [p.neg] with h
      simp [cost, h.ne]))
  have t := d.log Dom.refl (p.neg.mono fun h => h.ne)
  refine (t.sub p.log_ret.drift).congr ?_
  evt [p.nearCut, p.nearNeg] with h hn
  filter_upwards [h, hn] with y hy hn
  simp only [uncY, Real.log_neg_eq_log, Real.log_div hn.ne hy.ret.ne]

omit p in
lemma mul_float {f : ℋ (Event → ℝ)} (h : Float f ξ) (c : ℝ) :
    Float (fun x => c * f x) ξ :=
  h.clm (c • ContinuousLinearMap.id ℝ ℝ)

lemma mass_log : Float (fun x => Real.log (uncY x) / 8) ξ := by
  simpa only [inv_mul_eq_div] using mul_float p.un_log (8⁻¹)

lemma mass_bdd : mass ξ ≪ 1 := by
  refine Dom.of_le ?_
  have hc : Cv (uncY ξ) 0 := by
    simpa [uncY, p.zero] using p.cv.post
      (Opt.contDiffAt_uncY (k := 0) p.cut.ret).continuousAt
  evt [p.nearCut, p.neg, hc.ev (gt_mem_nhds zero_lt_one)] with h hn hy
  have he := mass_pow (x := ξ) (div_pos_of_neg_of_neg hn h.self_of_nhds.ret)
  rw [Real.norm_eq_abs, abs_one, abs_of_pos (mass_pos _)]
  by_contra! hi
  exact (he.trans_lt hy).not_ge (one_lt_pow₀ hi (by decide)).le

lemma mass_sym : Class 5 mass ξ (mass ξ) := p.mass_log.exp Dom.refl

lemma loss_est : ((mass ξ ^ 4)⁻¹) ≪ loss ξ := by
  have hr := (Cv.dom p.ret_cv.sqrt).mul_real (Dom.refl (a := loss ξ))
  simp only [one_mul] at hr
  refine hr.congr ?_
  evt [p.nearCut, p.neg] with h hn
  rw [loss, mass_sqrt hn h.self_of_nhds.ret, inv_div, div_eq_mul_inv]

lemma loss_sym : Class 5 (fun y => (mass y ^ 4)⁻¹) ξ (loss ξ) :=
  ((p.mass_sym.pow 4).inv Dom.self_norm
    (Ev.all (fun [_] => pow_ne_zero _ (mass_pos _).ne'))).mono p.loss_est

lemma cost_loss : (mass ξ ^ 4 * cost ξ 0) ≪ loss ξ := by
  have hr := (Cv.dom (p.ret_cv.sqrt.inv₀ (Real.sqrt_pos.mpr
    (neg_pos.mpr p.cut.ret)).ne')).mul_real (Dom.refl (a := loss ξ))
  simp only [one_mul] at hr
  refine hr.congr ?_
  evt [p.nearCut, p.neg] with h hn
  rw [loss, mass_sqrt hn h.self_of_nhds.ret, cost, ite_eq_left rfl,
    ← inv_mul_eq_div, mul_assoc, ← div_eq_mul_inv (Real.sqrt (-ξ 0)), Real.sqrt_div_self]

lemma lift_sym : Class 5 (lift σ) ξ 1 :=
  p.smooth_here (p.cut.reg.lower (by decide))

lemma coeff_sym : Class 5 (fun y => coeff (lift σ y)) ξ 1 :=
  p.lift_sym.drift.post_smooth_cv (p.cv.post p.cut.reg.continuousAt)
    (show CAt 5 coeff _ from contDiffAt_fst.fst.inv p.cut.ret.ne)

lemma coord_float (G) : Float (fun y => coord G (lift σ y)) ξ := by
  simp only [coord, lift, ← inv_mul_eq_div]
  exact ((mul_float p.log_ret.drift _).prodMk
    (mul_float ((Drift.const G).sub p.un_log) _)).prodMk p.lift_sym.snd.drift

end Approach

/-! ### Transfer the uniform solution bounds -/

def weight (σ : Cut) (v : DN.Field) (y : Event) := compress (mass y) (v (lift σ y))

def adjust (p : ℝ × State) :=
  compress (Real.exp (-(p.1/8))) (scale (Real.exp (-p.1)) p.2)

lemma smooth_adjust : Smooth adjust :=
  smooth_compress.comp
    ((contDiff_fst.div_const _).neg.exp.prodMk
      (smooth_scale.comp (contDiff_fst.neg.prodMk contDiff_snd)))

lemma weight_eq (hx : Precise σ x) (hn : x 0 < 0) (G v) :
    weight σ v x =
      adjust (Real.log (-ret x), field G v (coord G (lift σ x))) := by
  let p := coord G (lift σ x)
  have hy : 0 < uncY x := div_pos_of_neg_of_neg hn hx.ret
  have hp : point G p = lift σ x := point_coord G hx.ret hy
  have hr : Real.exp (-(Real.log (-ret x)/8)) * h G p = mass x := by
    simp only [p, coord, lift, h, mass, ← Real.exp_add]
    ring_nf
  have hd : Real.exp (-Real.log (-ret x)) * D p = 1 := by
    simp only [p, coord, lift, D, ← Real.exp_add]
    ring_nf
    simp
  change _ = adjust (_, field G v p)
  unfold weight adjust field cyl
  rw [hp]
  ext
  all_goals
    simp only [compress, scale, factor, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
    rw [mul_left_comm (Real.exp (-Real.log (-ret x)) ^ _), ← mul_assoc,
      ← mul_assoc (Real.exp (-Real.log (-ret x)) ^ _), ← mul_zpow, ← mul_zpow,
      hr, hd, one_zpow, one_mul]

structure Tail (G d : ℝ) (σ : Cut) (x : Event) (ξ : ℋ Event)
    (v : DN.Field) : Prop extends Approach σ x ξ where
  sol : Pack G d v
  mem : Ev (ξ ∈ interior (base (strip G d)))

namespace Tail

variable (t : Tail G d σ x ξ v)
include t

lemma near : Ev (∀ᶠ y in 𝓝 ξ, y ∈ base (strip G d) ∧ y 0 < 0 ∧ Valid σ v y) := by
  have hv := t.sol.sol
  evt [t.mem, t.nearCut, t.nearNeg] with hm hc hn
  filter_upwards [mem_interior_iff_mem_nhds.mp hm, hc, hn] with y hy hc hn
  exact ⟨hy, hn, precise_valid hv (by decide) hc hy⟩

lemma tube_mem : Ev (lift σ ξ ∈ tube (strip G d)) :=
  t.near.mono fun h => ⟨h.self_of_nhds.1, h.self_of_nhds.2.2.norm⟩

lemma fromPack : Class 5 (fun y => field G v (coord G (lift σ y))) ξ 1 := by
  have hf := t.sol.ob (coord G (lift σ ξ)) (by
    evt [t.tube_mem, t.nearCut] with hm hc
    rwa [point_coord G hc.self_of_nhds.ret hm.1.2.1])
  exact Sym.comp (x := ξ) (f := fun y => coord G (lift σ y))
    (hf.lower (by decide)) (t.coord_float G).fits_one

lemma normed : Class 5 (weight σ v) ξ 1 := by
  refine (smooth (t.log_ret.prodMk t.fromPack)
    (smooth_adjust.of_le (by norm_cast))).congr ?_
  evt [t.near] with hn
  filter_upwards [hn] with y hy using weight_eq hy.2.2.toPrecise hy.2.1 G v

lemma base_sym : Class 5 (fun y => basic (v (lift σ y))) ξ 1 :=
  (t.normed.clm basicL).congr (Ev.all
    (Eventually.of_forall fun _ => (basic_compress ..).symm))

lemma ticket : Class 5 (fun y => (mass y, weight σ v y)) ξ 1 :=
  (t.mass_sym.mono t.mass_bdd).prodMk t.normed

lemma rate_sym :
    Class 5 (fun y => rateK (uncY y) (v (lift σ y))) ξ (mass ξ ^ 4) := by
  obtain ⟨g, hg, he⟩ := rate_profile
  refine (smul_left (t.mass_sym.pow 4)
    (smooth t.ticket (hg.of_le (by norm_cast)))).congr ?_
  evt [t.near] with hn
  filter_upwards [hn] with y hy
  rw [← mass_pow hy.1.2.1]
  exact he _ (mass_pos _) _

lemma rhs_sym :
    Class 5 (fun y => basic (0, rhsL (uncY y) (v (lift σ y)))) ξ (loss ξ) := by
  obtain ⟨g, hg, he⟩ := basic_profile
  refine (smul_left t.loss_sym
    (smooth t.ticket (hg.of_le (by norm_cast)))).congr ?_
  evt [t.near] with hn
  filter_upwards [hn] with y hy
  rw [← mass_pow hy.1.2.1]
  exact he _ (mass_pos _) _

lemma input_sym : Class 5 (input σ v) ξ 1 :=
  t.lift_sym.prodMk (t.base_sym.prodMk (t.rate_sym.mono (by simpa using t.mass_bdd.pow 4)))

lemma input_pd : Class 4 (pd 0 (input σ v)) ξ (loss ξ) := by
  have h1 : Class 5 (fun y => normal (lift σ y)) ξ (loss ξ) :=
    (smul_left t.coeff_sym (Sym.fixed _)).mono (loss_ge t.zero t.cv t.neg)
  have h2 := t.coeff_sym.neg.smul t.rhs_sym
  simp only [one_mul] at h2
  have h3 := (t.rate_sym.pd 0 (l := 4) (by decide)).mono t.cost_loss
  refine ((h1.lower (by decide)).prodMk ((h2.lower (by decide)).prodMk h3)).congr ?_
  evt [t.near, t.rate_sym.uc 1 (by decide)] with hn hr
  filter_upwards [hn, hr.ev (by decide)] with y hy hr
  have hv := hy.2.2
  unfold input
  rw [pd_prod _ hv.toPrecise.diff (hv.db.prodMk hr.diff1), pd_prod _ hv.db hr.diff1,
    lift_deriv hv.toPrecise, hv.db_eq]

/-! ### Metric estimates and limit along tail -/

lemma limit_fst (hc : Cv (input σ v ξ) i) : i.1 = lift σ x := by
  have h := hc.post continuous_fst.continuousAt
  exact tendsto_nhds_unique h (t.cv.post t.cut.reg.continuousAt)

lemma limit_sound (hc : Cv (input σ v ξ) i) : Sound i := by
  have hs := t.limit_fst hc
  refine ⟨hs.symm ▸ t.cut.ret, hs.symm ▸ t.cut.norm, ?_⟩
  obtain ⟨a, ha, hv⟩ := t.sol.det
  refine ha.trans_le (ge_of_tendsto (det_cont.continuousAt.tendsto.comp
    (proj.continuous.continuousAt.tendsto.comp (hc.post continuous_snd.fst.continuousAt))) ?_)
  exact t.tube_mem.mono fun hx => by simpa [input, proj_basic, det_proj] using hv _ hx

lemma eq_form (hm : Matches v H (strip G d)) :
    Ev (H =ᶠ[𝓝 ξ] fun y => form (view σ v y)) := by
  evt [t.near] with hn
  filter_upwards [hn] with y hy using see hm hy.2.2.toPrecise hy.1

lemma eq_speed (hm : Matches v H (strip G d)) :
    Ev (pd 0 H =ᶠ[𝓝 ξ] fun y => speed (input σ v y)) := by
  evt [t.eq_form hm, t.near] with he hn
  filter_upwards [he.eventually_nhds, hn] with y he hy
  rw [pd_congr _ he, hy.2.2.speed_eq]

lemma bounds (hm : Matches v H (strip G d)) : Bounds 2 H ξ := by
  obtain ⟨i, hc⟩ := t.input_sym.val.exists_cv
  have hi := t.limit_sound hc
  have hf := hi.reg.comp i smooth_frame.contDiffAt
  have s := t.input_sym.drift
  have h0 := (s.post_smooth_cv hc (CAt.lower hf le_top)).congr (t.eq_form hm)
  have h1 := (s.post_smooth_cv hc (hi.speed_reg.lower le_top)).congr (t.eq_speed hm)
  refine ⟨h0.lower (by decide), h1.lower (by decide), ?_⟩
  have h2 := s.post_smooth_cv hc (hi.speed_reg.fderiv_right (by norm_cast))
  have h := (h2.lower (by decide)).eval t.input_pd
  simp only [one_mul] at h
  refine (h.lower (by decide)).congr ?_
  evt [t.eq_speed hm, t.input_sym.uc 1 (by decide), t.near] with he hr hn
  filter_upwards [he.eventually_nhds, hr.ev (by decide), hn] with y he hr hy
  rw [pd_congr _ he, pd_chain _ (hy.2.2.sound.speed_reg.diff le_top) hr.diff1]

lemma limit (hm : Matches v H (strip G d)) {c : ℝ}
    (hc : ∀ y ∈ tube (strip G d), c ≤ F (v y)) :
    ∃ M, Cv (H ξ) M ∧ Opt.Form x M ∧ Real.exp c ≤ Opt.f x M := by
  obtain ⟨i, h⟩ := t.input_sym.val.exists_cv
  have hi := t.limit_sound h
  have hx : project i.1 = x := (t.limit_fst h).symm ▸ t.cut.proj
  refine ⟨form (frame i), ?_, ?_⟩
  · have hcv := (h.post smooth_frame.continuous.continuousAt).post hi.reg.continuousAt
    exact hcv.congr_ev ((t.eq_form hm).mono fun he => he.eq_of_nhds.symm)
  change Opt.Form x (metric i.1 (proj i.2.1)) ∧ Real.exp c ≤ Opt.f x (metric i.1 (proj i.2.1))
  rw [← hx, metric_f _ _ hi.neg hi.spin hi.pos]
  refine ⟨metric_form _ _ hi.neg hi.spin hi.pos, Real.exp_le_exp.mpr ?_⟩
  have hf : Continuous (fun i : Input => F (proj i.2.1)) := by
    simp only [F_proj]; unfold F; fun_prop
  refine ge_of_tendsto (h.post hf.continuousAt) ?_
  exact t.tube_mem.mono fun hx => by simpa [input, proj_basic, F_proj] using hc _ hx

end Tail

lemma tail (hv : Pack G d v) (hx : x ∈ edge d) (hc : Cv ξ x) (hn : Ev (ξ 0 < 0)) :
    ∃ σ, Tail G d σ x ξ v := by
  obtain ⟨σ, hp⟩ := precise (by linarith [hv.margin.2, hx.2] : ret x < 0)
  refine ⟨σ, ⟨hx.1, hp, hc, hn⟩, hv, ?_⟩
  evt [hc.ev (base_edge hv.margin.2 hx G), hn] with hm hn
  exact hm hn

end Scri
/-! ## Reflection through the boundary

We want Hölder control up to Scri from within, but C¹ regularity
in a whole neighbourhood of the boundary, including C¹ tangential
derivatives.
-/

open HalfExtension hiding t ne

variable {α : Type} [NormedAddCommGroup α]

def Hölder (f : Event → α) (C : ℝ) (s : Set Event) :=
  ∀ a ∈ s, ∀ b ∈ s, ‖f a - f b‖ ≤ C * Real.sqrt ‖a - b‖

/-- Hölder-1/2 near x within s. -/
def Soft (f : Event → α) (s : Set Event) (x : Event) :=
  ∃ C U, IsOpen U ∧ x ∈ U ∧ Hölder f C (U ∩ s)

variable {f : Event → α} {s : Set Event}

lemma soft_bound {ι : Type} {l : Filter ι} {a b : ι → Event}
    (h : Soft f s x) (ha : Tendsto a l (𝓝[s] x)) (hb : Tendsto b l (𝓝[s] x)) :
    Tendsto (fun i => ‖f (a i) - f (b i)‖) l (𝓝 0) := by
  obtain ⟨C, U, ho, hx, h⟩ := h
  have he : U ∩ s ∈ 𝓝[s] x := by rw [inter_comm]; exact inter_mem_nhdsWithin _ (ho.mem_nhds hx)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (((ha.eventually he).and (hb.eventually he)).mono fun i hi => h _ hi.1 _ hi.2) ?_
  simpa using ((ha.mono_right nhdsWithin_le_nhds).sub
    (hb.mono_right nhdsWithin_le_nhds)).norm.sqrt.const_mul C

lemma Soft.limit [CompleteSpace α] (h : Soft f neg x) (hx : x ∈ left) : Limit f x := by
  have := HalfExtension.ne hx
  refine cauchy_iff_exists_le_nhds.mp (cauchy_map_iff.mpr
    ⟨inferInstance, tendsto_uniformity_iff_dist_tendsto_zero.mpr ?_⟩)
  simpa only [dist_eq_norm] using soft_bound h tendsto_fst tendsto_snd

lemma Soft.ev (h : Soft f s x) : ∀ᶠ y in 𝓝 x, Soft f s y :=
  let ⟨C, U, ho, hx, h⟩ := h
  (ho.eventually_mem hx).mono fun _ hy => ⟨C, U, ho, hy, h⟩

lemma Soft.filled [CompleteSpace α] (h : Soft f neg x) : Soft (fill f) left x := by
  obtain ⟨C, U, ho, hx, h⟩ := h
  refine ⟨C, U, ho, hx, fun a ha b hb => ?_⟩
  have ta := inward ha.2
  have tb := inward hb.2
  refine le_of_tendsto_of_tendsto
    ((((Soft.limit ⟨C, U, ho, ha.1, h⟩ ha.2).trend ha.2).comp ta).sub
      (((Soft.limit ⟨C, U, ho, hb.1, h⟩ hb.2).trend hb.2).comp tb)).norm
    (((ta.mono_right nhdsWithin_le_nhds).sub
      (tb.mono_right nhdsWithin_le_nhds)).norm.sqrt.const_mul C) ?_
  filter_upwards [ta.eventually (inter_mem_nhdsWithin _ (ho.mem_nhds ha.1)),
    tb.eventually (inter_mem_nhdsWithin _ (ho.mem_nhds hb.1))] with t ha hb using
    h _ ⟨ha.2, ha.1⟩ _ ⟨hb.2, hb.1⟩

variable [NormedSpace ℝ α]

/-- Interior C¹ with both function and derivative Hölder of order 1/2 near boundary. -/
structure Mild (f : Event → α) (x : Event) : Prop where
  diff : ∀ᶠ y in 𝓝 x, y ∈ neg → DifferentiableAt ℝ f y
  soft : Soft f neg x
  derivative : Soft (fderiv ℝ f) neg x

lemma Mild.data [CompleteSpace α] (h : Mild f x) : ∀ᶠ y in 𝓝 x, Data f y := by
  filter_upwards [h.diff, h.soft.ev, h.derivative.ev] with y d a b hy using
    ⟨a.limit hy, b.limit hy, d⟩

lemma Mild.reflected [CompleteSpace α] (h : Mild f x) (hx : x 0 = 0) :
    Soft (fderiv ℝ (reflect f)) left x := by
  obtain ⟨U, hu, ho, hu'⟩ := _root_.mem_nhds_iff.mp (reflect_ok h.data hx).2
  obtain ⟨C, V, hv, hv', hh⟩ := h.derivative.filled
  refine ⟨C, U ∩ V, ho.inter hv, ⟨hu', hv'⟩, fun a ha b hb => ?_⟩
  rw [hu ha.1.1, hu hb.1.1, grad_left ha.2, grad_left hb.2]
  exact hh _ ⟨ha.1.2, ha.2⟩ _ ⟨hb.1.2, hb.2⟩

open Metric

lemma soft_of_CAt (hf : CAt 1 f x) : Soft f s x := by
  obtain ⟨C, t, ht, hf⟩ := hf.exists_lipschitzOnWith
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem ht (ball_mem_nhds x (by norm_num : (0 : ℝ) < 1/2)))
  refine ⟨C, U, ho, hx, fun a ha b hb => (hf.norm_sub_le (hU ha.1).1 (hU hb.1).1).trans
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le ?_) C.coe_nonneg)⟩
  rw [← dist_eq_norm]
  have h : dist a b ≤ 1 := by
    linarith only [mem_ball.mp (hU ha.1).2, mem_ball.mp (hU hb.1).2,
      dist_triangle a x b, dist_comm b x]
  nlinarith only [h, dist_nonneg (x := a) (y := b)]

/-! ## Hölder control from the conormal bounds -/

omit [NormedSpace ℝ α] in
lemma make_soft (h : ∀ ⦃a b : ℋ Event⦄, Cv a x → Cv b x → Ev (a ∈ s) → Ev (b ∈ s) →
    (f a - f b) ≪ Real.sqrt ‖a-b‖) : Soft f s x := by
  obtain ⟨r, hr, hr'⟩ := exists_follows (l := 𝓝[>] (0 : ℝ))
    (p := fun r => 0 < r) (Eventually.frequently self_mem_nhdsWithin)
  have hc : Cv r 0 := hr.mono_right nhdsWithin_le_nhds
  have cv (a : ℋ Event) (ha : Ev (a ∈ ball x r)) : Cv a x :=
    Metric.tendsto_nhds.mpr fun _ he =>
      (ha.and (hc.ev (gt_mem_nhds he))).mono fun h => lt_trans h.1 h.2
  obtain ⟨C, _, hu⟩ := Dom.uniform (x := fun p : Event × Event => f p.1 - f p.2)
    (a := fun p => Real.sqrt ‖p.1-p.2‖) (p := fun p => p.1 ∈ ball x r ∩ s ∧ p.2 ∈ ball x r ∩ s)
    (fun p hp => h (cv _ (hp.mono fun h => h.1.1)) (cv _ (hp.mono fun h => h.2.1))
      (hp.mono fun h => h.1.2) (hp.mono fun h => h.2.2))
  obtain ⟨i, hr', _, hu⟩ := Eventually.exists (hr'.and hu)
  exact ⟨@C i, _, isOpen_ball, mem_ball_self hr',
    fun a ha b hb => by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hu (a, b) ⟨ha, hb⟩⟩

/-- Isotropic first derivative costs Y⁻¹ᐟ². -/
abbrev Slow (f : Event → α) (z : ℋ Event) :=
  ordinary.Sym 1 f z (fun _ => loss z) 1

/-! From derivative cost to Hölder.

Compare a and b to a common point further into interior by twice d = ‖a-b‖.
For each comparison, parameterize the segment quadratically so derivative
in parameter costs only √d.
-/

lemma loss_path (d t : ℝ) (hd : 0 ≤ d) (ht : 0 ≤ t)
    {y : Event} (hy : t^2 * d < - y 0) :
    ‖loss y * (t * d)‖ ≤ |Real.sqrt d| := by
  have h := Real.sqrt_le_sqrt hy.le
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht] at h
  have hy' : 0 < -y 0 := lt_of_le_of_lt (by positivity) hy
  rw [Real.norm_eq_abs, loss, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (Real.sqrt_pos.mpr hy')]
  simpa only [mul_assoc, Real.mul_self_sqrt hd] using
    mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg d)

lemma deeper (hf : ∀ z : ℋ Event, Cv z x → Ev (z ∈ neg) → Slow f z)
    {a v : ℋ Event} {d : ℋ ℝ} (hd : Cv d 0) (ha : Cv a x) (hv : v ≪ d)
    (hn : Ev (a ∈ neg)) (hi : Ev (0 ≤ d ∧ v 0 ≤ -d)) :
    (f a - f (a+v)) ≪ Real.sqrt d := by
  -- Path from a to a+v
  let p : ℋ (ℝ → Event) := fun t => a + t^2 • v
  refine Eq.mp ?_ (ordinary.dom_segment (x := 1) (y := 0) (f := fun t => f (p t))
    (s := Real.sqrt d) ?_)
  · simp [p]
  intro t ht
  rw [segment_symm, segment_eq_Icc zero_le_one] at ht
  have ht' : t ≪ 1 := Dom.of_le (by evt [ht]; simpa [abs_of_nonneg ht.1] using ht.2)
  have cv : Cv (p t) x := by
    have h := (ht'.pow 2).smul hv
    simp only [one_pow, one_mul] at h
    simpa only [add_zero] using ha.add (h.cv_zero hd)
  -- Along path, Y exceeds t²d
  have hy : Ev (t^2 * d < -(p t) 0) := by
    evt [hn, hi]
    change _ < -(a 0 + t^2 * v 0)
    linarith only [show a 0 < 0 from hn, mul_le_mul_of_nonneg_left hi.2 (sq_nonneg t)]
  have h := hf (p t) cv (by
    evt [hi, hy]
    exact neg_pos.mp ((mul_nonneg (sq_nonneg t) hi.1).trans_lt hy))
  -- Bound on derivative of composition
  have hf' := (h.drift.fderiv_iso (l := 0) le_rfl).val
  simp only [one_mul] at hf'
  have hu := hf'.eval (((Dom.refl (a := t)).const_mul 2).smul hv)
  have hb : (fderiv ℝ f (p t) ((2*t) • v)) ≪ Real.sqrt d :=
    hu.trans (Dom.of_le (by
      evt [hi, ht, hy]
      exact loss_path d t hi.1 ht.1 hy))
  have hh : Ev (HasDerivAt (fun t => f (p t)) (fderiv ℝ f (p t) ((2*t) • v)) t) := by
    evt [h.uc 1 le_rfl] with h
    apply h.diff1.hasFDerivAt.comp_hasDerivAt
    simpa [p] using (((hasDerivAt_id' t).pow 2).smul_const v).const_add a
  refine ⟨hh.mono (fun h => h.differentiableAt), ?_⟩
  rintro ⟨⟩
  exact hb.congr (hh.mono fun h => h.deriv.symm)

lemma soft (hf : ∀ z : ℋ Event, Cv z x → Ev (z ∈ neg) → Slow f z) : Soft f neg x := by
  apply make_soft
  intro a b ha hb na nb
  let d : ℋ ℝ := ‖a-b‖
  have hd : Cv d 0 := by simpa using (ha.sub hb).norm
  let v : ℋ Event := (-2*d) • axis Event 0
  have hv : v ≪ d := by
    simpa only [mul_one] using ((Dom.refl (a := d)).const_mul (-2)).smul (Dom.const (axis Event 0))
  have hd' : Ev (0 ≤ d ∧ v 0 ≤ -d ∧ (a-b+v) 0 ≤ -d) := Ev.all (by
    intro
    have h : (a-b) 0 ≤ d :=
      (le_abs_self _).trans (norm_le_pi_norm (a-b) 0)
    rw [Pi.add_apply, show v 0 = -2*d by simp [v]]
    have : 0 ≤ d := norm_nonneg _
    exact ⟨this, by linarith only [this], by linarith only [h]⟩)
  have wa := deeper hf hd ha hv na (hd'.mono fun h => ⟨h.1, h.2.1⟩)
  have wb := deeper hf hd hb (Dom.self_norm.add hv) nb (hd'.mono fun h => ⟨h.1, h.2.2⟩)
  refine (wa.sub wb).congr (Ev.all ?_)
  intro
  rw [show b + (a - b + v) = a + v by abel, sub_sub_sub_cancel_right]

lemma horiz {k l : ℕ∞} {r : ℋ ℝ} (h : Class k f z r) {i} (hi : i ≠ 0) (hl : l+1 ≤ k) :
    Class l (pd i f) z r := by
  simpa [cost, hi] using h.pd i hl

variable {k : ℕ∞}

namespace Bounds

lemma tangent (h : Bounds (k+1) f z) {i} (hi : i ≠ 0) : Bounds k (pd i f) z := by
  have he : Ev (pd 0 (pd i f) =ᶠ[𝓝 z] pd i (pd 0 f)) :=
    (h.zero.uc 2 (by enat_omega)).mono fun h =>
      (h.ev (by decide)).mono fun _ hy => pd_comm _ _ hy
  refine ⟨horiz h.zero hi (by enat_omega), (horiz h.one hi le_rfl).congr he,
    (horiz h.two hi le_rfl).congr ?_⟩
  evt [h.one.uc 2 (by enat_omega), he] with hr he
  filter_upwards [hr.ev (by decide), he.eventually_nhds] with y hr he
  rw [pd_congr _ he, pd_comm _ _ hr]

lemma toSlow (h : Class 1 f z 1) (d : pd 0 f z ≪ loss z)
    (hl : (1 : ℋ ℝ) ≪ loss z) : Slow f z := by
  refine (Drift.build1 h.uc (fun i => ?_)).sym h.val
  simp only [one_mul]
  by_cases hi : i = 0
  · subst i; exact d
  exact (horiz h hi (l := 0) le_rfl).val.trans hl

lemma slow (h : Bounds k f z) (hl : (1 : ℋ ℝ) ≪ loss z) : Slow f z :=
  toSlow (h.zero.lower (by enat_omega)) (h.one.val.trans hl) hl

lemma slow_pd (h : Bounds (k+1) f z) (hl : (1 : ℋ ℝ) ≪ loss z) (i) :
    Slow (pd i f) z := by
  by_cases hi : i = 0
  · subst i; exact toSlow (h.one.lower (by enat_omega)) h.two.val hl
  exact (h.tangent hi).slow hl

end Bounds

lemma mild (hx : x 0 = 0) (k : ℕ∞)
    (h : ∀ z : ℋ Event, Cv z x → Ev (z ∈ neg) → Bounds (k+1) f z) :
    Mild f x where
  diff := eventually_of_follows fun z hz => Ev.imp_iff.mpr fun hn =>
    ((h z hz hn).zero.uc 1 (by enat_omega)).mono fun h => h.diff1
  soft := soft fun z hz hn => (h z hz hn).slow (loss_ge hx hz hn)
  derivative := soft fun z hz hn =>
    Sym.fderiv_of_pd ((h z hz hn).slow_pd (loss_ge hx hz hn))

variable {H : Event → Mat 4}

/-! ## Hessian and metric properties -/

lemma mulCost {a b : Event → ℝ} (ha : Slow a z) (hb : Slow b z) :
    Slow (fun y => a y * b y) z := by simpa using ha.mul hb

lemma mulDom {r a b : ℋ ℝ} (ha : a ≪ 1) (hb : b ≪ r) : (a*b) ≪ r := by
  simpa only [one_mul] using ha.mul_real hb

lemma schouten_est (h : Bounds (k+1) H z) (hl : (1 : ℋ ℝ) ≪ loss z)
    (hd : Ev ((H z).det ≠ 0)) (hi : (H z).inv ≪ 1) :
    schouten H z ≪ loss z := by
  have h0 := h.slow hl
  have inv (i j) := ((h0.mat_inv hd hi).apply i).apply j
  have d (i j k) := ((h.slow_pd hl i).apply j).apply k
  have hc : Slow (christ H) z := by
    unfold christ
    simp_rw [div_eq_mul_inv]
    exact Sym.pi fun _ => Sym.pi fun _ => Sym.pi fun _ => Sym.sum _ fun _ _ =>
      mulCost (mulCost (inv ..) (((d ..).add (d ..)).sub (d ..))) (Sym.fixed _)
  have cp (i a b c) : pd i (christ H) z a b c ≪ loss z := by
    simpa only [one_mul] using
      ((((hc.pd i (l := 0) le_rfl).apply a).apply b).apply c).val
  have cv (a b c) := (((hc.apply a).apply b).apply c).val
  have rr (i j) : ric H z i j ≪ loss z :=
    Dom.sum _ fun _ _ => ((cp ..).sub (cp ..)).add
      ((Dom.sum _ fun _ _ =>
        (mulDom (cv ..) (cv ..)).sub (mulDom (cv ..) (cv ..))).trans hl)
  have sc : scal H z ≪ loss z :=
    Dom.sum Finset.univ fun i _ => Dom.sum Finset.univ fun j _ => mulDom (inv i j).val (rr i j)
  unfold schouten
  simp_rw [div_eq_inv_mul]
  refine Dom.pi fun _ => Dom.pi fun _ => Dom.const_mul ?_ _
  refine (rr ..).sub ?_
  simpa only [mul_one] using! (sc.const_mul _).mul_real ((h0.apply _).apply _).val

variable {v : DN.Field}

structure Output (G d : ℝ) (v : DN.Field) (H : Event → Mat 4) : Prop extends Pack G d v where
  matches_metric : Matches v H (strip G d)
  dn : Opt.DNOn 100 H (strip G d)

def piece (G : ℝ) (H : Event → Mat 4) : Far := ⟨Real.exp G, reflect H, 1⟩

lemma witness (hx : x 0 = 0) : ∃ z : ℋ Event, Cv z x ∧ Ev (z ∈ neg) := by
  have := HalfExtension.ne (show x ∈ left from hx.le)
  obtain ⟨z, hz, hn⟩ := exists_follows (p := fun y => y ∈ neg) (l := 𝓝[neg] x)
    (Eventually.frequently self_mem_nhdsWithin)
  exact ⟨z, hz.mono_right nhdsWithin_le_nhds, hn⟩

namespace Output

variable (h : Output G d v H)
include h

lemma estimates (hx : x ∈ edge d) (z : ℋ Event) (hz : Cv z x) (hn : Ev (z ∈ neg)) :
    Bounds 2 H z :=
  let ⟨_, t⟩ := Scri.tail h.toPack hx hz hn
  t.bounds h.matches_metric

lemma edge_mild (hx : x ∈ edge d) : Mild H x :=
  mild hx.1 1 (h.estimates hx)

lemma edge_reg (hx : x ∈ edge d) : CAt 1 (reflect H) x :=
  (reflect_ok (h.edge_mild hx).data hx.1).1

lemma edge_cv (hx : x ∈ edge d) (hz : Cv z x) (hn : Ev (z ∈ neg)) :
    Cv (H z) (reflect H x) :=
  (hz.post (h.edge_reg hx).continuousAt).congr_ev (hn.mono fun hn => (reflect_neg H hn).eq_of_nhds)

lemma optical (hx : x ∈ edge d) :
    Opt.Form x (reflect H x) ∧ Real.exp h.lapse.choose ≤ Opt.f x (reflect H x) := by
  obtain ⟨z, hz, hn⟩ := witness hx.1
  obtain ⟨_, t⟩ := Scri.tail h.toPack hx hz hn
  obtain ⟨M, hM, hf⟩ := t.limit h.matches_metric h.lapse.choose_spec
  rwa [tendsto_nhds_unique (h.edge_cv hx hz hn) hM]

lemma hessian (hx : x ∈ edge d) : hess (reflect H) uncY x = 0 := by
  obtain ⟨z, hz, hn⟩ := witness hx.1
  have hb : Bounds (1+1) H z := h.estimates hx z hz hn
  have hm := (h.optical hx).1
  have hu := hm.ret_neg
  have dh := hm.lorentz.det
  have hh := h.margin.2
  have hmem : Ev (z ∈ base (strip G d)) := by
    evt [hz.ev (base_edge hh hx G), hn] with hm hn
    exact interior_subset (hm hn)
  have hd := hmem.mono fun hm => (h.dn _ hm).metric.det
  have hs := schouten_est hb (loss_ge hx.1 hz hn) hd
    ((h.edge_cv hx hz hn).post (Mat.continuousAt_inv dh)).dom
  have hi : Cv ((-uncY z) * loss z) 0 := by
    have hr := hz.post Opt.continuous_ret.continuousAt
    have ht := time_cv hx.1 hz
    have hcv : Cv (Real.sqrt (-z 0) / ret z) 0 := by simpa using! ht.sqrt.div hr hu.ne
    refine hcv.congr_ev (Ev.all ?_)
    intro
    rw [loss, uncY, ← neg_div, div_mul_eq_mul_div, ← div_eq_mul_inv, Real.div_sqrt]
  have hc := ((Dom.refl (a := -uncY z)).smul hs).cv_zero hi
  have ct := (hess_reg (k := 0) (h.edge_reg hx) dh (Opt.contDiffAt_uncY hu)).continuousAt
  refine tendsto_nhds_unique (hz.post ct) (hc.congr_ev ?_)
  have he := fun y hy => hess_uncY (region G hh) (by decide) h.dn (z := y) hy
  evt [hn, hmem]
  rw [hess_congr (reflect_neg H hn) (EventuallyEq.refl _ _), he z hmem]

lemma edge_metric (hx : x ∈ edge d) : MetricAt 1 (reflect H) x := by
  refine ⟨h.edge_reg hx, ?_, (h.optical hx).1.lorentz.det⟩
  have hs : ∀ᶠ y in 𝓝 x, y ∈ left → (fill H y).Symm := by
    filter_upwards [base_edge h.margin.2 hx G,
      Opt.continuous_ret.continuousAt.eventually (gt_mem_nhds hx.2)] with y he hy hh
    rcases (show y 0 ≤ 0 from hh).eq_or_lt with hn | hn
    · rw [← reflect_left hh]
      exact (h.optical ⟨hn, hy⟩).1.lorentz.symm
    rw [fill_neg H hn]
    exact (h.dn y (interior_subset (he hn))).form.lorentz.symm
  filter_upwards [hs, (tendsto_A hx.1).eventually hs, (tendsto_B hx.1).eventually hs] with y a b c
  rcases le_total (y 0) 0 with hn | hn
  · rw [reflect_left hn]; exact a hn
  · rw [reflect_right hn]
    exact ((b A_left).smul _).sub (c (B_left hn))

lemma edge_tang (hx : x ∈ edge d) {i : Fin 4} (hi : i ≠ 0) :
    CAt 1 (pd i (reflect H)) x :=
  reflect_tangential hi (h.edge_mild hx).data
    (mild hx.1 0 fun z hz hn =>
      Bounds.tangent (k := 1) (h.estimates hx z hz hn) hi).data hx.1

/-! ### Construction of Far piece -/

lemma ok : (piece G H).OK (d/2) := by
  obtain ⟨hp, hd⟩ := h.margin
  let s := (piece G H).domain (d/2)
  have u (x) (hx : x ∈ s) : ret x < -1+d := by linarith [hx.2.2]
  have edge' (x) (hx : x ∈ s) (he : x 0 = 0) : x ∈ edge d := ⟨he, u x hx⟩
  have b (x) (hx : x ∈ s) (hn : x 0 < 0) : x ∈ base (strip G d) :=
    (base_strip hd x).mpr ⟨hx.1, hn, (u x hx).le⟩
  have dn (x) hx hn := h.dn _ (b x hx hn)
  have m (x) hx hn := (dn x hx hn).metric.congr (reflect_neg H hn)
  exact {
    gate_pos := Real.exp_pos _
    scale_pos := zero_lt_one
    d_pos := half_pos hp
    d_lt := by linarith only [hd]
    reg x hx := hx.2.1.eq_or_lt.elim (fun he => h.edge_metric (edge' x hx he))
      (fun hn => (m x hx hn).lower (by decide))
    interior x hx hn := (m x hx hn).reg
    vac x hx hn := by
      have he : Opt.phys (reflect H) =ᶠ[𝓝 x] Opt.phys H := by
        filter_upwards [reflect_neg H hn] with y he
        rw [Opt.phys, Opt.phys, he]
      exact (ric_congr he).trans ((dn x hx hn).vac (b x hx hn).2.1)
    holder x hx := by
      obtain ⟨C, U, ho, hu, hC⟩ : Soft (fderiv ℝ (reflect H)) left x := by
        rcases hx.2.1.eq_or_lt with he | hn
        · exact (h.edge_mild (edge' x hx he)).reflected he
        · exact soft_of_CAt ((m x hx hn).reg.fderiv_right (by decide))
      exact ⟨C, U ∩ left, inter_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu))
        (mem_of_superset self_mem_nhdsWithin (fun _ hx => hx.2.1)), hC⟩
    tangential x hx i := by
      rcases hx.2.1.eq_or_lt with he | hn
      · exact h.edge_tang (edge' x hx he) (Fin.succ_ne_zero i)
      · exact (m x hx hn).reg.pd _ (by decide)
    optical x hx := by
      rcases hx.2.1.eq_or_lt with he | hn
      · exact (h.optical (edge' x hx he)).1
      · change Opt.Form x (reflect H x)
        rw [(reflect_neg H hn).eq_of_nhds]
        exact (dn x hx hn).form
    round := by
      apply Compact.round (g := reflect H) h.toPack
      · intro y hy
        have neg : y.1.1 < 0 := ((region G hd).2 _ hy.1).1
        have hn : project y 0 < 0 := mul_neg_of_neg_of_pos neg hy.1.2.1
        exact (reflect_neg H hn).eq_of_nhds.trans (h.matches_metric _ hy)
      · intro x hx hu
        have he : x ∈ edge d := ⟨hx,hu.trans (lt_add_of_pos_right _ hp)⟩
        exact ⟨h.edge_metric he, (h.optical he).1, h.hessian he⟩
    bounded := ⟨_, Real.exp_pos _, fun x hx he => (h.optical (edge' x hx he)).2⟩
    scri x hx he := h.hessian (edge' x hx he)
  }

end Output

/-! ## Gate data and conclusion -/

lemma induced_phys {H' : Event → Mat 4} (F : X 3 → Event) (y : X 3)
    (hu : ret (F y) < 0) (hy : 0 < uncY (F y)) (hd : DifferentiableAt ℝ H (F y))
    (hd' : DifferentiableAt ℝ H' (F y))
    (he : H (F y) = H' (F y)) (hf : fderiv ℝ H (F y) = fderiv ℝ H' (F y)) :
    (induced F (Opt.phys H)).eval y = (induced F (Opt.phys H')).eval y := by
  have he' : Opt.phys H (F y) = Opt.phys H' (F y) := by rw [Opt.phys, Opt.phys, he]
  have hf' : fderiv ℝ (Opt.phys H) (F y) = fderiv ℝ (Opt.phys H') (F y) := by
    have ha : DifferentiableAt ℝ (fun y => (uncY y)⁻¹ ^ 2) (F y) :=
      ((Opt.differentiableAt_uncY hu).inv hy.ne').pow 2
    unfold Opt.phys
    rw [fderiv_fun_smul ha hd, fderiv_fun_smul ha hd', he, hf]
  unfold induced CData.eval second christ pd pullMetric
  simp only [he', hf']

lemma Output.match_gate (h : Output G d v H) {s : Set Plane} {γ : Event → Mat 4} {g : DN.Field}
    (hs : IsOpen s) (hl : lip G d ⊆ s) (hg : Sol 4 g s) (hm : Matches g γ s)
    (he : EqOn v g (tube (lip G d)))
    (hr : ∀ x ∈ gate (Real.exp G) d, ∀ᶠ y in 𝓝 x, Opt.DNAt 600 γ y)
    (y : X 3) (hy : 1 - d/2 ≤ len y) :
    (induced (X.cons (-Real.exp G)) (Opt.phys γ)).eval y =
      (induced (X.cons (-Real.exp G)) (piece G H).g).eval y := by
  let F := X.cons (d := 3) (-Real.exp G)
  obtain ⟨dp, hd⟩ := h.margin
  have hu : ret (F y) < -1+d := by
    rw [ret, X.tail_cons]
    linarith only [dp, hy]
  have he₀ : (F y) 0 = -Real.exp G := rfl
  have hn : (F y) 0 < 0 := by rw [he₀]; exact neg_neg_of_pos (Real.exp_pos _)
  have hu' : ret (F y) < 0 := by linarith only [hu, hd]
  have hb := (base_strip (G := G) hd (F y)).mpr ⟨he₀.ge, hn, hu.le⟩
  have dγ := (hr (F y) ⟨he₀, hu.le⟩).self_of_nhds.metric.reg.diff (by decide)
  have dH := (h.dn (F y) hb).metric.reg.diff (by decide)
  obtain ⟨ea, eb⟩ := Scri.trace h.toPack h.matches_metric hg hs hl hm he he₀ hu dH dγ
  have en := reflect_neg H hn
  rw [show (piece G H).g = Opt.phys (reflect H) by ext; simp [piece, Far.g]]
  exact (induced_phys F y hu' hb.2.1 (dH.congr_of_eventuallyEq en) dγ
    (en.eq_of_nhds.trans ea) (en.fderiv_eq.trans eb)).symm

end Wedge

open Wedge

-- end internal

/-- End stability: the model can evolve small perturbations to the conformal boundary. -/
public theorem Exterior.Model.ready {e : Exterior} {v : DN.Field} (hv : e.Model v) :
    e.Ready := /-impl-/ by
  refine ⟨hv.toBenchmark, fun {g d ε γ} hc => ?_⟩
  obtain ⟨G, rfl⟩ : ∃ G, g = Real.exp G := ⟨_, (Real.exp_log hc.gate_pos).symm⟩
  obtain ⟨w, hw⟩ := DN.exists_gateLift hv hc
  evt [Wedge.evolve hv hc hw, hw.sol, hc.dn] with hp hw hd
  obtain ⟨f, hf, he⟩ := hp
  obtain ⟨s, hs, hg, hv, hm⟩ := hw
  obtain ⟨H, hM, hD⟩ := hf.sol.existsMetric (by decide) (Wedge.region G hf.margin.2)
  have o : Output G d f H := ⟨hf, hM, hD⟩
  exact ⟨_, rfl, o.ok, o.match_gate hs hg hv hm he hd⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q
