module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Moving
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Energy
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Analytic.Order

/-!
# Acceleration tuning

Add the two satellites, at gap h^16 from the baseline crossings. We
want to vary their strengths while all source positions stay fixed. To
use the "moving" setup we therefore preserve **both** crossings, by
adjusting the tilt and the period parameter. The tilt adjustment can
also drag one far-field coefficient (later realized by varying one
source strength).

Tune both endpoint accelerations to zero. There is an analytic path
back to the baseline (satellites with strength zero), so if the
pitch-area test there is nonzero we detect it at some derivative order
at the tuned solution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open Newton.Extensions

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

/-! ## Baseline (no satellites) -/

namespace Bank

def solo (b : Bank) : Request := (b.par 1, orbit (b.par 1))

lemma par_cd {k : ℕ∞ω} {b : Bank} : ContDiffAt ℝ k (fun c : Bank => c.par 1) b :=
  (contDiffAt_id.prodMk contDiffAt_const).prodMk contDiffAt_const

lemma solo_cd : ContDiffAt ℝ ω solo 0 :=
  par_cd.prodMk (orbit_cd.ncomp par_cd rfl)

lemma solo_zero : solo 0 = (origin,circle) :=
  Prod.ext rfl orbit_origin

lemma solo_active : ∀ᶠ b in 𝓝 (0 : Bank), b.solo.Active := by
  have ht : Tendsto (fun c : Bank => c.par 1) (𝓝 0) (𝓝 origin) :=
    (par_cd (k := ω)).continuousAt
  exact (ht.eventually orbit_good).mono fun _ h => ⟨h⟩

end Bank

/-! ## Crossing control -/

abbrev Rig := Bank × ℝ × ℝ

namespace Rig
open scoped RealArith

def bank (r : Rig) := r.1
def drag (r : Rig) := r.2.1
def h (r : Rig) := r.2.2

def baseline (r : Rig) := r.bank.solo.trace
def target (r : Rig) := crossings (baseline r)
def seats (r : Rig) := sats r.target r.h

lemma baseline_zero : baseline 0 = circle :=
  orbit_origin

lemma target_zero : target 0 = side := by
  rw [target, baseline_zero]
  exact funext edge_cos

lemma baseline_cd : ContDiffAt ℝ ω baseline 0 :=
  (Bank.solo_cd.ncomp contDiffAt_fst rfl).snd

lemma target_cd : ContDiffAt ℝ ω target 0 :=
  baseline_cd.nmap crossings

/-- Inputs include scaled satellite strengths κ. Unknowns are the tilt
adjustment and the period adjustment. -/
abbrev Input := Rig × Two

def adjust (r : Rig) (d : ℝ) : Bank :=
  (r.bank.tilt + d, r.bank.d, r.bank.a + Pi.single 0 (r.drag*d))

def attempt (y : Input × Two) : Moving :=
  ((adjust y.1.1 (y.2 0), 1 + y.2 1), y.1.1.h, y.1.2)

def mismatch (y : Input × Two) : Two :=
  crossings (attempt y).track - target y.1.1

lemma adjust_zero (r : Rig) : adjust r 0 = r.bank := by
  rw [adjust, mul_zero, Pi.single_zero, add_zero, add_zero]
  rfl

lemma adjust_pure (t : ℝ) : adjust 0 t = pureBank t := by
  change (0 + t, (0:Four), (0:Four) + Pi.single 0 (0*t)) = _
  rw [zero_mul, Pi.single_zero, zero_add, zero_add]
  rfl

lemma attempt_raw (r : Rig) (κ : Two) :
    attempt ((r,κ),0) = ((r.bank,1),r.h,κ) := by
  change ((adjust r 0, 1+0),_,_) = _
  rw [adjust_zero, add_zero]

lemma attempt_zero : attempt (0,0) = Moving.base :=
  attempt_raw 0 0

lemma attempt_cd {k : ℕ∞ω} {y : Input × Two} :
    ContDiffAt ℝ k attempt y := by
  have hd : ContDiffAt ℝ k (fun z : Input × Two => z.2 0) y :=
    contDiffAt_snd.nmap (ContinuousLinearMap.proj 0 : Two →L[ℝ] ℝ)
  have hr : ContDiffAt ℝ k (fun z : Input × Two => z.1.1) y := contDiffAt_fst.fst
  have hb : ContDiffAt ℝ k (fun z : Input × Two => adjust z.1.1 (z.2 0)) y :=
    (hr.fst.fst.add hd).prodMk (hr.fst.snd.fst.prodMk
      (hr.fst.snd.snd.add ((hr.snd.fst.mul hd).nmap (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0))))
  exact (hb.prodMk (contDiffAt_const.add
    (contDiffAt_snd.nmap (ContinuousLinearMap.proj 1 : Two →L[ℝ] ℝ)))).prodMk
    (hr.snd.snd.prodMk contDiffAt_fst.snd)

lemma mismatch_zero : mismatch (0,0) = 0 := by
  rw [mismatch, attempt_zero, Moving.track_base]
  change _ - crossings (baseline 0) = _
  rw [baseline_zero, sub_self]

lemma mismatch_cd {k : ℕ∞ω} {y : Input × Two}
    (hm : ContDiffAt ℝ k Moving.track (attempt y))
    (ht : ContDiffAt ℝ k target y.1.1) :
    ContDiffAt ℝ k mismatch y :=
  ((hm.ncomp attempt_cd rfl).nmap crossings).sub (ht.ncomp contDiffAt_fst.fst rfl)

lemma cd_base : ContDiffAt ℝ 1 mismatch (0,0) := by
  refine mismatch_cd ?_ (target_cd.of_le le_top)
  rw [attempt_zero]
  exact Moving.track_cd

lemma tends : Tendsto attempt (𝓝 (0,0)) (𝓝 Moving.base) := by
  rw [← attempt_zero]
  exact (attempt_cd (k := ω)).continuousAt

private def jac := fderiv ℝ (fun x => mismatch (0,x)) 0

private lemma jac_dir {s : ℝ} {X : ℝ → Two} {d : Two}
    (hx : Tan s X 0 d) {y : Track}
    (hy : Tan s (fun t => orbit (Period.par (X t 0) (1+X t 1))) circle y) :
    jac d = crossings y := by
  have cd : ContDiffAt ℝ 1 (fun x => mismatch (0,x)) 0 :=
    cd_base.ncomp (contDiffAt_const.prodMk contDiffAt_id) rfl
  have hd := hx.bind (cd.differentiableAt (by simp)).hasFDerivAt
  have ht := hx.deriv.continuousAt.tendsto
  rw [hx.value] at ht
  apply hd.deriv.unique
  refine ((hy.map crossings).deriv.sub_const (target 0)).congr_of_eventuallyEq ?_
  have hc := tends.comp (tendsto_const_nhds.prodMk_nhds ht)
  filter_upwards [hc.eventually Moving.track_off] with t he
  have hp : (attempt (0,X t)).reg = Period.par (X t 0) (1 + X t 1) :=
    congrArg (fun b : Bank => b.par _) (adjust_pure _)
  rw [mismatch, show (attempt (0,X t)).track = orbit _ from he rfl, Function.comp_apply, hp]
  rfl

private lemma jac_tilt (j : Fin 2) : jac ![1,0] j = 3 := by
  have hx : Tan 0 (fun t : ℝ => (![t,0] : Two)) 0 ![1,0] := by
    refine ⟨funext fun i => ?_, hasDerivAt_pi.mpr fun i => ?_⟩
    · fin_cases i <;> rfl
    · fin_cases i
      · exact hasDerivAt_id ..
      · exact hasDerivAt_const ..
  have hy : Tan 0 (fun t => orbit (Period.par t (1+0))) circle (deriv tilted 0) := by
    rw [add_zero]
    exact tilted_tangent
  rw [jac_dir hx hy]
  change ((deriv tilted 0) (edge j)).z.re = _
  rw [tilted_tip]
  change (cis _ * (⟨3 * Real.cos (edge j), _⟩ : ℂ)).re = _
  rw [edge_cis, edge_cos, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change side j * (3 * side j) = _
  rarith [side_sq j]

private lemma jac_period (j : Fin 2) : jac ![0,1] j = side j := by
  have hx : Tan 1 (fun t : ℝ => (![0,t-1] : Two)) 0 ![0,1] := by
    refine ⟨?_, hasDerivAt_pi.mpr fun i => ?_⟩
    · rw [sub_self]
      funext i
      fin_cases i <;> rfl
    · fin_cases i
      · exact hasDerivAt_const ..
      · exact (hasDerivAt_id _).sub_const _
  have hy : Tan 1 (fun t => orbit (Period.par 0 (1+(t-1)))) _ _ :=
    Period.dilation.eq fun t => by rw [add_sub_cancel ..]
  rw [jac_dir hx hy]
  change (Period.gen (circle (edge j))).z.re = _
  rw [Period.gen_z]
  exact edge_cos _

lemma pivot : Pivot mismatch 0 0 0 := by
  refine ⟨mismatch_zero, cd_base, ?_⟩
  suffices hs : Function.Surjective jac from
    ⟨(LinearMap.injective_iff_surjective (f := jac.toLinearMap)).mpr hs, hs⟩
  intro x
  refine ⟨((x 0 + x 1) / 6) • ![1,0] + ((x 0 - x 1) / 2) • ![0,1], ?_⟩
  rw [map_add, map_smul, map_smul]
  funext j
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, jac_tilt,
      jac_period]
  fin_cases j <;> norm_num [side] <;> rarith

def shift : Input → Two := roots mismatch 0

def plan (x : Input) : Moving := attempt (x,shift x)

def trace (x : Input) := (plan x).track

def task (x : Input) : Moving.Problem := (plan x,trace x)

lemma shift_zero : shift 0 = 0 := pivot.solve_self

lemma shift_cd : ContDiffAt ℝ 1 shift 0 := pivot.roots_cd

lemma plan_zero : plan 0 = Moving.base := by
  rw [plan, shift_zero, attempt_zero]

lemma plan_cd : ContDiffAt ℝ 1 plan 0 :=
  attempt_cd.ncomp (contDiffAt_id.prodMk shift_cd) rfl

lemma trace_zero : trace 0 = circle := by
  rw [trace, plan_zero, Moving.track_base]

lemma trace_cd : ContDiffAt ℝ 1 trace 0 :=
  Moving.track_cd.ncomp plan_cd plan_zero

structure Right (x : Input) : Prop where
  settled : Moving.Settled (task x)
  fixed : crossings (trace x) = x.1.target
  positive (j : Fin 2) : 0 < side j * (trace x (edge j)).n.re

private lemma positive (j : Fin 2) :
    ∀ᶠ x in 𝓝 (0 : Input), 0 < side j * (trace x (edge j)).n.re := by
  have h : ContinuousAt (fun x => (trace x (edge j)).n.re) 0 :=
    (((Traces.mk trace_cd).n.re).at_time _).continuousAt
  apply (continuousAt_const.mul h).eventually (lt_mem_nhds _)
  rw [Pi.mul_apply, trace_zero]
  change 0 < side j * Real.cos (edge j)
  rw [edge_cos, ← sq, side_sq]
  exact zero_lt_one

lemma launch :
    ∀ᶠ x in 𝓝 (0 : Input), x.1.h ≠ 0 →
      Right x ∧ ContDiffAt ℝ ω shift x ∧ ContDiffAt ℝ ω task x := by
  have ht := plan_cd.continuousAt.tendsto
  rw [plan_zero] at ht
  have hr : Tendsto (@Prod.fst Rig Two) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  filter_upwards [
    pivot.roots_spec,
    ht.eventually Moving.track_launch,
    eventually_all.mpr positive,
    hr.eventually (target_cd.eventually (by simp))
  ] with x hp ht hpos hr hx
  obtain ⟨hm, hs⟩ := ht hx
  have cd : ContDiffAt ℝ ω shift x := hp.2 (mismatch_cd hm hr)
  refine ⟨⟨hs, sub_eq_zero.mp hp.1, hpos⟩, cd, ?_⟩
  have cp : ContDiffAt ℝ ω plan x := attempt_cd.ncomp (contDiffAt_id.prodMk cd) rfl
  exact cp.prodMk (hm.ncomp cp rfl)

lemma launch_raw :
    ∀ᶠ r in 𝓝 (0 : Rig), shift (r,0) = 0 ∧ trace (r,0) = baseline r := by
  have ht : Tendsto (fun r : Rig => ((r,(0:Two)),(0:Two))) (𝓝 0) (𝓝 (0,0)) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  filter_upwards [ht.eventually (tends.eventually Moving.track_off),
    ht.eventually pivot.roots_unique] with r he hu
  have e : (attempt ((r,0),0)).track = baseline r := by
    rw [he rfl, attempt_raw]
    rfl
  have hz : shift (r,0) = 0 :=
    hu (sub_eq_zero.mpr (congrArg crossings e))
  refine ⟨hz, ?_⟩
  rw [trace, plan, hz, e]

/-! ## Tuning endpoint accelerations -/

/-- Now use actual satellite strengths (in units of the gap). -/
abbrev Trial := Rig × Two

def wire (y : Trial) : Input := (y.1, y.1.h • y.2)

def bankAt (y : Trial) := (plan (wire y)).bank

def masses (y : Trial) : Two :=
  fun j => gap y.1.h * y.2 j

def mission (y : Trial) : Request :=
  (Moving.actual (task (wire y)), trace (wire y))

/-- Force at the crossing minus the contribution from the immediately
adjacent satellite. -/
def rest (y : Trial) (j : Fin 2) : ℂ :=
  (bankAt y).field (y.1.target j) +
    masses y j.rev * (((y.1.target j : ℂ) - y.1.seats j.rev))⁻¹

def kick (y : Trial) : Two :=
  fun j => side j * (rest y j).re - y.2 j

lemma wire_zero (v : Two) : wire (0,v) = 0 :=
  Prod.ext rfl (zero_smul ℝ v)

lemma wire_off (r : Rig) : wire (r,0) = (r,0) :=
  Prod.ext rfl (smul_zero _)

lemma wire_cd {k : ℕ∞ω} {y : Trial} : ContDiffAt ℝ k wire y :=
  contDiffAt_fst.prodMk (contDiffAt_fst.snd.snd.smul contDiffAt_snd)

lemma power_eq (y : Trial) :
    (plan (wire y)).power = masses y := by
  funext j
  change (y.1.h * y.2 j) * y.1.h ^ 15 = y.1.h ^ 16 * y.2 j
  rarith

lemma seats_zero : seats 0 = side := by
  funext j
  rw [seats, sats, target_zero]
  change side j + side j * 0^16 = _
  rarith

lemma seat_cd (j : Fin 2) :
    ContDiffAt ℝ ω (fun r : Rig => r.seats j) 0 :=
  (target_cd.nmap (ContinuousLinearMap.proj j)).add
    (contDiffAt_const.mul (contDiffAt_snd.snd.pow 16))

lemma bankAt_zero (v : Two) : bankAt (0,v) = 0 := by
  rw [bankAt, wire_zero, plan_zero]
  rfl

lemma rest_zero (v : Two) (j : Fin 2) :
    rest (0,v) j = (side j : ℂ) := by
  have m : masses (0,v) j.rev = 0 := by
    change 0^16 * _ = 0
    rarith
  rw [rest, bankAt_zero, m, Complex.ofReal_zero, zero_mul, add_zero]
  change Bank.field 0 (target 0 j) = _
  rw [target_zero, ← edge_cis]
  exact (World.field_blank _ 0 _).symm.trans (round_g _)

lemma rest_cd (v : Two) (j : Fin 2) :
    ContDiffAt ℝ 1 (fun y => rest y j) (0,v) := by
  have hb : ContDiffAt ℝ 1 bankAt (0,v) :=
    (plan_cd.ncomp wire_cd (wire_zero v)).fst.fst
  have ht : ContDiffAt ℝ 1 (fun y : Trial => (y.1.target j : ℂ)) (0,v) :=
    (((target_cd.of_le le_top).ncomp contDiffAt_fst rfl).nmap
      (ContinuousLinearMap.proj j)).nmap Complex.ofRealCLM
  have hc : (bankAt (0,v)).Clear (target 0 j) := by
    rw [bankAt_zero, target_zero, ← edge_cis]
    exact (circle_good.ok (edge j)).clear.1
  have hm : ContDiffAt ℝ 1 (fun y : Trial => masses y j.rev) (0,v) :=
    (contDiffAt_fst.snd.snd.pow 16).mul
      (contDiffAt_snd.nmap (ContinuousLinearMap.proj j.rev : Two →L[ℝ] ℝ))
  have hs : ContDiffAt ℝ 1 (fun y : Trial => (y.1.seats j.rev : ℂ)) (0,v) :=
    (((seat_cd _).of_le le_top).ncomp contDiffAt_fst rfl).nmap Complex.ofRealCLM
  have he : (target 0 j : ℂ) - seats 0 j.rev ≠ 0 := by
    rw [target_zero, seats_zero]
    fin_cases j
    · change ((1:ℝ) : ℂ) - ((-1:ℝ) : ℂ) ≠ 0
      norm_num
    · change ((-1:ℝ) : ℂ) - ((1:ℝ) : ℂ) ≠ 0
      norm_num
  exact (((Traces.base hb).bank (.base ht) (fun _ => hc)).at_time start).add
    ((hm.nmap Complex.ofRealCLM).mul ((ht.sub hs).inv he))

lemma kick_zero (v : Two) : kick (0,v) = 1 - v := by
  funext j
  rw [kick, rest_zero, Complex.ofReal_re, ← sq, side_sq]
  rfl

lemma kick_cd : ContDiffAt ℝ 1 kick (0,1) :=
  contDiffAt_pi.mpr fun j =>
    (contDiffAt_const.mul ((rest_cd _ j).nmap Complex.reCLM)).sub
      (contDiffAt_snd.nmap (ContinuousLinearMap.proj j : Two →L[ℝ] ℝ))

def matrix (r : Rig) (v : Two) := fderiv ℝ (fun u => kick (r,u)) v

lemma matrix_zero : matrix 0 1 = -(ContinuousLinearMap.id ℝ Two) := by
  rw [matrix, funext kick_zero]
  exact ((hasFDerivAt_id _).const_sub 1).fderiv

lemma kick_pivot : Pivot kick 0 1 0 where
  value := (kick_zero _).trans (sub_self _)
  cd := kick_cd
  bij := by
    change Function.Bijective (matrix 0 1)
    rw [matrix_zero]
    exact (show Function.Involutive (Neg.neg : Two → Two) from neg_neg).bijective

def tune := roots kick 1

lemma tune_zero : tune 0 = 1 :=
  kick_pivot.solve_self

lemma tune_cd : ContDiffAt ℝ 1 tune 0 :=
  kick_pivot.roots_cd

lemma tune_pivot : ∀ᶠ r in 𝓝 (0 : Rig), Pivot kick r (tune r) 0 := by
  have hc : ContDiffAt ℝ 1 kick (0,tune 0) := by rw [tune_zero]; exact kick_cd
  have hm : ContinuousAt (fun r => matrix r (tune r)) 0 :=
    (hc.fderiv (f := fun r v => kick (r,v))
      (tune_cd.of_le (show (0 : ℕ∞ω) ≤ 1 by simp)) (by simp)).continuousAt
  have hu : IsUnit (matrix 0 (tune 0)) := by
    rw [tune_zero]
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr kick_pivot.bij
  filter_upwards [hm (Units.isOpen.mem_nhds hu), kick_pivot.roots_spec,
    kick_pivot.graph.eventually (kick_cd.eventually (by simp))]
    with r hu hr hc
  exact ⟨hr.1, hc, ContinuousLinearMap.isUnit_iff_bijective.mp hu⟩

/-! ## Connecting the tests to the tuning variables -/

structure Sound (y : Trial) : Prop where
  right : Right (wire y)
  cd : ContDiffAt ℝ ω mission y
  ctrl : ContDiffAt ℝ ω (shift ∘ wire) y

namespace Sound

variable {y : Trial}

lemma active (hy : Sound y) : (mission y).Active :=
  ⟨hy.right.settled.good⟩

lemma gap_ne (hy : Sound y) : gap y.1.h ≠ 0 :=
  pow_ne_zero _ hy.right.settled.gap

lemma world (hy : Sound y) :
    (mission y).world = (bankAt y, y.1.seats, masses y) := by
  refine Prod.ext rfl (Prod.ext ?_ (power_eq y))
  exact congrArg (fun c => sats c y.1.h) hy.right.fixed

lemma edge_z (hy : Sound y) (j : Fin 2) :
    ((mission y).X (edge j)).z = (y.1.target j : ℂ) := by
  rw [hy.active.half_eq]
  exact (hy.right.settled.edge_pos j).trans
    (congrArg (fun c : Two => (c j : ℂ)) hy.right.fixed)

lemma edge_n (hy : Sound y) (j : Fin 2) :
    ((mission y).X (edge j)).n.im = 0 := by
  rw [hy.active.half_eq]
  fin_cases j
  · exact hy.active.solution.start_axis _
  · exact hy.active.solution.finish_axis _

lemma normal (hy : Sound y) (j : Fin 2) :
    side j * ((mission y).X (edge j)).n.re = (mission y).M (edge j) := by
  have hp : 0 < side j * ((mission y).X (edge j)).n.re := by
    rw [hy.active.half_eq]
    exact hy.right.positive j
  rw [← sq_eq_sq₀ hp.le (hy.active.M_pos _).le, hy.active.M_sq, Phase.m, dot, hy.edge_n,
    mul_pow, side_sq]
  rarith

lemma sum_split (j : Fin 2) (f : Fin 2 → ℂ) : ∑ i, f i = f j.rev + f j := by
  rw [Fin.sum_univ_two]
  fin_cases j
  · exact add_comm _ _
  · rfl

lemma edge_force (hy : Sound y) (j : Fin 2) :
    side j * ((mission y).g (edge j)).re = kick y j := by
  have e : masses y j * (y.1.target j - y.1.seats j)⁻¹ = -(side j * y.2 j) := by
    have hn : y.1.target j - y.1.seats j ≠ 0 := by
      rw [seats, sats, ← sub_sub, sub_self, zero_sub]
      exact neg_ne_zero.mpr (mul_ne_zero (by intro h; simpa [h] using side_sq j) hy.gap_ne)
    rw [← div_eq_mul_inv, div_eq_iff hn, seats, sats, masses]
    rarith [side_sq j * (y.2 j * gap y.1.h)]
  change side j * ((mission y).world.field _).re = _
  rw [hy.edge_z, hy.world, World.field, sum_split j, ← add_assoc]
  simp only [World.den, World.power, World.loc, World.bank, Complex.conj_ofReal]
  change side j * (rest y j +
    masses y j * ((y.1.target j : ℂ) - y.1.seats j)⁻¹).re = _
  rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, ← Complex.ofReal_mul, e, Complex.add_re,
    Complex.ofReal_re, kick]
  rarith [side_sq j * (y.2 j)]

lemma bends (hy : Sound y) : (mission y).bends = (2:ℝ) • kick y := by
  funext j
  let o := mission y
  have eb : o.bends j = o.B (edge j) := by fin_cases j <;> rfl
  change o.bends j = 2 * kick y j
  rw [eb, ← hy.edge_force]
  have hm := (hy.active.M_pos (edge j)).ne'
  have hl := hy.active.ell.ne'
  have hr : ((mission y).X (edge j)).n.re = side j * (mission y).M (edge j) := by
    rw [← hy.normal, ← mul_assoc, ← sq, side_sq, one_mul]
  unfold o
  rw [Request.B, Request.A, Request.b, Param.b, bend, dot,
    hy.edge_n, zero_mul, add_zero, hr, ← hy.active.M_sq]
  unfold Request.g
  unfold Request.ell at hl ⊢
  field_simp

end Sound

lemma sound_near (v : Two) :
    ∀ᶠ y in 𝓝 ((0,v) : Trial), y.1.h ≠ 0 → Sound y := by
  have ht : Tendsto wire (𝓝 (0,v)) (𝓝 0) := by
    simpa only [wire_zero] using
      (wire_cd (k := ω) (y := (0,v))).continuousAt.tendsto
  filter_upwards [ht.eventually launch] with y hy hn
  obtain ⟨hr,hc,ht⟩ := hy hn
  have h := ht.ncomp wire_cd rfl
  exact ⟨hr, (Moving.actual_cd.ncomp h rfl).prodMk h.snd, hc.ncomp wire_cd rfl⟩

/-! ## Analytic return -/

def radius := ‖(1:Two)‖ + 1

lemma all_sound :
    ∀ᶠ r in 𝓝 (0 : Rig), r.h ≠ 0 → ∀ v, ‖v‖ ≤ radius → Sound (r,v) := by
  let U := {y : Trial | y.1.h ≠ 0 → Sound y}
  have h : ({0} : Set Rig) ×ˢ Metric.closedBall 0 radius ⊆ interior U := by
    rintro ⟨r,v⟩ ⟨hr,_⟩
    obtain rfl : r = 0 := hr
    exact mem_interior_iff_mem_nhds.mpr (sound_near v)
  obtain ⟨s,t,hs,_,h₁,h₂,h₃⟩ := generalized_tube_lemma
    isCompact_singleton (isCompact_closedBall _ _) isOpen_interior h
  filter_upwards [hs.mem_nhds (h₁ (mem_singleton 0))] with r hr hn v hv
  exact (interior_subset (h₃ (a := (r,v))
    ⟨hr, h₂ (by simpa [Metric.mem_closedBall] using hv)⟩)) hn

private lemma finite_order {f : ℝ → ℝ} (h : AnalyticOnNhd ℝ f (Icc 0 1)) (hn : f 1 ≠ 0) :
    ∃ n, iteratedDeriv n f 0 ≠ 0 := by
  have hz : (0:ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  by_contra! he
  apply hn
  have ha : analyticOrderAt f 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.mpr fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (h 0 hz)).mpr
        (fun i _ => he i)
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc hz
    (analyticOrderAt_eq_top.mp ha) (right_mem_Icc.mpr zero_le_one)

def setting (r : Rig) (θ : Two) : Trial := (r,r.tune + θ)
def mainOrbit (r : Rig) (θ : Two) := mission (r.setting θ)
def control (r : Rig) (θ : Two) := shift (wire (r.setting θ))

lemma setting_zero (r : Rig) : r.setting 0 = (r,r.tune) :=
  Prod.ext rfl (add_zero _)

lemma setting_cd {r : Rig} {θ : Two} :
    ContDiffAt ℝ ω (r.setting) θ :=
  contDiffAt_const.prodMk (contDiffAt_const.add contDiffAt_id)

/-- Baseline is part of the trial family; at v=0 the satellites have
strength zero, although their loci are retained for the pole check. -/
lemma test_off :
    ∀ᶠ r in 𝓝 (0 : Rig), test (mission (r,0)) = test r.bank.solo := by
  filter_upwards [launch_raw] with r hr
  let p : Moving := ((r.bank,1),r.h,0)
  have ep : plan (r,0) = p := by rw [plan, hr.1, attempt_raw]
  have hz : p.power = 0 := funext fun _ => zero_mul _
  rw [mission, wire_off, task, ep, hr.2]
  change test (((r.bank,_,p.power),1),r.baseline) =
    test (((r.bank,0,0),1),r.baseline)
  rw [hz]
  apply test_same
  funext z
  rw [World.field_blank, World.field_blank]

/-- Successful family (before open tests). -/
structure Tuned (r : Rig) : Prop where
  pivot : Pivot kick r r.tune 0
  bound : ‖r.tune‖ < radius
  sound (v) : ‖v‖ ≤ radius → Sound (r,v)
  rank : test (mission (r,0)) ≠ 0

lemma tuned :
    ∀ᶠ r in 𝓝 (0 : Rig), r.h ≠ 0 → test r.bank.solo ≠ 0 → r.Tuned := by
  have hb : ‖tune 0‖ < radius := by rw [tune_zero, radius]; linarith
  filter_upwards [tune_pivot, all_sound, test_off,
    tune_cd.continuousAt.norm (gt_mem_nhds hb)] with r hp hs he hb hn hr
  exact ⟨hp,hb,hs hn,he.trans_ne hr⟩

namespace Tuned

variable {r : Rig} (hr : r.Tuned)
include hr

lemma around : ∀ᶠ θ in 𝓝 (0 : Two), Sound (r.setting θ) := by
  have ht := (setting_cd (r := r) (θ := 0)).snd.continuousAt.tendsto
  rw [setting_zero] at ht
  exact (ht.norm.eventually (eventually_lt_nhds hr.bound)).mono fun _ h => hr.sound _ h.le

lemma center : Sound (r.setting 0) :=
  hr.around.self_of_nhds

lemma control_cd : ContDiffAt ℝ ω r.control 0 :=
  hr.center.ctrl.ncomp setting_cd rfl

lemma main_cd : ContDiffAt ℝ ω r.mainOrbit 0 :=
  hr.center.cd.ncomp setting_cd rfl

lemma bends : (r.mainOrbit 0).bends = 0 := by
  rw [mainOrbit, hr.center.bends, setting_zero, hr.pivot.value, smul_zero]

lemma edge_re (j : Fin 2) : ((r.mainOrbit 0).g (edge j)).re = 0 := by
  have e := hr.center.edge_force j
  rw [show kick (r.setting 0) = 0 by rw [setting_zero, hr.pivot.value]] at e
  exact (mul_eq_zero.mp e).resolve_left (by intro h; simpa [h] using side_sq j)

lemma transverse :
    Function.Injective (fderiv ℝ (fun θ => (r.mainOrbit θ).bends) 0) := by
  have hd : HasFDerivAt (fun v => kick (r,v)) (matrix r r.tune) r.tune :=
    ((hr.pivot.cd.ncomp (contDiffAt_const.prodMk contDiffAt_id) rfl).differentiableAt
      (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (fun v => kick (r,v)) (matrix r r.tune) (r.tune + 0) := by
    rw [add_zero]
    exact hd
  have hb : HasFDerivAt (fun θ => kick (r.setting θ)) (matrix r r.tune) 0 :=
    hd'.comp (f := fun θ => r.tune + θ) 0 ((hasFDerivAt_id _).const_add _)
  have hz : HasFDerivAt (fun θ => (r.mainOrbit θ).bends) ((2:ℝ) • matrix r r.tune) 0 :=
    (hb.const_smul _).congr_of_eventuallyEq (hr.around.mono fun _ h => h.bends)
  rw [hz.fderiv]
  exact fun _ _ e => hr.pivot.bij.injective
    (smul_right_injective _ (show (2:ℝ) ≠ 0 by norm_num) e)

lemma order :
    ∃ (n : ℕ) (u : Two), iteratedDeriv n (fun t : ℝ => mark (r.mainOrbit (t • u))) 0 ≠ 0 := by
  let f (t : ℝ) := mark (r.mainOrbit (t • -r.tune))
  have hs (t : ℝ) (ht : t ∈ Icc 0 1) : Sound (r.setting (t • -r.tune)) := by
    apply hr.sound
    rw [smul_neg, ← sub_eq_add_neg,
      show r.tune - t • r.tune = (1-t) • r.tune by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans hr.bound.le
  have ha : AnalyticOnNhd ℝ f (Icc 0 1) := by
    intro t ht
    have hc : ContDiffAt ℝ ω (fun s : ℝ => r.setting (s • -r.tune)) t :=
      setting_cd.ncomp (contDiffAt_id.smul contDiffAt_const) rfl
    have h := hs t ht
    exact (h.active.mark_cd.ncomp (h.cd.ncomp hc rfl) rfl).analyticAt
  have hn : f 1 ≠ 0 := by
    unfold f
    apply mul_ne_zero
    · rw [one_smul, mainOrbit, setting, add_neg_cancel]
      exact hr.rank
    · exact pow_ne_zero _ (hs 1 (right_mem_Icc.mpr zero_le_one)).active.solution.shear_ne
  obtain ⟨n,h⟩ := finite_order ha hn
  exact ⟨n,-r.tune,h⟩

end Tuned
end Rig

/-! ## Infinitesimal regimes for the open tests

Back to the ultrapower, for obtaining all the open conditions. We only
need tests on a single middle orbit for each family. Package how close
it is to the pure tilted solution, and how the satellites sit relative
to it.
-/

structure Profile (o : Hy Request) (t : Hy ℝ) : Prop where
  tiny : Tiny t
  active : Ev o.Active
  tilt : o.world.bank.tilt - t ≺ t
  d : o.world.bank.d ⇝₀ 0
  a : ‖o.world.bank.a‖ ≺ t
  period : o.ell - 1 ≺ t
  trace : ‖o.trace - tilted t‖ ≺ t
  delay : lag o.par o.trace ⇝₀ lag origin circle

def Bare (o : Hy Request) : Prop :=
  Ev (o.world.loc = 0 ∧ o.world.power = 0)

structure Loaded (o : Hy Request) (t h : Hy ℝ) : Prop where
  positive : Ev (0 < t)
  step : Ev (0 < h)
  small : h ≺ t
  poles : Ev (o.world.loc = sats (crossings o.trace) h)
  masses (j : Fin 2) : o.world.power j / gap h ⇝₀ 1
  tuned (j : Fin 2) : Ev ((o.g (edge j)).re = 0)

structure Example (o : Hy Request) (t : Hy ℝ) : Prop extends Profile o t where
  cases : Bare o ∨ ∃ h : Hy ℝ, Loaded o t h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StrictBound.qtoL {x y z : Hy ℝ} (h : x ≺ z)
    (he : Ev (x = y)) : y ≺ z :=
  (Bound.of_ev_eq (he.mono Eq.symm)).trans_strict h

namespace Thin

variable {b : Hy Bank} (hb : Thin b)

lemma bare (b : Hy Bank) : Bare b.solo := .of_forall ⟨rfl,rfl⟩

include hb in
lemma example_solo : Example b.solo b.tilt where
  tiny := hb.tiny
  active := hb.tends.ev Bank.solo_active
  tilt := (strict_zero_iff.mpr hb.tiny.ne).qtoL (.of_forall (sub_self _).symm)
  d := hb.d
  a := hb.far_tilt
  period := (strict_zero_iff.mpr hb.tiny.ne).qtoL (.of_forall (sub_self _).symm)
  trace := hb.to_tilt.bound.trans_strict hb.far_tilt
  delay := (hb.par.prodMk hb.regular).map_nhds circle_good.ok.lag_cd.continuousAt
  cases := .inl (bare _)

end Thin

section
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x y : Hy (E × F)} {r : Hy ℝ}

lemma Close.fst (h : Close r x y) : Close r x.1 y.1 :=
  h.map (ContinuousLinearMap.fst ..)

lemma Close.snd (h : Close r x y) : Close r x.2 y.2 :=
  h.map (ContinuousLinearMap.snd ..)

omit [NormedSpace ℝ E] in
lemma little_chain {x y z : Hy E} (hx : ‖x-y‖ ≺ r) (hy : ‖y-z‖ ≺ r) : ‖x-z‖ ≺ r :=
  (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_sub_le_norm_sub_add_norm_sub ..))).trans_strict (hx.add hy)

end

namespace Rig

def feed (r : Rig) : Input := wire (r.setting 0)

structure Small (r : Hy Rig) : Prop where
  thin : Thin r.bank
  positive : Ev (0 < r.bank.tilt)
  drag : r.drag ⇝₀ 0
  step : Ev (0 < r.h)
  scale : r.h ≺ r.bank.tilt

namespace Small
variable {r : Hy Rig} (hr : Small r)
include hr

lemma smaller : r.h ≺ 1 :=
  hr.scale.trans hr.thin.tiny.tends.qsmall

lemma rig : r ⇝₀ 0 :=
  hr.thin.tends.prodMk (hr.drag.prodMk hr.smaller.qzero)

lemma works : Ev r.Tuned :=
  ((hr.rig.ev tuned).and (hr.step.and hr.thin.rank)).mono fun h => h.1 h.2.1.ne' h.2.2

lemma aim : r.tune ⇝₀ 1 :=
  (hr.rig.map_nhds tune_cd.continuousAt).qto tune_zero

lemma setting : (r.setting 0).2 ⇝₀ 1 :=
  hr.aim.congr (.of_forall (add_zero _).symm)

lemma feed_close : Close r.h r.feed (r,0) :=
  (Close.refl _).pair (((abs_same r.h).1.qmr hr.setting.norm.qfin).qto
    (.of_forall (by
      intro
      change _ = ‖r.h • (r.setting 0).2 - 0‖
      rw [sub_zero, norm_smul, Real.norm_eq_abs])))

lemma off : (r,0) ⇝₀ (0 : Input) :=
  hr.rig.prodMk (.const _)

lemma feed_limit : r.feed ⇝₀ 0 :=
  hr.feed_close.near hr.off hr.smaller

lemma control_close : Close r.h (r.control 0) 0 :=
  (hr.feed_close.push hr.feed_limit hr.off shift_cd).trans
    (.of_eq (hr.rig.ev launch_raw).left)

lemma trace_close : Close r.h (r.mainOrbit 0).trace r.baseline :=
  (hr.feed_close.push hr.feed_limit hr.off trace_cd).trans
    (.of_eq (hr.rig.ev launch_raw).right)

lemma settings_close :
    Close r.h ((r.mainOrbit 0).world.bank, (r.mainOrbit 0).ell) (r.bank,1) := by
  have he : Ev ((plan (r,0)).1 = (r.bank,1)) :=
    (hr.rig.ev launch_raw).mono fun h => by rw [plan,h.1,attempt_raw]
  exact (hr.feed_close.push hr.feed_limit hr.off plan_cd).fst.trans (.of_eq he)

lemma delay :
    lag (r.mainOrbit 0).par (r.mainOrbit 0).trace ⇝₀ lag origin circle := by
  have ht : task r.feed ⇝₀ (Moving.base,circle) :=
    ((hr.feed_limit.map_nhds plan_cd.continuousAt).qto plan_zero).prodMk
      ((hr.feed_limit.map_nhds trace_cd.continuousAt).qto trace_zero)
  exact ((ht.map_nhds Moving.zone_base.delay_cd.continuousAt).qto Moving.delay_base).congr
    (hr.works.mono fun h => h.center.right.settled.lag_eq.symm)

lemma loaded : Loaded (r.mainOrbit 0) r.bank.tilt r.h where
  positive := hr.positive
  step := hr.step
  small := hr.scale
  poles := .of_forall rfl
  masses j := (near_pi.mp hr.setting j).congr
    (hr.step.mono fun hp => by
      change (r.setting 0).2 j = (plan (wire (r.setting 0))).power j / gap r.h
      rw [power_eq]
      exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hp.ne')).symm)
  tuned j := hr.works.mono fun h => h.edge_re j

lemma example_main : Example (r.mainOrbit 0) r.bank.tilt where
  tiny := hr.thin.tiny
  active := hr.works.mono fun h => h.center.active
  tilt := hr.settings_close.fst.fst.scalar.trans_strict hr.scale
  d := hr.settings_close.fst.snd.fst.near hr.thin.d hr.smaller
  a := (Bound.of_le (.of_forall (norm_nonneg _))
    (.of_forall (norm_le_norm_sub_add _ r.bank.a))).trans_strict
      ((hr.settings_close.fst.snd.snd.bound.trans_strict hr.scale).add hr.thin.far_tilt)
  period := hr.settings_close.snd.scalar.trans_strict hr.scale
  trace := little_chain (hr.trace_close.bound.trans_strict hr.scale) hr.thin.example_solo.trace
  delay := hr.delay
  cases := .inr ⟨r.h,hr.loaded⟩

end Small
end Rig

end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
