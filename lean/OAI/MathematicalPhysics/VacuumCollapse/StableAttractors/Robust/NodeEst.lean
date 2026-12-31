module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.NodeQ
import Mathlib.MeasureTheory.Measure.Haar.Unique -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcIntegralPD -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.Mor.Morawetz -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PullFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.TestSolve -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Quiet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Energy.Cone -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveCoeffAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcNorm2 -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEst -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.LProbe.CalcProbeProd -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Solvability, adjoint and dual estimates for node auxiliary operators

[V] L4.4. Introduce a potential term (only needed for adjoint). We solve
through a fixed terminal time, using normalization to the standard
operator form and periodic solver. Compact dual tests are obtained by running back
through a fixed initial time. A mixed Green identity against the adjoint
simultaneously gives the weak forcing estimate and the principal
perturbation estimate. All applications of duality are at the level of
smooth solutions.

All bounds in this file use compact spacetime fields; norms are on the
whole spacetime. We can solve over slightly longer fixed standard intervals for
time truncations of the form `stop b`. Nothing requires `b` to be close to the node.

Public API at end of file.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

noncomputable section

open scoped Price
open scoped Accelerate FastAdditive
open scoped ContDiff

-- begin internal

open Set Filter Topology

namespace Dual
open scoped Dominance Est PD
open MeasureTheory Mor

abbrev Vec (ι : Type) := ι → ℝ
abbrev Pot (ι : Type) := X 4 → ι → Vec ι
abbrev Fld (ι : Type) := X 4 → Vec ι
variable {ι : Type} [Fintype ι]

def mul (m : ι → Vec ι) (u : Vec ι) : Vec ι := fun i => m i ⬝ᵥ u

def P (G : Princip) (c : Drift ι) (v : Pot ι) (u : Fld ι) (x) :=
  Q G c u x + mul (v x) (u x)

def shift (G : Princip) (x : X 4) (j) := ∑ i, pd i G x i j

def spin (c : Drift ι) (u : Fld ι) (x : X 4) :=
  ∑ i, mul (c x i) (pd i u x)

/-- The lower-order part of P. -/
def lower (G : Princip) (c : Drift ι) (v : Pot ι) (u : Fld ι) (x : X 4) :=
  mul (v x) (u x) + ((∑ i, shift G x i • pd i u x) + spin c u x)

section Classical

variable {G : Princip} {c : Drift ι} {v : Pot ι} {u f : Fld ι} {x : X 4}

lemma P_zero : P G c 0 = Q G c := by
  ext; simp [P, mul]

lemma expand (hg : CAt 1 G x) (hu : CAt 2 u x) (c : Drift ι) (v : Pot ι) :
    P G c v u x = principal G u x + lower G c v u x := by
  unfold P lower
  rw [add_comm (mul _ _), ← add_assoc, ← add_assoc]
  refine congrArg (· + _ + _) (show divPrincipal G u x = _ from ?_)
  unfold divPrincipal principal
  pdiff
  simp_rw [Finset.sum_add_distrib, shift, Finset.sum_smul]
  rw [Finset.sum_comm, add_comm]
  rfl

lemma germ (hf : f =ᶠ[𝓝 x] u) : P G c v f x = P G c v u x := by
  unfold P Q divPrincipal
  have e (i j) : (fun y => G y i j • pd j f y) =ᶠ[𝓝 x] (fun y => G y i j • pd j u y) :=
    (pd_congr_ev j hf).mono fun y h => congrArg (G y i j • ·) h
  simp_rw [hf.self_of_nhds, pd_congr _ (e ..), pd_congr _ hf]

/-! ## Normalization -/

open Wave Wave.Energy

def w (G : Princip) (x : X 4) := (G x 0 0)⁻¹

def p (G : Princip) (x : X 4) : WP :=
  (fun i j => -w G x * G x i.succ j.succ, fun i => -w G x * G x 0 i.succ)

section

variable (hg : FlatLike G) (x : X 4)
include hg

lemma cell (i j) : |G x i j - flat i j| ≤ 1 / 100 :=
  (norm_le_pi_norm ((G x - flat) i) j).trans
    ((norm_le_pi_norm (G x - flat) i).trans (hg.close x))

lemma w_bounds : 0 < G x 0 0 ∧ |w G x - 1| ≤ 1 / 50 := by
  have : |G x 0 0 - 1| ≤ 1 / 100 := cell hg x 0 0
  unfold w
  price!

lemma p_d (i) : |(p G x).d i| ≤ 1 / 50 := by
  have h := cell hg x 0 i.succ
  simp only [flat, ite_eq_right (Ne.symm (Fin.succ_ne_zero i)), sub_zero] at h
  unfold p WP.d; dsimp only
  price! [(w_bounds hg x).2]

lemma p_c (i j) : |(p G x).c i j - (if i = j then 1 else 0)| ≤ 1 / 25 := by
  have h := cell hg x i.succ j.succ
  simp [flat] at h
  unfold p WP.c; dsimp only
  split_ifs at h ⊢ <;> price [(w_bounds hg x).2]

lemma p_norm : ‖p G x‖ ≤ 4 / 3 := by
  rw [Prod.norm_def, max_le_iff]
  simp only [pi_norm_le_iff_of_nonneg (show 0 ≤ (4:ℝ)/3 by norm_num)]

  refine ⟨fun i j => ?_, fun i => (p_d hg x i).trans (by norm_num)⟩
  have h := p_c hg x i j
  change |(p G x).c i j| ≤ _
  split_ifs at h <;> price

lemma p_good : (p G x).Good := by
  refine ⟨fun i j => congrArg (-w G x * ·) (hg.symm x _ _), fun ξ hξ => ?_⟩
  have ha (i j) : |(p G x).a i j - (if i = j then 1 else 0)| ≤ 1 / 20 := by
    unfold WP.a
    price [p_c hg x i j, p_d hg x i, p_d hg x j]
  let n := ∑ i, ξ i ^ 2
  have hn : ‖ξ‖^2 ≤ n := by
    unfold n
    rw [← len_sq]; price [norm_le_len ξ]
  have : |(p G x).quad ξ - n| ≤ 3 * (3 * ((1 / 20) * ‖ξ‖ * ‖ξ‖)) := by
    rw [show n = ∑ i, ∑ j, (if i = j then 1 else 0) * ξ i * ξ j by simp [n, pow_two, ite_mul]]
    unfold WP.quad
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ((1 / 20) * ‖ξ‖ * ‖ξ‖) := by
        refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        gcongr
        · exact ha i j
        · exact norm_le_pi_norm ξ i
        · exact norm_le_pi_norm ξ j
      _ = _ := by simp
  price [norm_pos_iff.mpr hξ]

lemma p_ell (i j : Fin 4) : (p G x).ell i j = w G x * G x i j := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [WP.ell, WP.d, p, neg_mul, Fin.isValue, neg_neg, WP.c,
      Fin.cons_succ, Fin.cons_zero, X.cons_succ, X.cons_zero, Pi.neg_apply]
  · exact (inv_mul_cancel₀ (w_bounds hg x).1.ne').symm
  · rw [hg.symm x]

lemma w_cat : CAt ⊤ (w G) x := by
  have : CAt ⊤ G x := hg.smooth.contDiffAt
  unfold w; est; exact (w_bounds hg x).1.ne'

end

open Classical in
/-- Normalized wave coefficients: time-time coefficient one, lower terms
(including divergence shifts) moved to the right. -/
def A (G : Princip) (c : Drift ι) (v : Pot ι) : Wave.LinearEq ι :=
  fun x => (p G x, fun
    | none => (-w G x) • v x
    | some i => (-w G x) • (shift G x i • (fun a b => if a = b then 1 else 0) + c x i))

lemma A_smooth (hg : FlatLike G) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (A G c v) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  have : CAt ⊤ G x := hg.smooth.contDiffAt
  have : CAt ⊤ c x := hc.contDiffAt
  have : CAt ⊤ v x := hv.contDiffAt
  have := w_cat hg x
  refine ContDiffAt.prodMk (show CAt ⊤ (p G) x by unfold p; est)
    (contDiffAt_pi.mpr ?_)
  rintro (_ | i)
  · exact show CAt ⊤ _ _ by dsimp only; est
  · exact show CAt ⊤ _ _ by dsimp only; unfold shift; est

lemma low : (A G c v x).lower (jet u (pd 0 u) x) =
    (-w G x) • lower G c v u x := by
  classical
  funext a
  simp only [Coeff.lower, Coeff.low, A, smul_eq_mul, Fintype.sum_option,
    Pi.smul_apply, jet_none, mul_assoc, ← Finset.mul_sum, jet_pd, add_mul, ite_mul,
    zero_mul, one_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Pi.add_apply, lower, spin, mul, dotProduct, Finset.sum_apply]
  rw [← mul_add]

lemma op_eq (hg : FlatLike G) (hu : CAt 2 u x) :
    TestSolve.op (A G c v) u x = w G x • P G c v u x := by
  have hg' : CAt 1 G x := (show CAt ⊤ G x from hg.smooth.contDiffAt).lower le_top
  have h : pds [0, 0] u x - (A G c v x).p.vel u (pd 0 u) x =
      w G x • principal G u x := by
    refine (WP.acc_eq_trace (p G x) hu).trans ?_
    simp_rw [p_ell hg, mul_smul, ← Finset.smul_sum]
    rfl
  rw [TestSolve.op, Coeff.acc, Coeff.vel, low, ← sub_sub, h, expand hg' hu,
    neg_smul, sub_neg_eq_add, ← smul_add]

/-- Retarded inverse through any finite time. -/
lemma solve (hg : FlatLike G) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (b : ℝ) (hf : Cpt f) :
    ∃ u, Cpt u ∧ (∀ x : X 4, x 0 ≤ b → P G c v u x = f x) ∧
      ∀ a, RP a f → RP a u := by
  have ht : StableAttractors.Weak.Test univ (w G • f) :=
    ⟨(contDiff_iff_contDiffAt.mpr (w_cat hg)).smul hf.smooth,
      hf.supp.smul_left, subset_univ _⟩
  obtain ⟨u, hu, he, hr⟩ :=
    TestSolve.solve_single (by norm_num) (A_smooth hg hc hv) (p_good hg) (p_norm hg) b ht
  have hu' : Cpt u := ⟨hu.smooth, hu.compact⟩
  refine ⟨u, hu', fun x hx => ?_, fun a ha => hr a fun y hy => ?_⟩
  · exact (smul_right_inj (show w G x ≠ 0 from inv_ne_zero (w_bounds hg x).1.ne')).mp
      ((op_eq hg (cat hu')).symm.trans (he x hx))
  · change w G y • f y = 0; rw [ha y hy, smul_zero]

/-- Sharp cone for propagation at the convenient speed four. -/
lemma unique (hg : FlatLike G) (hc : ContDiff ℝ ∞ c) (hv : ContDiff ℝ ∞ v)
    (hu : Cpt u)
    (hz : ∀ y : X 4, ‖x.tail - y.tail‖ ≤ 4 * (x 0 - y 0) → P G c v u y = 0) :
    u x = 0 := by
  obtain ⟨b, hb⟩ := hu.supp.isBounded.exists_norm_le
  obtain ⟨a, ha, ha'⟩ : ∃ a, a < x 0 ∧ a < -b :=
    exists_lt _ |>.imp fun _ => lt_min_iff.mp

  let r := 4 * (x 0 - a)
  let T := closure (cone a (x 0) x.tail r 4)
  have hx : x ∈ T := by
    unfold T
    rw [closure_cone (show 0 < r by unfold r; price)]
    exact ⟨right_mem_uIcc, by simp [r, abs_of_pos (sub_pos.mpr ha)]⟩
  have hq : Quiet (A G c v).prin u (pd 0 u) T := by
    have hs := A_smooth hg hc hv
    refine Quiet.of_linear ⟨fun _ _ => hs.fst.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top),
      fun _ _ => p_good hg _⟩ hs.continuous.snd.continuousOn (fun _ _ => cat hu) (fun y hy => ?_)
    apply sub_eq_zero.mp
    rw [← TestSolve.op, op_eq hg (cat hu), hz, smul_zero]
    rw [norm_sub_rev]
    have ht := (cone_closure_bound hy).2
    unfold r at ht
    linarith only [ht, le_abs_self (y 0 - a)]
  refine congrFun (hq.cone_zero ?_ ?_ hx) none
  · intro y _ v hv
    have := speed_timelike (p_good hg y) (by norm_num) (p_norm hg y) hv
    norm_num at this; exact this
  · intro y _
    have hy : u =ᶠ[𝓝 (X.cons a y)] 0 := by
      refine notMem_tsupport_iff_eventuallyEq.mp fun h => ?_
      have hn := norm_le_pi_norm (X.cons a y) 0
      rw [X.cons_zero] at hn
      price [hb _ h]
    exact ⟨hy.self_of_nhds, (pd_congr _ hy).trans (pd_const _ _)⟩

lemma stop_past {a : ℝ} (hp : RP a u) (b) : RP a (stop b u) := by
  intro x hx
  rw [stop, hp x hx, smul_zero]

end Classical

variable {a b : ℝ} {K : Scale}

/-! ## Equation implies `WaveBound` -/

section Forward
variable {G : ℋ Princip} {c : ℋ (Drift ι)} {v : ℋ (Pot ι)} {u f : ℋ (Fld ι)}

lemma mul_dom {m : ℋ (ι → Vec ι)} {z : ℋ (Vec ι)} {s t : ℋ ℝ}
    (hm : ordinary.Dom m s) (hz : ordinary.Dom z t) :
    ordinary.Dom (mul m z) (s * t) := .tuple fun i => (hm.coord i).dot hz

lemma wave (hg : GoodG K G)
    (hc : ∀ x : ℋ (X 4), ordinary.Dom (c x) 1)
    (hv : ∀ x : ℋ (X 4), ordinary.Dom (v x) (R K.val x)⁻¹)
    (hu : Ev (Cpt u)) (he : Ev (∀ x : X 4, x 0 ≤ b → P G c v u x = f x)) :
    WaveBound K G u f b := by
  obtain ⟨δ, hd, hg'⟩ := hg.bounds
  refine ⟨δ, hd, fun x hx => ?_⟩
  let s : ℋ ℝ := size K.val u x
  let t : ℋ ℝ := W K.val δ x
  have hs : Ev (0 ≤ s) := Ev.all (size_nonneg K.one_lt.le _)
  have ht : Ev (1 ≤ t) := Ev.all (W_one K.one_lt.le δ x)
  have hd' (i) : ordinary.Dom (pd i u x) s := by
    refine .of_le (Ev.all ?_)
    intro
    unfold s size
    have := R_pos K.one_lt.le x
    exact le_trans (Finset.single_le_sum (f := fun i => ‖pd i u x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
        ((le_add_of_nonneg_right (by positivity)).trans (le_abs_self _))

  have hshift (i) : ordinary.Dom (shift G x i) t :=
    .sum _ fun j _ => (((hg' x).2 j).coord j).coord i
  have hm : ordinary.Dom (mul (v x) (u x)) (t*s) := by
    refine (mul_dom (hv x) (z := u x) .self_norm).mono ?_
    evt [hs, ht]
    have := R_pos K.one_lt.le x
    refine le_trans (b := s) ?_ (by price)
    unfold s size
    rw [← div_eq_inv_mul, abs_of_nonneg (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have hc' : ordinary.Dom (c x) t := (hc x).mono (by evt [ht]; price)
  have hlo : ordinary.Dom (lower G c v u x) (t*s) :=
    .add hm (.add (.sum _ fun i _ => (hshift i).smul (hd' i))
      (.sum _ fun i _ => mul_dom (hc'.coord i) (hd' i)))
  have hf : ordinary.Dom (f x) (‖f x‖ + t*s) := .of_le (by evt [ht, hs]; price)
  refine (hf.sub (hlo.mono (by evt [ht, hs]; price))).congr ?_
  evt [hg.basic, hu, he, hx] with hg hu he hx
  rw [← he x hx, expand (hg.smooth.contDiffAt.of_le (by simp)) (cat hu), add_sub_cancel_right]

lemma waveRet (hg : GoodG K G) (hc : GoodDrift K c)
    (hu : Ev (Ret G c a b u f)) : WaveBound K G u f b := by
  refine wave (v := 0) hg hc.bounds (fun _ => .zero) (hu.mono (·.cpt)) ?_
  evt [hu]; rw [P_zero]; exact hu.eqn

lemma reg (hf : Ev (Cpt f)) : Ev (Continuous f ∧ HasCompactSupport f) :=
  hf.mono fun h => ⟨h.smooth.continuous, h.supp⟩

end Forward

/-! ## Time reversal -/

def rev {E : Type} (u : X 4 → E) (x) := u (-x)

lemma R_neg (k) (x) : R k (-x) = R k x := by simp [R, X.tail]

section Reversal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u : X 4 → E}

lemma revSmooth (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (rev u) := hu.comp contDiff_id.neg

lemma revCpt (hu : Cpt u) : Cpt (rev u) :=
  ⟨revSmooth hu.smooth, hu.supp.comp_homeomorph (.neg _)⟩

lemma pd_rev (i x) : pd i (rev u) x = -pd i u (-x) := by
  have h : fderiv ℝ (rev u) x = -fderiv ℝ u (-x) := by
    unfold rev
    simpa only [neg_one_smul] using fderiv_comp_smul (f := u) (x := x) (-1 : ℝ)
  rw [pd, h]; rfl

lemma rev_sink {u : ℋ (X 4 → E)} {r : ℋ ℝ}
    (h : K.g.OneProbe volume (sink K.val u) r) :
    K.g.OneProbe volume (sink K.val (rev u)) r := by
  filter_upwards [(LProbe.tendsto_mp (Ev.all (Measure.measurePreserving_neg _))).eventually h]
    with z hz
  refine hz.congr (Ev.all ?_)
  intro
  simp only [sink, strong, jetSq, R_neg, pd_rev, norm_neg]
  rfl

end Reversal

lemma revP (G : Princip) (c : Drift ι) (v : Pot ι) (u : Fld ι) (x) :
    P G c v (rev u) x = P (rev G) (-rev c) (rev v) u (-x) := by
  have e (i j) : (fun y => G y i j • pd j (rev u) y) =
      (fun y => -rev (fun z => rev G z i j • pd j u z) y) := by
    funext; rw [pd_rev]; simp [rev]
  unfold P Q divPrincipal
  simp_rw [e, pd_neg, pd_rev]
  simp [rev]

lemma revG {G : ℋ Princip} (hg : GoodG K G) : GoodG K (rev G) := by
  obtain ⟨δ, hd, hg'⟩ := hg.bounds
  refine ⟨hg.basic.mono (fun h => ⟨revSmooth h.smooth, fun _ => h.symm _, fun _ => h.close _⟩),
    δ, hd, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := hg' (-x)
  simp only [R_neg] at h1 h2
  simp only [pd_rev]
  exact ⟨h1, fun i => (h2 i).neg⟩

def swap (M : ι → Vec ι) : ι → Vec ι := fun a b => -M b a

lemma swap_dom {M : ℋ (ι → Vec ι)} {s : ℋ ℝ} (h : ordinary.Dom M s) :
    ordinary.Dom (swap M) s :=
  .tuple fun j => .tuple fun k => ((h.coord k).coord j).neg

def starC (c : Drift ι) : Drift ι := fun x i => swap (c x i)
def starV (c : Drift ι) : Pot ι := fun x => ∑ i, swap (pd i c x i)

/-- Advanced solution for the transpose of `Q`, through `a`.
`P G (starC c) (starV c)` is that transpose. -/
structure Adv (G : Princip) (c : Drift ι) (a b : ℝ) (z g : Fld ι) : Prop where
  cpt : Cpt z
  late (x : X 4) (hx : b ≤ x 0) : z x = 0
  eqn (x : X 4) (hx : a ≤ x 0) : P G (starC c) (starV c) z x = g x

/-- Solve backward with energy control. Apply `solve` through time `1-a+1`
in the reversed frame, then smoothly truncate and return. The budget
`D` of the reversed source suffices for duality. -/
lemma backward {G : ℋ Princip} {c : ℋ (Drift ι)} (hg : GoodG K G) (hc : GoodDrift K c)
    (a : ℝ) {f : ℋ (Fld ι)} (hf : Ev (Cpt f)) (hp : Ev (RP (-b) (rev f))) :
    ∃ z : ℋ (Fld ι), Ev (Adv G c a b z f) ∧
      K.g.OneProbe volume (sink K.val z) (D K.val (rev f) ^ 2) := by
  let t := 1-a
  let d : ℋ (Drift ι) := -rev (starC c)
  let v : ℋ (Pot ι) := rev (starV c)
  have ex : Ev (∃ u, Cpt u ∧ RP (-b) u ∧
      ∀ x : X 4, x 0 ≤ t+1 → P (rev G) d v u x = rev f x) := by
    evt [(revG hg).basic, hc.smooth, hf, hp] with hg hc hf hp
    have hd : ContDiff ℝ ∞ d := by
      refine (revSmooth (contDiff_iff_contDiffAt.mpr fun x => ?_)).neg
      have : CAt ⊤ c x := hc.contDiffAt
      exact show CAt ⊤ (starC c) x by unfold starC swap; est
    have hv : ContDiff ℝ ∞ v := by
      refine revSmooth (contDiff_iff_contDiffAt.mpr fun x => ?_)
      have : CAt ⊤ c x := hc.contDiffAt
      exact show CAt ⊤ (starV c) x by unfold starV swap; est
    obtain ⟨u, hu, he, hr⟩ := solve hg hd hv (t+1) (revCpt hf)
    exact ⟨u, hu, hr _ hp, he⟩
  obtain ⟨u, hu⟩ := Ev.exists_iff.mp ex
  refine ⟨rev (stop t u), ?_, ?_⟩
  · evt [hu]
    refine ⟨revCpt (cpt_stop hu.1 _), fun x hx =>
      stop_past hu.2.1 t (-x) (by simpa using hx), fun x hx => ?_⟩
    have ht : (-x) 0 < t := by simpa [t] using (show -x 0 < 1-a by price)
    rw [revP, germ (stop_left ht)]
    exact (hu.2.2 _ (by price)).trans (by simp [rev])
  · have hd (x : ℋ (X 4)) : ordinary.Dom (d x) 1 :=
      .neg (.tuple fun i => swap_dom ((hc.bounds (-x)).coord i))
    have hv (x : ℋ (X 4)) : ordinary.Dom (v x) (R K.val x)⁻¹ := by
      have h (i) := hc.deriv i (-x)
      simp only [R_neg] at h
      exact .sum Finset.univ fun i _ => swap_dom ((h i).coord i)
    have hw := wave (revG hg) hd hv (hu.mono (·.1)) (hu.mono (·.2.2))
    exact rev_sink (ret_sink (revG hg) (hu.mono (·.1)) (hu.mono (·.2.1))
      (reg (hf.mono revCpt)) hw)

/-! ## Mixed Green identity -/

def stress (L : Princip) (u z : Fld ι) (x : X 4) :=
  ∑ i, ∑ j, L x i j * (pd j u x ⬝ᵥ pd i z x)

section Green

variable {L G : Princip} {c : Drift ι} {u z : Fld ι} {x : X 4}

lemma stress_sub (hg : FlatLike G) :
    stress (L-G) u z x = stress L u z x - stress G z u x := by
  simp only [stress, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hg.symm x, dotProduct_comm]

lemma integrate {f : X 4 → ℝ} (hf : Cpt f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.supp

lemma dot_cpt (hu : ∀ x, CAt ⊤ u x) (hz : Cpt z) :
    Cpt (fun x => u x ⬝ᵥ z x) :=
  cpt_of_cat (fun x => CAt.Rules.dot (hu x) (cat hz))
    (hz.supp.mono fun x h h0 => h (by simp [h0]))

lemma dot_int (hu : Cpt u) (hz : Cpt z) : Integrable fun x => u x ⬝ᵥ z x :=
  integrate (dot_cpt (fun _ => cat hu) hz)

def Drops (f : X 4 → ℝ) := Integrable f ∧ ∫ x, f x = 0

lemma Drops.congr {f g} (h : Drops f) (he : ∀ x, f x = g x) : Drops g :=
  funext he ▸ h

lemma Drops.sub {f g} (hf : Drops f) (hg : Drops g) :
    Drops (fun x => f x - g x) :=
  ⟨hf.1.sub' hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2, sub_self]⟩

lemma Drops.sum {f : Fin 4 → X 4 → ℝ} (h : ∀ i, Drops (f i)) :
    Drops (fun x => ∑ i, f i x) :=
  ⟨integrable_finsetSum _ (fun i _ => (h i).1), by
    rw [integral_finsetSum _ (fun i _ => (h i).1)]
    exact Finset.sum_eq_zero fun i _ => (h i).2⟩

lemma Drops.eq {f g : X 4 → ℝ} (h : Drops (fun x => f x - g x)) (hi : Integrable f) :
    ∫ x, f x = ∫ x, g x := by
  simpa only [sub_sub_cancel, h.2, sub_zero] using (integral_sub hi h.1).symm

lemma Drops.dot (hu : ∀ x, CAt ⊤ u x) (hz : Cpt z) (i) :
    Drops (fun x => pd i u x ⬝ᵥ z x + u x ⬝ᵥ pd i z x) := by
  have h := dot_cpt hu hz
  have hi := integrate (cpt_pd h i)
  refine Drops.congr ⟨hi, integral_pd_zero (fun _ => (cat h).diff1) (integrate h) hi⟩ fun x => ?_
  have := hu x
  have : CAt ⊤ z x := cat hz
  pdiff
  rfl

lemma principal_ibp (hL : FlatLike L) (hu : Cpt u) (hz : Cpt z) :
    Drops (fun x => divPrincipal L u x ⬝ᵥ z x + stress L u z x) := by
  have hr (i j x) : CAt ⊤ (fun x => L x i j • pd j u x) x := by
    have : CAt ⊤ L x := hL.smooth.contDiffAt
    have : CAt ⊤ u x := cat hu
    est
  refine (Drops.sum fun i => .sum fun j => .dot (hr i j) hz i).congr fun x => ?_
  simp only [divPrincipal, stress, Finset.sum_add_distrib, sum_dotProduct,
    smul_dotProduct, smul_eq_mul]

lemma swap_dot (M) (v w : Vec ι) :
    mul (swap M) v ⬝ᵥ w = -(mul M w ⬝ᵥ v) := by
  change (- (Matrix.of M).transpose).mulVec v ⬝ᵥ w = _
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

lemma mul_sum (M : Fin 4 → ι → Vec ι) (v : Vec ι) :
    mul (∑ i, M i) v = ∑ i, mul (M i) v :=
  Matrix.sum_mulVec Finset.univ (fun i => Matrix.of (M i)) v

lemma pd_mul (hc : CAt 1 c x) (hu : CAt 1 u x) (i) :
    pd i (fun y => mul (c y i) (u y)) x =
      mul (pd i c x i) (u x) + mul (c x i) (pd i u x) := by
  unfold mul
  pdiff
  rfl

lemma spin_ibp (hc : ContDiff ℝ ∞ c) (hu : Cpt u) (hz : Cpt z) :
    Drops (fun x => spin c u x ⬝ᵥ z x - (spin (starC c) z x + mul (starV c x) (z x)) ⬝ᵥ u x) := by
  have hc (x) : CAt ⊤ c x := hc.contDiffAt
  have hu (x) : CAt ⊤ u x := cat hu
  have hr (i x) : CAt ⊤ (fun x => mul (c x i) (u x)) x := by
    unfold mul; est [hc x, hu x]
  refine (Drops.sum fun i => .dot (hr i) hz i).congr fun x => ?_
  simp only [pd_mul ((hc x).lower le_top) ((hu x).lower le_top), spin, starC, starV,
    mul_sum, add_dotProduct, sum_dotProduct, swap_dot, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  ring

/-- Integration by parts modulo the stress of the coefficient difference. -/
lemma green {f g : Fld ι}
    (hg : FlatLike G) (hL : FlatLike L) (hc : ContDiff ℝ ∞ c)
    (hu : Ret L c a b u f) (hz : Adv G c a b z g)
    (hf : Cpt f) (hgg : Cpt g) :
    pair u g = pair f z + ∫ x, stress (L-G) u z x := by
  have i := dot_int hu.cpt hgg
  have j := dot_int hf hz.cpt
  rw [← sub_eq_iff_eq_add']
  refine (integral_sub i j).symm.trans (Drops.eq ?_ (i.sub' j))
  refine (((principal_ibp hg hz.cpt hu.cpt).sub (principal_ibp hL hu.cpt hz.cpt)).sub
    (spin_ibp hc hu.cpt hz.cpt)).congr fun x => ?_
  -- Equations only needed on the support of the other test.
  have ef : f x ⬝ᵥ z x = Q L c u x ⬝ᵥ z x := by
    rcases le_total (x 0) b with h | h
    · rw [hu.eqn x h]
    · simp [hz.late x h]
  have eg : u x ⬝ᵥ g x = P G (starC c) (starV c) z x ⬝ᵥ u x := by
    rcases le_total a (x 0) with h | h
    · rw [hz.eqn x h, dotProduct_comm]
    · simp [hu.past x h]
  have eq (L : Princip) (c : Drift ι) u : Q L c u x = divPrincipal L u x + spin c u x := rfl
  rw [ef, eg, stress_sub hg, P, eq, eq]
  simp only [add_dotProduct]
  ring

end Green

variable {r : ℋ ℝ}

/-- The insertion is paid by the two Morawetz budgets.
On `u` we only need the truncated budget through `b`. -/
lemma stress_est {L : ℋ Princip} {u z : ℋ (Fld ι)}
    {A B : ℋ ℝ} (hu : Through K b u A)
    (hz : K.g.OneProbe volume (sink K.val z) (B^2))
    (hlate : Ev (∀ x : X 4, b ≤ x 0 → z x = 0))
    (hL : ∀ x : ℋ (X 4), K.g.Dom (L x) (r / R K.val x)) :
    K.g.Dom (∫ x, stress L u z x) (r * A * B) := by
  apply Gauge.OneProbe.integral
  filter_upwards [hu, hz] with p hu hz
  by_cases h : Ev (p.x 0 ≤ b)
  · refine .sum Finset.univ fun i _ => .sum Finset.univ fun j _ => ?_
    refine ((((hL p.x).coord i).coord j).mul ((sink_pd (hu h) j).dot (sink_pd hz i))).trans ?_
    dominance only [(radius K p.x).mono (fun h => h.1)]
  · refine Gauge.Dom.zero.congr ?_
    evt [hlate, Ev.not_iff.mpr h] with hlate h
    have he : z =ᶠ[𝓝 p.x] 0 :=
      mem_of_superset ((time_open_gt b).mem_nhds (not_le.mp h)) fun y hy => hlate y hy.le
    have h0 (i) : pd i z p.x = 0 := (pd_congr _ he).trans (pd_const _ _)
    simp [stress, h0]

/-! ## Choosing the dual test -/

/-- Optimizer up to equivalence of value-space norms. -/
lemma optimizer {k : ℝ} (hk : 1 ≤ k) {u : Fld ι} (hu : Cpt u) (b : ℝ) :
    ∃ g : Fld ι, Cpt g ∧ RP (-(b+1)) (rev g) ∧
      D k (rev g) ≤ Xn k (stop b u) ∧ Xn k (stop b u)^2 ≤ pair u g := by
  let d (x) := (√(R k x))⁻¹ * cut b x
  let v (x) := d x • u x
  have hd : ContDiff ℝ ∞ d := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have := R_pos hk x
    have := reg_R hk ⊤ x
    have := cut_reg b x ⊤
    exact show CAt ⊤ d x by unfold d; est <;> positivity
  have hv : Cpt v := ⟨hd.smul hu.smooth, hu.supp.smul_left (f := d)⟩
  let g (x) := d x • v x
  have hg : Cpt g := ⟨hd.smul hv.smooth, hv.supp.smul_left (f := d)⟩
  rw [show Xn k (stop b u) = n2 v by simp [Xn, v, d, cut, stop, mul_smul]]
  refine ⟨g, hg, fun x hx => ?_, ?_, ?_⟩
  · have hc : cut b (-x) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [Pi.neg_apply]; linarith only [hx])
    simp [rev, g, d, hc]
  · have hm : MemLp (rev v) 2 :=
      (revCpt hv).smooth.continuous.memLp_of_hasCompactSupport (revCpt hv).supp
    have e : n2 (rev v) = n2 v :=
      norm2_comp (Measure.measurePreserving_neg _) hv.smooth.continuous.aestronglyMeasurable
    rw [← e]
    refine norm2_mono hm fun x => ?_
    have hx : √(R k x) * d (-x) = cut b (-x) := by
      unfold d; rw [R_neg, ← mul_assoc, mul_inv_cancel₀, one_mul]
      exact (Real.sqrt_pos.mpr (R_pos hk _)).ne'
    unfold rev g
    rw [smul_smul, hx, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by price [cut_bounds b (-x)])
  · rw [n2, norm2_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (dot_int hu hg) (.of_forall fun x => ?_)
    apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_len (v x)) 2) (le_of_eq ?_)
    calc
      _ = v x ⬝ᵥ v x := by rw [len_sq]; simp [dotProduct, pow_two]
      _ = _ := (smul_dotProduct (d x) (u x) (v x)).trans (dotProduct_smul ..).symm

/-- Criterion by pairing with sources for advanced tests. With `g` optimizing
and `z` its advanced solution, `B = D(rev g)` pays for `z`; use
`X² ≤ pair ≤_* r B`, `B ≤ X`, for `X = Xn(stop b u)`. -/
lemma test {G : ℋ Princip} {c : ℋ (Drift ι)} {u : ℋ (Fld ι)}
    (a : ℝ) (hg : GoodG K G) (hc : GoodDrift K c) (hu : Ev (Cpt u))
    (h : ∀ g z : ℋ (Fld ι), Ev (Cpt g) → Ev (Adv G c a (b+1) z g) →
      ∀ B : ℋ ℝ, K.g.OneProbe volume (sink K.val z) (B^2) → K.g.Dom (pair u g) (r * B)) :
    K.g.Dom (Xn K.val (stop b u)) r := by
  let x : ℋ ℝ := Xn K.val (stop b u)
  have : Ev (∃ g : Fld ι, Cpt g ∧ RP (-(b+1)) (rev g) ∧
      D K.val (rev g) ≤ x ∧ x^2 ≤ pair u g) :=
    hu.mono fun hu => optimizer K.one_lt.le hu b
  obtain ⟨g, hg'⟩ := Ev.exists_iff.mp this
  obtain ⟨z, hz, hm⟩ := backward hg hc a (hg'.mono (·.1)) (hg'.mono (·.2.1))
  change K.g.Dom x r
  intro ε he
  evt [h g z (hg'.mono (·.1)) hz _ hm ε he, hg'] with hd hg'
  have : 0 ≤ D K.val (rev g) := norm2_nonneg ..
  price only [hd, this, hg'.2.2, Real.rpow_nonneg K.pos.le ε]

lemma green_same {G : Princip} {c : Drift ι} {u z f g : Fld ι}
    (hg : FlatLike G) (hc : ContDiff ℝ ∞ c)
    (hu : Ret G c a b u f) (hz : Adv G c a b z g)
    (hf : Cpt f) (hgg : Cpt g) :
    pair u g = pair f z := by
  rw [green hg hg hc hu hz hf hgg]
  simp [stress]

lemma pair_sub {u v g : Fld ι} (hu : Cpt u) (hv : Cpt v) (hg : Cpt g) :
    pair (u - v) g = pair u g - pair v g := by
  change (∫ x, (u x - v x) ⬝ᵥ g x) = _
  simp_rw [sub_dotProduct]
  exact integral_sub (dot_int hu hg) (dot_int hv hg)

end Dual

open Mor Robust.Dual

-- end internal

/-! ## Node API -/

public section

variable {ι : Type} [Fintype ι]

/-- Compactly supported retarded solver, including propagation bound. -/
theorem sol_spec {G : Princip} {c : Drift ι}
    (hg : FlatLike G) (hc : ContDiff ℝ ∞ c)
    (b : ℝ) {f : X 4 → ι → ℝ} (hf : Cpt f) :
    (∀ a, RP a f → Ret G c a b (sol G c b f) f) ∧ Propagates (sol G c b f) f := /-impl-/ by
  have hv : ContDiff ℝ ∞ (0 : Pot ι) := contDiff_const
  obtain ⟨u, hu, he, hr⟩ := solve hg hc hv (b + 1 + 1) hf
  apply Classical.epsilon_spec (p := fun u =>
    (∀ a, RP a f → Ret G c a b u f) ∧ Propagates u f)
  refine ⟨stop (b+1) u, fun a ha =>
    ⟨cpt_stop hu _, stop_past (hr a ha) _, fun x hx => ?_⟩, fun x hz => ?_⟩
  · rw [← P_zero, germ (stop_left (by price)), he _ (by price)]
  · by_cases hx : b + 1 + 1 ≤ x 0
    · exact stop_zero hx
    have : u x = 0 := unique hg hc hv hu fun y hy => (he _ (by price)).trans (hz y hy)
    rw [stop, this, smul_zero]

variable {K : Scale} {G : ℋ Princip} {a b : ℝ}
  {u : ℋ (X 4 → ι → ℝ)}

/-- Morawetz estimate for a coupled system. -/
theorem morawetz
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℋ (X 4 → E)}
    (hg : GoodG K G) (hu : Ev (Cpt u)) (hp : Ev (RP a u))
    (hf : Ev (Continuous f ∧ HasCompactSupport f))
    (h : WaveBound K G u f (b + 1)) :
    K.g.Dom (Z K.val (stop b u)) (D K.val f) := /-impl-/
  dom_Z (ret_sink hg hu hp hf h)

variable {c : ℋ (Drift ι)} {f : ℋ (X 4 → ι → ℝ)}

/-- Energy of the (stopped) retarded solution, charged to `D`. -/
theorem ret_energy (hg : GoodG K G) (hc : GoodDrift K c)
    (hu : Ev (Ret G c a (b + 1) u f)) (hf : Ev (Cpt f)) :
    K.g.Dom (Z K.val (stop b u)) (D K.val f) := /-impl-/
  morawetz hg (hu.mono (·.cpt)) (hu.mono (·.past)) (reg hf) (waveRet hg hc hu)

/-- Dual estimate (`X` of the solution from `Z*` of the source). -/
theorem ret_dual (hg : GoodG K G) (hc : GoodDrift K c)
    (hu : Ev (Ret G c a (b + 1) u f)) (hf : Ev (Cpt f))
    {r : ℋ ℝ} (hw : Weak K f r) :
    K.g.Dom (Xn K.val (stop b u)) r := /-impl-/ by
  refine test a hg hc (hu.mono (·.cpt)) fun g z hgg hz _ hm => ?_
  have h := hz.mono (·.cpt)
  refine ((hw z h).trans ((dom_Z hm).mul_left r)).congr ?_
  evt [hg.basic, hc.smooth, hu, hz, hf, hgg]
  exact (green_same ‹_› ‹_› hu hz hf hgg).symm

/-- Difference of retarded solutions under principal coefficient perturbation. -/
theorem ret_resolvent {G' : ℋ Princip} {v : ℋ (X 4 → ι → ℝ)}
    (hg : GoodG K G) (hg' : GoodG K G') (hc : GoodDrift K c)
    (hu : Ev (Ret G c a (b + 1) u f)) (hv : Ev (Ret G' c a (b + 1) v f))
    (hf : Ev (Cpt f))
    {r : ℋ ℝ} (h : ∀ x : ℋ (X 4), K.g.Dom (G x - G' x) (r / R K.val x)) :
    K.g.Dom (Xn K.val (stop b (u - v))) (r * D K.val f) := /-impl-/ by
  refine test a hg hc ?_ fun g z hgg hz _ hm => ?_
  · evt [hu, hv]
    exact ⟨hu.cpt.smooth.sub hv.cpt.smooth, hu.cpt.supp.sub hv.cpt.supp⟩
  · have he := ret_through hg' (hv.mono (·.cpt)) (hv.mono (·.past))
      (reg hf) (waveRet hg' hc hv)
    have hs := stress_est (L := G' - G) he hm (hz.mono (·.late))
      (fun x => (h x).neg.congr (Ev.all (neg_sub ..)))
    refine hs.neg.congr ?_
    evt [hg.basic, hg'.basic, hc.smooth, hu, hv, hz, hf, hgg] with hg hg' hc hu hv hz hf hgg
    rw [pair_sub hu.cpt hv.cpt hgg, green_same hg hc hu hz hf hgg,
      green hg hg' hc hv hz hf hgg, ← sub_sub, sub_self, zero_sub]

end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
