module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcInterpolate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcTapeFacts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Bracket
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Read
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Cx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.PolarCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketTipDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Polynomial low frame and Taylor approximation at the tip

Proofs for `Tip`.

* The divergence/trace identification across three descriptions:
  the low-frame polynomial field, the trace combination of coefficients,
  and base divergence of the drift from a reduced phase (giving the
  phase cross-derivative).
* Estimates on the low-frame principal + subprincipal symbol.
* Anisotropic Taylor estimate on a tip box, for replacing
  the principal part by the low frame or another low-matching phase.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Dominance EO Est EvRW PD Price VDom

open Packet PS Source Filter Topology
open scoped Matrix.Norms.Elementwise EstAuto

variable [Epoch]

/-! ## Polynomial frame field -/

/-- Pose from low input (zero-fill high). -/
def slot : FVec →L[ℝ] Pose cfg :=
  (ContinuousLinearMap.fst ℝ ..).comp (injectLowL.comp
    ((ContinuousLinearMap.fst ℝ ..).comp FVec.coords.toLinearMap.toContinuousLinearMap))

lemma slot_apply (F : FVec) : slot F = F.frame.1 := rfl

lemma slot_record (a : Pose cfg) (ω r : ℝ) (i : Key cfg) :
    slot (FVec.record (a, ω) r) i = if i.low then a i else 0 := by
  simp [slot_apply, FVec.record, FVec.frame, injectLow, project]

/-- The triangular field as a smooth linear family, evaluated at displacement `y`.
Shared by `FVec.field` and `Source.write`. -/
def twig (y : X 3) : Pose cfg →L[ℝ] X 3 := LinearMap.toContinuousLinearMap {
  toFun a := X.cons (a.slope * y 0 + a.graph (X.tail y)) (a.angular (X.tail y))
  map_add' a b := by
    simp only [Pose.graph_add, Pose.angular_add, Pose.slope, Pi.add_apply, ← X.cons_add]
    rw [add_mul, add_add_add_comm]
  map_smul' r a := by
    simp only [Pose.graph_smul, Pose.angular_smul, Pose.slope, Pi.smul_apply, ← X.cons_smul]
    rw [mul_add, smul_eq_mul, smul_eq_mul, mul_assoc, RingHom.id_apply] }

lemma twig_reg (y : X 3) : CAt ⊤ twig y := by
  apply ContDiff.contDiffAt
  rw [contDiff_clm_apply_iff]
  intro a
  rw [contDiff_iff_contDiffAt]
  intro x
  change CAt ⊤ (fun v => X.cons (a.slope * v 0 +
    Function.uncurry Pose.graph (a, X.tail v)) (Function.uncurry Pose.angular (a, X.tail v))) x
  est [@Pose.smooth_graph, @Pose.smooth_angular]

lemma field_reg (F : FVec) (c x : X 3) : CAt ⊤ (F.field c) x := by
  change CAt ⊤ (fun z => twig (z-c) (slot F)) x
  est [twig_reg]

lemma many : 1 ≤ cfg.N := Epoch.num_pos _

/-! ## Divergence from low slots -/

def oneAM (i : Fin 2) : AM cfg.N :=
  AM.counts ⟨[i], many⟩

lemma oneAM_list (i : Fin 2) : (oneAM i).list = [i] :=
  List.perm_singleton.mp (AM.perm_counts ⟨[i], many⟩)

lemma one_low (i : Fin 2) : (Key.angular (c := cfg) i (oneAM i)).low := by
  simp [Key.low, ← AM.length_list, oneAM_list]

/-- Trace combination of slots, including the neutral vertical slot. -/
def traceRow : Pose cfg →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj .vert + ∑ i, ContinuousLinearMap.proj (.angular i (oneAM i)))

lemma traceRow_apply (a : Pose cfg) :
    traceRow a = a .vert + ∑ i, a (.angular i (oneAM i)) := by
  simp [traceRow]

lemma trace_record (a : Pose cfg) (ω r : ℝ) :
    traceRow (slot (FVec.record (a, ω) r)) = traceRow a := by
  simp [traceRow_apply, slot_record, one_low, show (Key.vert (c := cfg)).low from rfl]

lemma two_le : 1 + 1 ≤ (cfg.N : ℕ∞) + 1 :=
  add_le_add_left (by exact_mod_cast many) _

/-- Read out the base divergence of the contact drift. -/
lemma trace_read {h : Stage → ℝ} (hh : CAt ((cfg.N : ℕ∞) + 1) h pole) :
    traceRow (read cfg h) = ∑ i, pd i (fun x => (drift h (x, 0)).1 i) Cyl.focus := by
  rw [traceRow_apply, Fin.sum_univ_succ (n := 2)]
  simp only [drift, zero_dotProduct, sub_zero, X.cons_zero, X.cons_succ]
  congr 1
  · exact ((pds_left [0] (hh.lower (by simp))).symm :)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [read_pds _ hh, Key.word, oneAM_list]
    exact ((pds_left [i.succ] (hh.pd (.inr i) two_le)).symm :)

lemma trace_fiber {Y : X 3 → X 3} (hy : CAt ((cfg.N : ℕ∞) + 1) Y Cyl.focus) :
    traceRow (read cfg (fiber Y)) = (jac Y Cyl.focus).tr := by
  rw [trace_read (fiber_reg hy)]
  have h := hy.lower (show 1 ≤ _ from by enat_omega)
  refine Finset.sum_congr rfl fun i _ => Eq.trans ?_ (pd_apply i h.diff1 i)
  refine pd_congr i ((h.ev (by simp)).mono fun x hx => ?_)
  cases i using Fin.cases <;> simp [drift, fiber_zero, fiber_pd (x, 0) hx]

omit [Epoch] in
/-- Highest homogeneous part is independent of point of differentiation
(compare `Tape.tape_eval`, which gets all coefficients, at the origin). -/
private lemma read_top {m n : ℕ} {T : Tape (Fin 2) ℝ n} (hm : m ≤ n) (hs : T.Symm)
    (h : ∀ w : TapeIdx (Fin 2) n, m < w.val.length → T w = 0) (θ : X 2) :
    htape m T.eval θ = T.part hm := by
  unfold Tape.eval
  rw [htape_sum (fun _ _ => HTape.cAt_eval _ _),
    Finset.sum_eq_single_of_mem (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (n+1)) (Finset.mem_univ _)]
  · exact HTape.htape_eval (hs.part _) _
  · intro i _ hi
    rcases lt_or_gt_of_ne (show i.val ≠ m from fun e => hi (Fin.ext e)) with hl | hg
    · exact HTape.htape_eval_higher (hs.part _) hl _
    · have hz : ∀ a, T.part (Nat.le_of_lt_succ i.isLt) a = 0 := fun a => h _ (by simpa)
      unfold HTape.eval
      simp only [hz, smul_zero, Finset.sum_const_zero]
      exact htape_zero

private lemma angular_pd (F : FVec) (θ : X 2) (i : Fin 2) :
    pd i (fun θ => (slot F).angular θ i) θ = slot F (.angular i (oneAM i)) := by
  let a : AM cfg.N → ℝ := fun q => slot F (.angular i q)
  let T : Tape (Fin 2) ℝ cfg.N := fun w => a (AM.counts w)
  have hs : T.Symm :=
    fun _ _ e => congrArg a (AM.ext (e.count_eq _) (e.count_eq _))
  refine congrFun (read_top many hs ?_ θ) (fun _ => i)
  intro w hw
  have hd : 1 < (AM.counts w).deg := by
    rwa [← AM.length_list, (AM.perm_counts w).length_eq]
  change slot F (.angular i (AM.counts w)) = 0
  simp [slot_apply, FVec.frame, injectLow, Key.low, not_le.mpr hd]

/-- The low field has constant divergence. -/
lemma trace_field (F : FVec) (c x : X 3) :
    (jac (F.field c) x).tr = traceRow (slot F) := by
  let y := X.tail (x - c)
  have hj (i : Fin 3) : jac (F.field c) x i i = pd i (fun z => F.field c z i) x :=
    (pd_apply i ((field_reg F c x).diff le_top) i).symm
  have hg : CAt ⊤ (slot F).graph y := (Pose.smooth_graph _ _).right
  have ha : CAt ⊤ (slot F).angular y := (Pose.smooth_angular _ _).right
  rw [traceRow_apply, Mat.tr, Fin.sum_univ_succ]
  simp only [hj, FVec.field, ← slot_apply, X.cons_zero, X.cons_succ]
  congr 1
  · pdiff
    simp [Pose.slope, X.tail]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← angular_pd F y i]
    pdiff
    fin_cases i <;> simp [X.tail, y]

/-! ## Ratio reduction and mixed trace -/

section
open StableAttractors.Extensions
omit [Epoch]

def north : X 3 := -X.cons 1 0

/-- Reduce to space + momentum ratio (frequency normalized negative). -/
def reduce (o : X 4) (P : Z4 → ℝ) (u : Stage) : ℝ := -P (FVec.testAt o u)

def Homog (P : Z4 → ℝ) : Prop :=
  ∀ (z : Z4) (t : ℝ), 0 < t → P (z.1, t • z.2) = t * P z

variable (o : X 4)

lemma test_pole : FVec.testAt o pole = (o, north) := by
  simp [FVec.testAt, pole, north, Source.lift]

lemma test_reg (u : Stage) : CAt ⊤ (FVec.testAt o) u := by
  unfold FVec.testAt Source.lift
  dsimp only
  est

lemma test_x (i : Fin 3) :
    pd i (fun x => FVec.testAt o (x, 0)) Cyl.focus = axis Z4 (.inl i.succ) := by
  unfold FVec.testAt Source.lift
  dsimp only
  pdiff
  ext j
  · cases j using Fin.cases <;> simp [Ne.symm i.succ_ne_zero]
  · simp

lemma test_rel (u : Stage) (i : Fin 2) :
    pd (.inr i) (FVec.testAt o) u = -axis Z4 (.inr i.succ) := by
  unfold FVec.testAt Source.lift
  dsimp only
  pdiff
  ext j
  · simp
  · cases j using Fin.cases <;> simp [Ne.symm i.succ_ne_zero]

variable {P : Z4 → ℝ}

lemma reduce_reg {n : ℕ∞} (hp : CAt n P (o, north)) : CAt n (reduce o P) pole := by
  rw [← test_pole o] at hp
  exact (CAt.thenPost ((test_reg _ _).lower le_top) hp).neg

lemma radial (hd : Homog P) {x : X 4} (hp : DifferentiableAt ℝ P (x, north)) :
    -P (x, north) = pd (.inr 0) P (x, north) := by
  have n := hp.along_line (axis Z4 (.inr 0))
  have g : HasDerivAt (fun t : ℝ => (1 - t) * P (x, north)) (-P (x, north)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const (P (x, north))
  refine (g.congr_of_eventuallyEq ?_).unique n
  filter_upwards [eventually_lt_nhds zero_lt_one] with t ht
  refine Eq.trans ?_ (hd (x, north) _ (sub_pos.mpr ht))
  rw [sub_smul, one_smul]
  simp [north, X.cons_one_zero, Prod.add_def, sub_eq_add_neg]

end

lemma trace_reduction {o : X 4} {P : Z4 → ℝ}
    (hp : CAt ((cfg.N : ℕ∞) + 1) P (o, north)) (hd : Homog P) :
    traceRow (read cfg (reduce o P)) = cross P (o, north) := by
  have hr := reduce_reg o hp
  rw [← test_pole o] at hp ⊢
  have hc := test_reg o pole
  let test (x : X 3) := FVec.testAt o (x, 0)
  have ht : DifferentiableAt ℝ test Cyl.focus := hc.left.diff le_top
  rw [trace_read hr, cross]
  refine Finset.sum_congr rfl fun i _ => ?_
  have dp : DifferentiableAt ℝ (pd (.inr i) P) (test Cyl.focus) := (hp.pd _ two_le).diff1
  refine Eq.trans ?_ ((pd_chain i dp ht).trans (by rw [test_x]; rfl))
  -- It suffices to identify velocities along (x, 0).
  apply pd_congr
  filter_upwards [ht.continuousAt.eventually (hp.ev (by simp))] with x h
  have dh : DifferentiableAt ℝ P (FVec.testAt o (x, 0)) := h.diff (by enat_omega)
  cases i using Fin.cases
  · simp only [drift, X.cons_zero, zero_dotProduct, sub_zero]
    exact radial hd dh
  · simp only [drift, X.cons_succ]
    unfold reduce
    rw [pd_neg, pd_chain _ dh ((test_reg _ _).diff le_top), test_rel, map_neg, neg_neg]
    rfl

/-! ## The low frame symbol -/

section
open Packet.PolarCalc

/-- Left symbol's constant part is constant in space. -/
def leftRow : FVec →L[ℝ] TwoMat :=
  LinearMap.toContinuousLinearMap {
    toFun F := Glass.pol (F .scalar - traceRow (slot F) / 2) (F .spin)
    map_add' F H := by
      rw [← pol_add, map_add, map_add, Pi.add_apply, add_div, add_sub_add_comm]
      rfl
    map_smul' r F := by
      rw [← pol_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_div_assoc, ← mul_sub]
      rfl }

lemma left_eq (F : FVec) :
    leftRow F = Glass.pol (F .scalar - traceRow (slot F) / 2) (F .spin) := rfl

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Principal scalar multiplier. -/
def ip : ℝ →L[ℝ] Matrix ι ι ℂ :=
  ((ContinuousLinearMap.toSpanSingleton ℂ (1 : Matrix ι ι ℂ)).restrictScalars ℝ).comp
    (-Complex.I • Complex.ofRealCLM)

omit [Epoch] in
lemma cxL_one : cxL 1 = (1 : Matrix ι ι ℂ) := cx_one

end

lemma lo_apply (F : FVec) (c : X 3) (z : Z3) :
    F.lo c z = ip (z.2 ⬝ᵥ twig (z.1 - c) (slot F)) + cxL (leftRow F) := by
  rw [FVec.lo, FVec.left, trace_field]
  rfl

lemma lo_add (F H : FVec) (c : X 3) :
    (F+H).lo c = F.lo c + H.lo c := by
  funext z
  simp only [Pi.add_apply, lo_apply, dotProduct_add, map_add]
  rw [add_add_add_comm]

lemma lo_smul (r : ℝ) (F : FVec) (c : X 3) :
    (r • F).lo c = r • F.lo c := by
  funext z
  simp only [Pi.smul_apply, lo_apply, dotProduct_smul, map_smul, smul_add]

lemma lo_scalar (r : ℝ) (c : X 3) (z : Z3) :
    (FVec.mk 0 r).lo c z = r • 1 := by
  have hs : slot (FVec.mk 0 r) = 0 := by
    funext i
    simp [slot_apply, FVec.frame, injectLow]
  rw [lo_apply, left_eq, hs]
  simp only [map_zero, dotProduct_zero, zero_add, zero_div, sub_zero]
  change cxL (Glass.pol r 0) = _
  rw [pol_scalar, map_smul, cxL_one]

variable {m : ℝ}

lemma write_sym {u : ℋ Stage} (hu : Cv u pole)
    {z : ℋ (Pose cfg)} (hz : K.Bd m z) :
    K.Sym 0 m (write z) u := by
  have ht : K.Sym 0 0 (fun x => twig (x.1-Cyl.focus)) u := Patch.sym_cv hu (by est [twig_reg])
  have hp : K.Sym 0 0 (fun x => X.cons 1 x.2) u := Patch.sym_cv hu (by est)
  change K.Sym _ _ (fun x => X.cons 1 x.2 ⬝ᵥ twig (x.1-Cyl.focus) z) u
  est

variable {F : ℋ FVec} {x c ξ : ℋ (X 3)} {δ ℓ : ℝ}

set_option backward.isDefEq.respectTransparency.types false in
lemma lo_sym (hF : K.Bd m F) (hx : K.Bd (-δ) (x - c)) (hδ : 0 < δ)
    (hξ : K.Bd ℓ ξ) (hℓ : 0 ≤ ℓ) :
    K.ASym (Sum.elim (fun _ => 0) (fun _ => -ℓ)) (m + ℓ) (F.lo c) (x, ξ) := by
  let d : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => 0) (fun _ => -ℓ)
  have h1 : K.ASym d 0 (fun y => y.1-c) (x, ξ) := by
    refine Gauge.Drift.sym ?_ (hx.mono (by price)).dom
    refine Gauge.Drift.sub ?_ (.const c)
    refine Gauge.Drift.of_linear (ContinuousLinearMap.fst ℝ (X 3) (X 3)) ?_
    rintro (i | i)
    · change K.g.Dom _ (_ * K.val ^ (0 : ℝ)); dominance
    · exact Gauge.Dom.zero
  have ht := Patch.asym_cv h1 (hx.cv_of_neg (by price)) (twig_reg _)
  have h2 : K.ASym d ℓ (fun y => y.2) (x, ξ) := by
    refine Gauge.Drift.sym ?_ hξ.dom
    refine Gauge.Drift.of_linear (ContinuousLinearMap.snd ℝ (X 3) (X 3)) ?_
    rintro (i | i)
    · exact Gauge.Dom.zero
    · change K.g.Dom _ (_ * K.val ^ (-ℓ)); dominance
  change K.ASym d _ (fun y => F.lo c y) (x, ξ)
  simp only [lo_apply]
  est

set_option backward.isDefEq.respectTransparency.types false in
lemma lo_plot (hF : K.Modt F) (hx : K.Bd (-δ) (x - c)) (hδ : 0 < δ)
    (hξ : K.Modt ξ) :
    K.Plot .laur (fun t => F.lo c (x, t • ξ)) := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨ℓ, hℓ⟩ := hξ
  have ht : K.Bd 0 (twig (x-c)) := .of_tendsto
    ((hx.cv_of_neg (by price)).post (twig_reg _).continuousAt)
  simp only [lo_apply, smul_dotProduct]
  est

end

/-! ## Anisotropic Taylor estimate

With α = 1/(N+1/2), grade in half-steps. The critical weight for
a degree-one symbol is 2N+1. Compare spectral tags. -/

abbrev Var := Fin 3 ⊕ Fin 2

def weight : Var → ℕ
  | .inl i => if i = 0 then 2*cfg.N+1 else 2
  | .inr _ => 2*cfg.N-1

def degree (w : List Var) : ℕ := (w.map weight).sum

private def θ (i : Fin 2) : Var := .inl i.succ

section
variable [lad : Ladder]
include lad

lemma many' : 2 ≤ cfg.N := by change 2 ≤ Epoch.num alpha_stage; price

lemma min_weight (i : Var) : 2 ≤ weight i := by
  have := many'
  cases i with
  | inl i => rw [weight]; split <;> omega
  | inr i => rw [weight]; omega

lemma min_degree (w : List Var) : 2*w.length ≤ degree w := by
  simpa [degree, mul_comm] using List.sum_le_sum (fun i (_ : i ∈ w) => min_weight i)

/-- A word made only of weight-two letters is pure angle; find its multiplicity index. -/
private lemma angle_word {w : List Var} {n : ℕ} (h : ∀ i ∈ w, weight i ≤ 2)
    (hlen : w.length ≤ n) :
    ∃ a : AM n, a.deg = w.length ∧ w.Perm (a.list.map θ) := by
  obtain ⟨l, rfl⟩ : ∃ l, w = List.map θ l := by
    clear hlen
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons i w ih =>
      obtain ⟨hi, hw⟩ := List.forall_mem_cons.mp h
      obtain ⟨l, rfl⟩ := ih hw
      have hn := many'
      rcases i with i | i
      · cases i using Fin.cases
        · rw [weight, ite_eq_left rfl] at hi; omega
        · rename_i i; exact ⟨i :: l, rfl⟩
      · rw [weight] at hi; omega
  rw [List.length_map] at hlen ⊢
  have e := AM.perm_counts ⟨l, hlen⟩
  exact ⟨_, (AM.length_list _).symm.trans e.length_eq, e.symm.map θ⟩

/-- Through longitudinal weight, all words fit in low slots. -/
lemma low_word {w : List Var} (hw : degree w ≤ 2*cfg.N+1) :
    ∃ k : Key cfg, k.low ∧ w.Perm k.word := by
  by_cases h : ∀ i ∈ w, weight i ≤ 2
  -- Pure angle
  · have := min_degree w
    obtain ⟨a, ha, e⟩ := angle_word h (show _ ≤ cfg.N + 1 by omega)
    exact ⟨.pure a, by simp only [Key.low, decide_eq_true_eq]; omega, e⟩
  -- Else pull out a heavier letter. It is vertical (no room left) or
  -- transverse ratio (room for at most one angle).
  push Not at h
  obtain ⟨i, hi, hg⟩ := h
  obtain ⟨l, e⟩ : ∃ l, w.Perm (i :: l) := by
    obtain ⟨a, b, rfl⟩ := List.mem_iff_append.mp hi
    exact ⟨_, List.perm_middle⟩
  have dl := min_degree l
  rw [show degree w = weight i + degree l from (e.map _).sum_eq] at hw
  rcases i with i | i
  · cases i using Fin.cases
    · rw [weight, ite_eq_left rfl] at hw
      rw [List.length_eq_zero_iff.mp (by omega : l.length = 0)] at e
      exact ⟨.vert, rfl, e⟩
    · simp [weight] at hg
  · have := many
    rw [weight] at hw
    have hl (j) (hj : j ∈ l) : weight j ≤ 2 :=
      (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hj)).trans
        (show degree l ≤ 2 by omega)
    obtain ⟨a, ha, e'⟩ := angle_word hl (show _ ≤ cfg.N by omega)
    refine ⟨.angular i a, by simp only [Key.low, decide_eq_true_eq]; omega, ?_⟩
    exact (e.trans (e'.cons _)).trans (List.perm_append_comm (l₁ := [_]))

end

@[price_unfold] def band (ℓ : ℝ) := 0.96*p ≤ ℓ ∧ ℓ ≤ 1.04*p

variable {ℓ : ℝ}

lemma slack_eq : tipSlack = 0.001 * α^2 * p := rfl
lemma unit_eq : (cfg.N + 1/2) * α = 1 := by
  rw [← cfg_alpha, Config.α, mul_inv_cancel₀ (by positivity)]

/-- Each unit of weight pays this much. -/
def dose (ℓ : ℝ) := α*ℓ/2 - tipSlack

def cost (ℓ : ℝ) (i : Var) := weight i * dose ℓ

def total (ℓ : ℝ) (w : List Var) := degree w * dose ℓ

lemma dose_min [lad : Ladder] (hb : band ℓ) : 0.4*α*p ≤ dose ℓ := by
  unfold dose
  price only [hb, slack_eq]

lemma high_cost [lad : Ladder] (hb : band ℓ) {w : List Var}
    (h : 2*cfg.N + 1 < degree w) :
    ℓ + 0.4*α*p ≤ total ℓ w := by
  unfold total
  calc
    _ ≤ (2*cfg.N + 2)*dose ℓ := by
      unfold dose
      price only [hb, slack_eq, unit_eq]
    _ ≤ _ := by price only [dose_min hb, h]

/-- Common neighborhood exponent. -/
@[price_unfold] def belt := -0.4*α*p
@[price_unfold] def gap := 0.3*α*p

/-- Symbol control on the belt of the momentum-scale section. -/
def Slice (d m : ℝ) (h : ℋ (Stage → ℝ)) : Prop :=
  ∀ u : ℋ Stage, K.Bd belt (u - pole) → K.Sym d m h u

structure Spot (ℓ : ℝ) (u : ℋ Stage) : Prop where
  coarse : K.Bd belt (u - pole)
  costed (i : Var) : K.Bd (-cost ℓ i) (Axes.coord i (u-pole))

variable {d m : ℝ} {h : ℋ (Stage → ℝ)}

lemma Slice.center (hh : Slice d m h) : K.Sym d m h pole :=
  hh pole (by simp only [sub_self]; exact .zero)

lemma Slice.reg (hh : Slice d m h) :
    Ev (CAt ((cfg.N : ℕ∞)+1) h pole) := by
  simpa using hh.center.uc (cfg.N+1) le_top

@[price_unfold] def tight (d : ℝ) := 0 ≤ d ∧ d ≤ tipSlack

lemma derivative_budget [Ladder] (hd : tight d) :
    (cfg.N + 1)*d ≤ 0.005*α*p := by price [slack_eq, unit_eq]

/-- If low slots are small enough, the value at an anisotropic spot
is small: even multiplying by frequency we will retain a gain `gap`. -/
lemma taylor [Ladder] (hb : band ℓ) (hd : tight d)
    (hh : Slice d (m + (cfg.N+1)*d) h)
    (hlow : ∀ i : Key cfg, i.low → K.Bd (m-2*p) (read cfg h i))
    {u : ℋ Stage} (hu : Spot ℓ u) :
    K.Bd (m-gap-ℓ) (h u) := by
  let n := cfg.N + 1
  -- Target jet estimate on this scale, with the anisotropic costs c.
  let c : ℋ (Var → ℝ) := fun i => K.val ^ cost ℓ i
  let s : ℋ ℝ := K.val ^ (m-gap-ℓ)
  have hw (w : List Var) : K.Mag (total ℓ w) (w.map c).prod := by
    unfold total degree
    induction w with
    | nil => simp only [List.map, List.prod_nil, List.sum_nil, Nat.cast_zero, zero_mul]; dominance
    | cons i w ih =>
      simp only [List.map, List.sum_cons, List.prod_cons, Nat.cast_add, add_mul]
      exact (K.pow_mag _).mul ih
  have hs : K.Mag (m-gap-ℓ) s := K.pow_mag _
  -- High derivatives: rough symbol estimate suffices, even on whole belt.
  have full (x : ℋ Stage) (hx : K.Bd belt (x-pole))
      (w : List Var) (hlen : w.length ≤ n) (ht : 2*cfg.N + 1 < degree w) :
      K.Bd (m-gap-ℓ + total ℓ w) (pds w h x) := by
    unfold n at hlen
    exact ((hh x hx).kword w).mono
      (by price! only [hd, high_cost hb ht, hlen, derivative_budget hd])
  have base : K.g.Sym n h pole c s := by
    refine ⟨(hh.center.lower le_top).uc, fun w hwlen _ =>
      Scale.Bd.dom_of_lo ?_ (hs.mul (hw w)).lo⟩
    by_cases ht : 2*cfg.N + 1 < degree w
    · exact full pole (by simp only [sub_self]; exact .zero) w (by exact_mod_cast hwlen) ht
    obtain ⟨i, hi, he⟩ := low_word (not_lt.mp ht)
    refine ((hlow i hi).mono (by unfold total; price only [hb, dose_min hb])).congr ?_
    evt [hh.reg] with hr
    rw [read_pds _ hr, pds_perm he (hr.lower (by simpa [n] using hwlen))]
  -- This center estimate moves by Taylor: need only top control on the segment.
  have hv : K.g.Box c (u-pole) 1 :=
    fun i => by unfold c; dominance +defeq only [hu.costed i]
  have moved := base.move hv (by
    intro t ht
    have hx : K.Bd belt (pole + t • (u-pole) - pole) := by vdom [ht, hu.coarse]
    refine ⟨(hh _ hx).uc n le_top, fun w he => ?_⟩
    refine (full _ hx w he.le ?_).dom_of_lo (hs.mul (hw w)).lo
    have := min_degree w
    omega)
  simpa using Scale.Bd.of_dom moved.val

lemma read_bd (hd : 0 ≤ d) (hh : Slice d m h) :
    K.Bd (m + (cfg.N+1)*d) (read cfg h) := by
  refine Scale.Bd.pi fun i => ?_
  refine ((hh.center.kword i.word).mono (by price! only [hd, i.word_len])).congr ?_
  evt [hh.reg] with hr
  rw [read_pds _ hr]

lemma cv_belt [Ladder] {E : Type} [NormedAddCommGroup E] {x y : ℋ E} {a : E}
    (hx : Cv x a) (hy : K.Bd belt (y-x)) : Cv y a :=
  Cv.perturb_bd hx hy (by price)

/-! ## Geometry of the tip -/

/-- Tip in a good rate window. -/
structure Window (v : Cyl.Rates) (o : ℋ (X 4)) (ℓ : ℝ) (w : ℋ Z4) : Prop
    extends Tip v o ℓ w where
  rates : Source.Good cfg v

/-- Signed longitudinal frequency. -/
def rate (w : Z4) : ℝ := w.2 0

/-- Spatial location (recentered) and momentum ratio. -/
def loc (o : X 4) (w : Z4) : Stage :=
  (Cyl.focus + X.tail (w.1-o), (rate w)⁻¹ • X.tail w.2)

namespace Window

variable {v : Cyl.Rates} {o : ℋ (X 4)} {w : ℋ Z4}
variable (hw : Window v o ℓ w)
include hw

lemma band_w : band ℓ := ⟨hw.lower, hw.upper⟩

lemma mag : K.Mag ℓ (rate w) := hw.freq

lemma pos_scale : Ev (0 < -rate w) := hw.neg.mono fun h => neg_pos.mpr h

lemma freq_eq : Ev (rate w • X.cons 1 (loc o w).2 = w.2) := by
  evt [hw.pos_scale] with hp
  unfold rate at hp
  simp [loc, ← X.cons_smul, smul_inv_smul₀ (neg_pos.mp hp).ne, rate]

lemma base_eq : Ev ((FVec.testAt o (loc o w)).1 = w.1) := by
  evt [hw.time] with ht
  simp only [FVec.testAt, loc, add_sub_cancel_left]
  ext i
  cases i using Fin.cases <;> simp [ht, X.tail]

lemma freq_scale :
    Ev (-rate w • (FVec.testAt o (loc o w)).2 = w.2) := by
  evt [hw.freq_eq] with h
  simpa [FVec.testAt, Source.lift] using h

lemma lift_eq {P : ℋ (Z4 → ℝ)} (hP : Ev (Homog P)) :
    Ev (P w = rate w * reduce o P (loc o w)) := by
  evt [hP, hw.base_eq, hw.freq_scale, hw.pos_scale] with hP hx hξ hp
  have e := hP (FVec.testAt o (loc o w)) _ hp
  rw [hx, hξ] at e
  unfold reduce
  rw [mul_neg, ← neg_mul, ← e]

lemma realize :
    Ev (∀ Y : X 3 → X 3, w.2 ⬝ᵥ Y (loc o w).1 = rate w * fiber Y (loc o w)) := by
  evt [hw.freq_eq] with h
  intro Y
  rw [fiber, ← smul_eq_mul, ← smul_dotProduct, h]

lemma field_eq (F : ℋ FVec) :
    Ev (F.phase (X.tail o) (X.tail w.1, w.2) =
      rate w * write (slot F) (loc o w)) := by
  evt [hw.realize] with h
  unfold FVec.phase FVec.field write
  rw [← h]
  simp [loc, slot_apply]

lemma tilt (i : Fin 2) : |v.α i - α| < α ^ 3 := hw.rates.near i

lemma spot [Ladder] : Spot ℓ (loc o w) := by
  have hN := many'
  have over : (2 * cfg.N + 1)*dose ℓ = ℓ - (2 * cfg.N + 1)*tipSlack := by
    unfold dose
    price only [unit_eq]
  have err (i : Fin 2) : |2*dose ℓ + 2*tipSlack - v.α i*ℓ| ≤ tipSlack := by
    have normalized : α^3*ℓ ≤ tipSlack := by price only [hw.upper, slack_eq]
    unfold dose
    price only [hw.tilt i, normalized, hw.lower]
  have pos : 0 ≤ tipSlack := by price only [slack_eq]
  have hb (i : Var) : K.Bd (-cost ℓ i) (Axes.coord i (loc o w-pole)) := by
    unfold cost
    rcases i with i | i
    · simp only [Axes.coord_inl, Axes.coord_pi, loc, pole, Prod.fst_sub, add_sub_cancel_left]
      cases i using Fin.cases
      · simp only [weight, ↓reduceIte, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        exact hw.pos.mono (by price only [over, pos])
      · rename_i i
        simp only [weight, i.succ_ne_zero, ↓reduceIte, Nat.cast_ofNat]
        exact (hw.angle i).mono (by price only [err i])
    · rw [weight, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      change K.Bd _ (((rate w)⁻¹ • X.tail w.2 - 0) i)
      simp only [sub_zero, Pi.smul_apply, X.tail]
      exact (hw.mag.inv.bd.smul (hw.dir i)).mono
        (by price only [err i, over, pos, hN])
  refine ⟨?_, hb⟩
  have hc (i : Var) : K.Bd belt (Axes.coord i (loc o w-pole)) :=
    (hb i).mono (by unfold cost; price only [dose_min hw.band_w, min_weight i])
  conv => arg 3; enter [_]; rw [← Axes.expansion (loc o w-pole)]
  est

variable [lad : Ladder]
include lad

lemma near_loc : K.Bd belt (loc o w - pole) := hw.spot.coarse

/-! ### Applications of the Taylor estimate -/

/-- Low agreement with a tame model `g` implies phase agreement. -/
lemma match_low (hd : tight d) (hh : Slice d m h)
    {g : ℋ (Stage → ℝ)} (hg : Slice 0 (m+(cfg.N+1)*d) g)
    (low : ∀ i : Key cfg, i.low → K.Bd (m-2*p) ((read cfg h - read cfg g) i)) :
    K.Bd (m-gap) (rate w * h (loc o w) - rate w * g (loc o w)) := by
  simp only [← mul_sub]
  have hsub : Slice d (m+(cfg.N+1)*d) (h-g) := by
    intro u hu
    change K.Sym _ _ (fun x => h x - g x) u
    est [hh u hu, (hg u hu).kcost hd.1]
  refine ((hw.mag.bd.mul (taylor hw.band_w hd hsub ?_ hw.spot)).mono (by price))
  intro i hi
  refine (low i hi).congr ?_
  evt [hh.reg, hg.reg] with hr hg
  rw [read_sub _ hr hg]

/-- Application to the low lift, matching low slots exactly. -/
lemma lifted_error (hd : tight d) (hh : Slice d m h) (ω r : ℋ ℝ) :
    K.Bd (m-gap) (rate w * h (loc o w) -
      (FVec.record (read cfg h, ω) r).phase (X.tail o) (X.tail w.1, w.2)) := by
  evrw [hw.field_eq (FVec.record (read cfg h, ω) r)]
  refine hw.match_low hd hh (fun u hu => write_sym (cv_belt cv_const hu) ?_) ?_
  · refine Scale.Bd.pi fun i => ?_
    simp only [slot_record]
    split
    · est [read_bd hd.1 hh]
    · exact .zero
  · intro i hi
    simp only [read_write, Pi.sub_apply, slot_record, hi, ↓reduceIte, sub_self]
    exact .zero

end Window

/-! ## Taylor estimates for the coordinate variation -/

open scoped SymbolEst.Linear

lemma field [Ladder] {v : Cyl.Rates} {t : ℋ ℝ} {Y : ℋ (X 3 → X 3)} {w : ℋ Z4}
    (hw : Window v (X.cons t Cyl.focus) ℓ w) (hd : tight d)
    (hy : ∀ x : ℋ (X 3), K.Bd belt (x - Cyl.focus) → K.Sym d m Y x)
    (ω r : ℋ ℝ) :
    let F : ℋ FVec := FVec.record (read cfg (fiber Y), ω) r
    K.Bd (m-gap) (F.phase Cyl.focus (X.tail w.1, w.2) - (w.2 ⬝ᵥ Y (X.tail w.1))) ∧
    Ev (∀ x, (jac (F.field Cyl.focus) x).tr = (jac Y Cyl.focus).tr) := by
  have hh : Slice d m (fiber Y) := by
    intro u hu
    have hx := hy u.1 (by simpa [pole] using hu.fst)
    have hub : K.Bd 0 u := by vdom [hu]
    unfold fiber
    est
  constructor
  · refine (hw.lifted_error hd hh ω r).neg.congr ?_
    evt [hw.realize] with e
    rw [neg_sub, ← e]
    simp [loc]
  · have hc := hy Cyl.focus (by simp only [sub_self]; exact .zero)
    evt [hc.uc (cfg.N + 1) le_top] with hr
    push_cast at hr
    intro x
    rw [trace_field, trace_record, trace_fiber hr]

/-! ## Taylor estimates for the aligned generator -/

def targetTrace (v : Cyl.Rates) := v.κ + v.b 0 + v.b 1

lemma trace_target (v) :
    traceRow (target cfg v).1 = targetTrace v := by
  rw [traceRow_apply, target_vert]
  simp [targetTrace, target_angular, oneAM_list, add_assoc]

def leading (v : Cyl.Rates) (o : X 4) (w : Z4) : ℝ :=
  w.2 ⬝ᵥ (X.cons v.κ v.b * X.tail (w.1-o))

namespace Window

variable {v : Cyl.Rates} {o : ℋ (X 4)} {w : ℋ Z4}
variable (hw : Window v o ℓ w)
include hw

lemma leading_eq : Ev (leading v o w = rate w * fiber (dilator v) (loc o w)) := by
  evt [hw.realize] with e
  rw [← e]; simp [loc, dilator, leading]

lemma leading_bd [Ladder] : K.Bd (0.3*p) (leading v o w) := by
  unfold leading dotProduct
  apply Scale.Bd.sum
  intro i _
  cases i using Fin.cases
  · simp only [Pi.mul_apply, X.cons_zero]
    exact (hw.freq.bd.mul ((K.const_bd _).mul hw.pos)).mono (by price [slack_eq])
  · rename_i i _
    simp only [Pi.mul_apply, X.cons_succ]
    exact ((hw.dir i).mul ((K.const_bd _).mul (hw.angle i))).mono (by price [slack_eq])

lemma leading_error [Ladder] (hd : tight d) {P : ℋ (Z4 → ℝ)} (hp : Ev (Homog P))
    (hh : Slice d 0 (reduce o P))
    (ha : K.Bd (-2*p) (read cfg (reduce o P) - (target cfg v).1)) :
    K.Bd (-gap) (P w - leading v o w) := by
  evrw [hw.lift_eq hp, hw.leading_eq]
  rw [← zero_sub]
  refine hw.match_low hd hh ?_ ?_
  · intro u hu
    have hx : K.Bd 0 u := by vdom [hu]
    unfold fiber dilator
    est
  · intro i _
    change K.Bd _ ((read cfg _ - (target cfg v).1) i)
    vdom [ha]

end Window

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.TipProof
