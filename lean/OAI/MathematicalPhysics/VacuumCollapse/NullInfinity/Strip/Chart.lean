module

public import OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip.StripCritical
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Optical estimates on a window

This file proves `Scene.chart`: on a compact u-band, the estimates in
`Optical`. We only work with the metric and estimates on that window
(a `Sheet`).

1. Normal L² from envelope bound.
2. Bound Hessian modulo dy², and connection with incoming direction.
3. Causal decomposition: work with families of bounded vectors; for causal
   vectors, subtracting the incoming component leaves size O(√speed).
   Get the pointwise estimates.
4. Modulus of continuity using square-root coordinates.
5. Displacement estimate: exploit transverse speed factor. Assemble.
-/

/-!
# Recovery of the normal L² bound
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped SmoothBranching.RealArith

open Critical SmoothBranching.Far SmoothBranching.Far.Sys _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped _root_.Matrix Matrix.Norms.Elementwise

attribute [local irreducible] cnorm jnorm

section

def singular (z : V 4) := (√(z 0))⁻¹
def inside (G l r : ℝ) := {z ∈ window G l r | 0 < z 0}

structure Sheet where
  K : V 4 → M
  G : ℝ
  l : ℝ
  r : ℝ
  A : Envelope
  gate : G ∈ Ioc 0 1
  safe : Set M
  compact : IsCompact safe
  robust : ∀ m ∈ safe, Robust m
  continuous : ContinuousOn K (window G l r)
  closed_safe : ∀ z ∈ window G l r, K z ∈ safe
  closed_shape : ∀ z ∈ window G l r, Shape (K z) (z 0)
  int {z} : z ∈ inside G l r → Interior K z
  k : SingleJet (inside G l r) 200 K 1
  shift : SingleJet (inside G l r) 200 (pd 0 (bsh ∘ K)) 1
  sharp : SingleJet (inside G l r) 200 (pd 0 K) (1 + price A)
  screen : Bound (inside G l r) (Saa K) 1
  sy (i) : Bound (inside G l r) (sSlot K 0 (tanIx i)) (1 + price A)
  syy : Bound (inside G l r) (kappa K) (1 + price A)

namespace Sheet
variable (s : Sheet) {z : V 4}

abbrev W := window s.G s.l s.r
abbrev U := inside s.G s.l s.r

lemma pos (hz : z ∈ s.U) : 0 < z 0 := hz.2

lemma unit (hz : z ∈ s.U) : z 0 ∈ Ioc 0 1 :=
  ⟨hz.2, hz.1.1.2.le.trans s.gate.2⟩

lemma lapse : SingleJet s.U 200 (f ∘ s.K) 1 := s.k.entry 0 1

lemma b : SingleJet s.U 200 (bsh ∘ s.K) 1 :=
  s.k.post s.compact (fun _ h => cd_b contDiffAt_id (s.robust _ h).screen.det_ne)
    (fun _ _ hz => s.closed_safe _ hz.1)

abbrev cost := 1 + price s.A

end Sheet
end

namespace Sheet
variable (s : Sheet) {z : V 4}

lemma pay : Bound s.U s.cost (price s.A) := by
  have h : Bound s.U (fun _ => (1 : ℝ)) (price s.A) := by
    have cp := mul_pos (s.A.pos s.l) (wt_pos false s.l)
    refine ⟨_, inv_pos.mpr cp, fun z hz => ?_⟩
    rw [norm_one, le_inv_mul_iff₀ cp, mul_one]
    exact (fee_floor _ _ (s.unit hz) hz.1.2.1.1).trans (fee_le_price _ (s.unit hz))
  exact h.add (Bound.refl fun _ hz => (price_pos _ hz.2).le)

lemma expense : Bound s.U s.cost singular := by
  obtain ⟨C, h⟩ := s.A.upper s.r
  have p := (s.A.pos _).trans_le (h _ le_rfl)
  refine s.pay.trans ⟨_, mul_pos p (wt_pos false s.r), fun z hz => ?_⟩
  rw [Real.norm_of_nonneg (price_pos _ hz.2).le, price, div_eq_mul_inv]
  have ht := hz.1.2.1.2
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul (h _ ?_) (wt_mono _ ht) (wt_pos ..).le p.le) (by positivity)
  rw [log_height hz.2]
  rarith [ht, Real.log_nonpos hz.2.le (s.unit hz).2]

lemma normal_l2 : NormalL2 s.K s.W := by
  obtain ⟨C, p, h⟩ := (s.sharp.lower (by decide : 100 ≤ 200)).single.trans s.pay
  refine ⟨fun i => (C * Real.exp s.r * Real.exp (1 / 512)) * s.A.f (-i), ?_, fun i z hz hgt => ?_⟩
  · exact (s.A.sums.mul_left _).congr fun _ => (mul_pow ..).symm
  have a := (Real.exp_pos _).trans_le hgt.1
  have b := pos_of_mul_pos_right a (Real.exp_pos _).le
  have e : s.A.f (Real.log (height z)) ≤ s.A.f (-i) * Real.exp (1 / 512) :=
    s.A.bound ((Real.le_log_iff_exp_le a).mpr hgt.1)
      (((Real.log_le_iff_le_exp a).mpr hgt.2).trans (le_add_of_nonneg_right zero_le_one))
  refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (h z ⟨hz, b⟩)) (Real.sqrt_nonneg _)).trans ?_
  calc
    _ = C * Real.exp (z 1) * s.A.f (Real.log (height z)) := by
      rw [price, wt_eq, Real.exp_half, height, Real.sqrt_mul (Real.exp_pos _).le]
      field_simp [(Real.sqrt_pos.mpr b).ne']
      rw [Real.sq_sqrt (Real.exp_pos _).le]
    _ ≤ C * Real.exp s.r * (s.A.f (-i) * Real.exp (1 / 512)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz.2.1.2) p.le) e
        (s.A.pos _).le (by positivity)
    _ = _ := by ring

lemma normal : SingleJet s.U 200 (pd 0 s.K) singular :=
  s.sharp.trans (s.expense.pull (p := Prod.snd) (fun _ hz => hz))

end Sheet

/-!
# Tools for sheet estimates
-/

section

namespace Bound

variable {α : Type} {s : Set α} {w : α → ℝ}

lemma sp {n} {u : α → V (n + 1)} (h : Bound s u w) : Bound s (fun z => SmoothBranching.sp (u z)) w :=
  via h (fun _ _ => norm_sp_le _)

lemma up {u : α → V 2} (h : Bound s u w) : Bound s (fun z => up (u z)) w :=
  pi fun i => Fin.cases (zero fun _ => h.nonneg)
    (Fin.cases (zero fun _ => h.nonneg) h.app) i

end Bound

/-! Weight conventions: use `singular` and `root` internally, compare to
`√(height z)` at the end of an estimate. -/

def root (z : V 4) := √(z 0)

/-- Rescaled transverse speed. -/
def transv (z v : V 4) := v 0 + z 0 * v 1

lemma speed_eq (z v) : speed z v = ex z * |transv z v| := by
  change |D yLoc z v| = _
  rw [Interior.dy, abs_mul, ex, abs_of_pos (Real.exp_pos _)]
  rfl

namespace Sheet
variable (s : Sheet) {z : V 4}

lemma time : Bound s.W ex 1 :=
  .compact (u := Real.exp) (s := s.W)
    (p := fun z => z 1) isCompact_Icc (fun _ hz => hz.2.1) Real.continuous_exp.continuousOn

lemma inv_time : Bound s.W (fun z => (ex z)⁻¹) 1 :=
  .compact (u := Real.exp⁻¹) (s := s.W)
    (p := fun z => z 1) isCompact_Icc (fun _ hz => hz.2.1)
    (Real.continuous_exp.inv₀ fun x => Real.exp_ne_zero x).continuousOn

lemma closed_y : Bound s.W (fun z => z 0) 1 :=
  .of_const (fun _ hz => (Real.norm_of_nonneg hz.1.1).trans_le hz.1.2.le)

lemma incl : s.U ⊆ s.W := fun _ => And.left

lemma one_le : ∀ z ∈ s.U, (1 : V 4 → ℝ) z ≤ singular z :=
  fun _ hz => (one_le_inv₀ (Real.sqrt_pos.mpr hz.2)).mpr
    (Real.sqrt_le_one.mpr (s.unit hz).2)

lemma small : ∀ z ∈ s.U, root z ≤ (1 : V 4 → ℝ) z :=
  fun _ hz => Real.sqrt_le_one.mpr (s.unit hz).2

lemma y : Bound s.U (fun z => z 0) (fun z => z 0) := .refl fun _ hz => hz.2.le

lemma gain : ∀ z ∈ s.U, singular z * z 0 ≤ root z := by
  intro z hz
  rw [singular, root, inv_mul_le_iff₀ (Real.sqrt_pos.mpr hz.2), Real.mul_self_sqrt hz.2.le]

lemma to_height : Bound s.U root (fun z => √(height z)) := by
  refine Bound.root (u := root) (w := height) ?_
  refine Bound.congr ((s.inv_time.restrict s.incl).mul_left (Bound.refl fun _ hz =>
    (mul_pos (Real.exp_pos _) hz.2).le)) fun z hz => ?_
  rw [height, ex, inv_mul_cancel_left₀ (Real.exp_ne_zero _), root,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.mul_self_sqrt hz.2.le]

lemma to_high : Bound s.U singular (fun z => (√(height z))⁻¹) := by
  refine ⟨√(Real.exp s.r), by positivity, fun z hz => ?_⟩
  dsimp only
  rw [Real.norm_of_nonneg (zero_le_one.trans (s.one_le z hz)),
    height, le_mul_inv_iff₀ (Real.sqrt_pos.mpr (mul_pos (Real.exp_pos _) hz.2)),
    Real.sqrt_mul (Real.exp_pos _).le, singular, mul_left_comm,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hz.2).ne', mul_one]
  exact Real.sqrt_le_sqrt (Real.exp_le_exp.mpr hz.1.2.1.2)

lemma scale {u} (h : Bound s.U u singular) :
    Bound s.U (fun z => √(height z) * u z) 1 :=
  ((Bound.refl (fun _ _ => Real.sqrt_nonneg _)).mul (h.trans s.to_high)).mono
    fun _ _ => mul_inv_le_one

end Sheet
end

/-!
# Hessian and connection with the incoming direction
-/

namespace Sheet
open SmoothBranching.Coord

variable (s : Sheet) {z : V 4}

section

def coeff (z) := z 0 * schouten s.K z 0 0
def psi (z) := -(ex z)⁻¹ * s.coeff z
def remainder (z) :=
  hessian s.K height z - s.psi z • Matrix.vecMulVec (grad height z) (grad height z)

abbrev e (i : Fin 4) : V 4 := Pi.single i 1

lemma transv_bound (v) : Bound s.W (fun z => transv z v) 1 :=
  (.add (.const ..) (s.closed_y.mul_left (.const ..)))

end

lemma high : Bound s.U s.coeff singular := s.syy.trans s.expense

lemma singularity : Bound s.U s.psi singular :=
  (s.inv_time.restrict s.incl).neg.mul_left s.high

/-! Schouten: mixed entries -/

variable [CurvatureAPI] [BianchiAPI]

def Rate (i j) := Bound s.U (fun z => schouten s.K z i j) singular

omit [BianchiAPI] in
lemma swap {i j} (h : s.Rate i j) : s.Rate j i :=
  Bound.congr h fun _ hz => (s.int hz).s_sym.apply i j

lemma fill (i) (h : s.Rate i 0) (g : ∀ a, s.Rate i (ang a)) : s.Rate i 1 :=
  Bound.congr (((s.closed_y.restrict s.incl).mul_left h).sub
    (Bound.sum fun a => (s.b.value.app a).mul_left (g a)))
    (fun _ hz => schouten_eq (s.int hz) i)

lemma mixed (i : Fin 3) (j) : s.Rate i.succ j := by
  have a (i : Fin 3) : s.Rate i.succ 0 := s.swap ((s.sy i).trans s.expense)
  have b (q r) : s.Rate (ang q) (ang r) :=
    (s.screen.entry q r).mono s.one_le
  have c (i : Fin 3) (q) : s.Rate i.succ (ang q) := by
    refine Fin.cases ?_ (fun r => b r q) i
    exact s.swap (s.fill _ (a _) (b q))
  exact Fin.cases (a i) (Fin.cases (s.fill _ (a i) (c i)) (c i)) j

omit [CurvatureAPI] [BianchiAPI] in
lemma trace_tang (i : Fin 3) :
    Bound s.U (fun z => s.coeff z * transv z (e i.succ)) root :=
  (((s.high.mul s.y).mono s.gain).mul_right (.const _ (e i.succ 1))).congr
    (fun _ _ => by simp [transv, e, Pi.single_apply])

def rem (z) (i j) :=
  z 0 * schouten s.K z i j - s.coeff z * transv z (e i) * transv z (e j)

lemma residual (i j) : Bound s.U (fun z => s.rem z i j) root := by
  have a (i : Fin 3) j : Bound s.U (fun z => s.rem z i.succ j) root :=
    (((Bound.mul (s.mixed i j) s.y).mono s.gain).congr (fun _ _ => mul_comm ..)).sub
      ((s.trace_tang i).mul_right ((s.transv_bound _).restrict s.incl))
  refine Fin.cases ?_ (fun i => a i j) i
  refine Fin.cases ?_ (fun j => (a j 0).congr fun z hz => ?_) j
  · exact Bound.congr (Bound.zero fun _ _ => Real.sqrt_nonneg _)
      (fun _ _ => by simp [rem, coeff, transv, e])
  · rw [rem, rem, (s.int hz).s_sym.apply]; ring

/-! Hessian -/

omit [BianchiAPI] in
lemma hess_eq (hz : z ∈ s.U) :
    hessian s.K height z = -(height z • schouten s.K z) := by
  change hessian _ yLoc z = _
  rw [(s.int hz).einstein.eq.eq_of_nhds, zero_smul, zero_sub]
  rfl

lemma residual_norm : Bound s.U s.remainder root := by
  refine Bound.pi fun i => Bound.pi fun j =>
    ((s.time.restrict s.incl).neg.mul_left (s.residual i j)).congr fun z hz => ?_
  have d i : grad height z i = ex z * transv z (e i) := Interior.dy z (e i)
  rw [remainder, s.hess_eq hz]
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, d,
    psi, smul_eq_mul, rem, show height z = ex z * z 0 from rfl]
  field_simp [ex_ne z]
  ring

lemma hessian_grad (hz : z ∈ s.U) (v) :
    bil (hessian s.K height z) (gradUp s.K height z) v = 0 := by
  have h := s.int hz
  rw [s.hess_eq hz]
  change bil _ (gradUp _ yLoc z) _ = _
  rw [h.grad, bil_neg, bil_smul, bil_smul_left, bil_comm h.s_sym, h.s_N]
  ring

/-! Connection against the incoming direction -/

def low (z) (i) :=
  pd i (f ∘ s.K) z - f (s.K z) * (e i 1 + s.coeff z * transv z (e i))

omit [BianchiAPI] in
lemma low_bound (i) : Bound s.U (fun z => s.low z i) 1 := by
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Bound.congr (.const _ 0) fun _ hz => by
      simp [low, lapse_eq (s.int hz), e, transv, coeff]
  exact (s.lapse.tang i).value.sub (s.lapse.value.mul_left
    ((Bound.const _ _).add ((s.trace_tang i).mono s.small)))

omit [CurvatureAPI] [BianchiAPI] in
lemma dT (i) : Bound s.U (fun z => D (T s.K) z (e i)) 1 := by
  have d (i) : Bound s.U (pd i (bsh ∘ s.K)) 1 :=
    Fin.cases s.shift.value (fun i => (s.b.tang i).value) i
  exact Bound.congr ((Bound.const _ (e i 0 • L)).add (d i).up)
    fun _ hz => D_T (s.int hz).db _

lemma lowered (i j) :
    Bound s.U (fun z => bil (s.K z) (cov s.K (T s.K) z (e i)) (e j)) 1 := by
  refine (((s.low_bound i).mul_left ((s.transv_bound (e j)).restrict s.incl)).sub
    (s.lapse.value.mul_left ((s.residual i j).mono s.small))).congr fun z hz => ?_
  have h := s.int hz
  rw [h.cov_T, bil_add_left, bil_smul_left, bil_smul_left, h.cov_N, h.bil_N,
    show bil _ (e i) (e j) = _ from bil_single ..]
  simp only [low, rem, Function.comp_apply, transv]
  rw [show D (f ∘ s.K) z (e i) = pd i (f ∘ s.K) z from rfl]
  ring

omit [CurvatureAPI] [BianchiAPI] in
lemma inverse : SingleJet s.U 200 (fun z => (s.K z)⁻¹) 1 :=
  s.k.post s.compact (fun _ h => contDiffAt_id.matrix_inv (s.robust _ h).det)
    (fun _ _ hz => s.closed_safe _ hz.1)

lemma incoming (i) :
    Bound s.U (fun z => christApply s.K z (e i) (T s.K z)) 1 := by
  let v z := cov s.K (T s.K) z (e i)
  have w j : Bound s.U (fun z => (s.K z *ᵥ v z) j) 1 :=
    (s.lowered i j).congr (fun _ hz =>
      (bil_single_left ..).symm.trans (bil_comm (s.int hz).sym ..))
  have c : Bound s.U v 1 := by
    refine Bound.congr (u := fun z => (s.K z)⁻¹ *ᵥ (s.K z *ᵥ v z))
      (.pi fun j => .sum fun k => (s.inverse.value.entry j k).mul_left (w k)) fun z hz => ?_
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (s.int hz).met.det_ne),
      Matrix.one_mulVec]
  exact (c.sub (s.dT i)).congr (fun _ _ => (add_sub_cancel_left ..).symm)

omit [CurvatureAPI] [BianchiAPI] in
lemma symbols : SingleJet s.U 101 (christ s.K) singular := by
  have d i : SingleJet s.U 101 (pd i s.K) singular :=
    Fin.cases (s.normal.lower (by decide))
      (fun i => ((s.k.tang i).lower (by decide)).mono (fun _ => s.one_le)) i
  exact Jet.pi fun i => Jet.pi fun j => Jet.pi fun k =>
    (Jet.const s.pos _).mul_left (Jet.sum fun l =>
      ((s.inverse.entry i l).lower (by decide)).mul_left
      ((((d j).entry k l).add ((d k).entry j l)).sub ((d l).entry j k)))

end Sheet

/-!
# Causal decomposition and pointwise estimates
-/

namespace Sheet
open SmoothBranching.Coord

variable (s : Sheet)

lemma closed_k : Bound s.W s.K 1 :=
  .compact (u := id) s.compact (fun _ => s.closed_safe _) continuousOn_id

lemma closed_b : Bound s.W (bsh ∘ s.K) 1 :=
  .compact (u := bsh) (p := s.K) s.compact (fun _ => s.closed_safe _)
    (fun _ hm => (cd_b (r := 0) contDiffAt_id (s.robust _ hm).screen.det_ne).continuousAt.continuousWithinAt)

lemma safe_inv : Bound s.W (fun z => (f (s.K z))⁻¹) 1 :=
  .compact (u := fun m => (f m)⁻¹) s.compact (fun _ => s.closed_safe _)
    (fun _ hm =>
      ((cd_f (r := 0) contDiffAt_id).inv (s.robust _ hm).lapse.ne').continuousAt.continuousWithinAt)

/-- Family of test vectors on the chart. -/
structure Probe {α : Type} (A : Set α) where
  z : α → V 4
  v : α → V 4
  onW : MapsTo z A s.W
  small : Bound A v 1

lemma coercive : ∃ C > 0, ∀ z ∈ s.W, ∀ v, ‖v‖ * ‖v‖ ≤ C * bil (σ (s.K z)) v v := by
  have d : Continuous (fun x : M × V 2 => bil (σ x.1) x.2 x.2) :=
    .bil (continuous_iff_continuousAt.mpr fun _ =>
      (cd_σ (r := 0) contDiffAt_fst).continuousAt) continuous_snd continuous_snd
  have p : ∀ x ∈ s.safe ×ˢ Metric.sphere 0 1, 0 < bil (σ x.1) x.2 x.2 := by
    rintro ⟨m, v⟩ ⟨hm, hv⟩
    have n : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    simpa [bil] using (s.robust _ hm).screen.dotProduct_mulVec_pos
      (norm_pos_iff.mp (n.symm ▸ one_pos : 0 < ‖v‖))
  obtain ⟨c, r, h⟩ := (s.compact.prod (isCompact_sphere ..)).exists_forall_le' d.continuousOn p
  refine ⟨c⁻¹, inv_pos.mpr r, fun z hz v => ?_⟩
  by_cases hv : v = 0
  · simp [hv, bil]
  have n := norm_pos_iff.mpr hv
  have e := h (s.K z, ‖v‖⁻¹ • v) ⟨s.closed_safe _ hz, mem_sphere_zero_iff_norm.mpr (by
    simp [norm_smul, n.ne'])⟩
  rw [le_inv_mul_iff₀ r]
  rw [bil_smul_left, bil_smul_right, le_inv_mul_iff₀ n, le_inv_mul_iff₀ n] at e
  rarith [e]

namespace Probe
variable {s} {α : Type} {A : Set α} (p : s.Probe A)

def Causal : Prop := ∀ x ∈ A, bil (s.K (p.z x)) (p.v x) (p.v x) ≤ 0

def rate (x) := speed (p.z x) (p.v x)
def halfRate (x) := √(p.rate x)
def a (x) := transv (p.z x) (p.v x)
def side (x) := sp (sp (p.v x)) - p.v x 1 • bsh (s.K (p.z x))

lemma rate_nonneg (x) : 0 ≤ p.rate x := abs_nonneg _

lemma sq : p.halfRate * p.halfRate = p.rate :=
  funext fun _ => Real.mul_self_sqrt (p.rate_nonneg _)

lemma cheap : Bound A p.a 1 :=
  (p.small.app 0).add ((s.closed_y.pull p.onW).mul_left (p.small.app 1))

lemma rate_a : Bound A p.a p.rate :=
  ((s.inv_time.pull p.onW).mul_left (Bound.refl fun _ _ => p.rate_nonneg _)).viaReal
    (fun _ _ => by rw [rate, speed_eq, inv_mul_cancel_left₀ (ex_ne _), a, Real.norm_eq_abs])

lemma cheap_side : Bound A p.side 1 :=
  p.small.sp.sp.sub ((p.small.app 1).smul_left (s.closed_b.pull p.onW))

lemma quad (x) (hx : x ∈ A) :
    bil (s.K (p.z x)) (p.v x) (p.v x) =
      2 * f (s.K (p.z x)) * p.v x 1 * p.a x +
        bil (σ (s.K (p.z x))) (p.side x) (p.side x) := by
  rw [(s.closed_shape _ (p.onW hx)).bil_eq, form, a, side, transv]
  ring

lemma side_half (h : p.Causal) : Bound A p.side p.halfRate := by
  obtain ⟨C, c, r⟩ := s.coercive
  refine Bound.root (((Bound.const _ C).mul_left ((((Bound.const _ (2 : ℝ)).mul_left
    ((s.closed_k.pull p.onW).entry 0 1)).mul_left (p.small.app 1)).mul_left p.rate_a).neg).through
    (fun _ _ => mul_self_nonneg _) (fun x hx => (r _ (p.onW hx) _).trans
      (mul_le_mul_of_nonneg_left ?_ c.le)))
  rw [le_neg_iff_add_nonpos_left]
  exact (p.quad x hx).symm.trans_le (h x hx)

/-! Truncate the incoming component, leaving vector of size O(√speed). -/

def cut (x) := p.v x - p.v x 1 • T s.K (p.z x)

lemma cut_eq (x) :
    p.cut x = p.a x • e 0 + up (p.side x) := by
  funext i
  simp only [cut, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (Fin.cases ?_ (fun j => ?_)) i
  · change _ - _ * -p.z x 0 = _
    simp [a, transv, e, up0, mul_comm]
  · change _ - _ * 1 = _
    simp [e, up1]
  · simp [e]
    rfl

lemma cut_cheap : Bound A p.cut 1 :=
  ((p.cheap.smul_right (.const _ (e 0))).add p.cheap_side.up).congr fun _ _ => p.cut_eq _

lemma cut_half (h : p.Causal) : Bound A p.cut p.halfRate :=
  (((p.rate_a.norm.mul_right p.cheap.norm).root.smul_right
    (.const _ (e 0))).add (p.side_half h).up).congr fun _ _ => p.cut_eq _

def charge (x) := 1 + p.rate x / √(height (p.z x))

lemma charge_low : ∀ x ∈ A, (1 : α → ℝ) x ≤ p.charge x :=
  fun x _ => le_add_of_nonneg_right (div_nonneg (p.rate_nonneg x) (Real.sqrt_nonneg _))

lemma charge_high :
    ∀ x ∈ A, (√(height (p.z x)))⁻¹ * p.rate x ≤ p.charge x :=
  fun _ _ => by rw [charge, mul_comm, ← div_eq_mul_inv]; exact le_add_of_nonneg_left zero_le_one

variable [CurvatureAPI] [BianchiAPI]

variable (g : MapsTo p.z A s.U)
include g

lemma along {u} (b : Bound A u 1) :
    Bound A (fun x => christApply s.K (p.z x) (u x) (T s.K (p.z x))) 1 := by
  refine Bound.pi fun i => Bound.congr (Bound.sum fun j => (b.app j).mul_left
    (((s.incoming j).pull g).app i)) fun x _ => ?_
  simp only [christApply, e, Pi.single_apply]
  congr 1; funext j
  simp [Finset.mul_sum, mul_assoc, mul_comm]

lemma christ_grad :
    Bound A (fun x => christApply s.K (p.z x) (gradUp s.K height (p.z x)) (p.v x)) 1 := by
  refine ((s.time.pull p.onW).smul_left ((s.safe_inv.pull p.onW).smul_left
    (p.along g p.small))).congr fun x hx => ?_
  have h := s.int (g hx)
  change christApply _ _ (gradUp _ yLoc _) _ = _
  rw [christ_comm h.m1, h.grad, Sys.N, NF, christApply_smul_right, christApply_smul_right]
  rfl

lemma causal_christ (h : p.Causal) :
    Bound A (fun x => christApply s.K (p.z x) (p.v x) (p.v x)) p.charge := by
  have a : Bound A (fun x => christApply s.K (p.z x) (p.cut x) (p.cut x)) p.charge := by
    have b := (s.symbols.value.trans s.to_high).pull g
    have c := p.cut_half h
    refine Bound.pi fun i => Bound.mono (Bound.sum fun j => Bound.sum fun k =>
      ((((b.app i).app j).app k).mul (c.app j)).mul (c.app k)) ?_
    rw [mul_assoc, p.sq]
    exact p.charge_high
  have cross := ((p.small.app 1).smul_left (p.along g p.cut_cheap)).add
    ((p.small.app 1).smul_left (p.along g p.small))
  refine (a.add (cross.mono p.charge_low)).congr fun x hx => ?_
  nth_rw 2 [cut]
  rw [christApply_sub_right, christApply_smul_right, ← add_assoc, sub_add_cancel,
    cut, christApply_sub_left, christApply_smul_left, christ_comm (s.int (g hx)).m1 (T _ _),
    sub_add_cancel]

lemma truncate {x} (hx : x ∈ A) :
    bil (hessian s.K height (p.z x)) (p.v x) (p.v x) =
      bil (s.remainder (p.z x)) (p.cut x) (p.cut x) +
      s.psi (p.z x) * (p.rate x * p.rate x) := by
  have h := s.int (g hx)
  have d : grad height (p.z x) ⬝ᵥ p.cut x = D yLoc (p.z x) (p.v x) := by
    have a : grad height (p.z x) ⬝ᵥ p.cut x = D yLoc (p.z x) (p.cut x) := by
      rw [dotProduct_comm, D_sum]
      rfl
    rw [a, Interior.dy, Interior.dy, cut, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, show T _ _ 0 = -(p.z x 0) from rfl, show T _ _ 1 = 1 from rfl]
    ring
  rw [remainder, sub_eq_add_neg, bil_add, bil_neg, bil_smul, bil_vecMulVec, d,
    rate, speed, abs_mul_abs_self]
  change _ = _ + -_ + s.psi _ * (D yLoc _ _ * D yLoc _ _)
  rw [neg_add_cancel_right, s.hess_eq (g hx), bil_neg, bil_neg, bil_smul, bil_smul]
  have a v : bil (schouten s.K (p.z x)) v (p.cut x) =
      bil (schouten s.K (p.z x)) v (p.v x) := by
    rw [cut, bil_sub_right, h.t_eq, bil_smul_right, bil_smul_right, h.s_N]
    ring
  rw [a, bil_comm h.s_sym (p.cut x), a]

lemma causal_hessian (h : p.Causal) :
    Bound A (fun x => bil (hessian s.K height (p.z x)) (p.v x) (p.v x))
      (p.rate * p.charge) := by
  have v := p.cut_half h
  have a := ((s.residual_norm.mono s.small).pull g).bil v v
  have r : Bound A p.rate p.rate := .refl fun _ _ => p.rate_nonneg _
  have b := ((s.singularity.trans s.to_high).pull g).mul (r.mul r)
  rw [p.sq] at a
  refine ((a.mono ?_).add (b.mono ?_)).congr fun _ => p.truncate g
  · intro x hx
    rw [Pi.mul_apply, Pi.mul_apply, mul_comm (p.rate x)]
    exact mul_le_mul_of_nonneg_right (p.charge_low x hx) (p.rate_nonneg _)
  · intro x hx
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (p.charge_high x hx) (p.rate_nonneg _)

end Probe

/-! Pack into the chart API -/

lemma eventually_small {α E : Type} [NormedAddCommGroup E] {A : Set α} {u : α → E}
    (h : Bound A u 1) : ∀ᶠ C in atTop, ∀ x ∈ A, ‖u x‖ ≤ C := by
  simpa using h.eventually

def trials : Set (V 4 × V 4) := {x | x.1 ∈ s.U ∧ ‖x.2‖ ≤ 1}

def rays := {x ∈ s.trials | bil (s.K x.1) x.2 x.2 ≤ 0}

def sample {A} (h : A ⊆ s.trials) : s.Probe A :=
  ⟨Prod.fst, Prod.snd, fun _ hx => s.incl (h hx).1, .of_const fun _ hx => (h hx).2⟩

lemma point [CurvatureAPI] [BianchiAPI] :
    ∀ᶠ C in atTop, ∀ z ∈ s.U, PointEst s.K C z := by
  let q := s.sample (A := s.rays) (fun _ => And.left)
  have g : MapsTo q.z s.rays s.U := fun _ hx => hx.1.1
  have h : q.Causal := fun _ hx => hx.2
  filter_upwards [
    eventually_small s.k.single,
    eventually_small (s.scale s.normal.single),
    eventually_small s.shift.single,
    eventually_small (s.scale s.singularity.norm),
    (s.residual_norm.trans s.to_height).eventually,
    eventually_small (s.scale s.symbols.single),
    eventually_small ((s.sample le_rfl).christ_grad (fun _ => And.left)),
    (q.causal_christ g h).eventually,
    (q.causal_hessian g h).eventually
  ] with C k n b a r c d m w z hz
  exact {
    metric := (le_abs_self _).trans (k _ hz)
    normal := (le_abs_self _).trans (n _ hz)
    shift := (le_abs_self _).trans (b _ hz)
    hessian_grad := s.hessian_grad hz
    hessian := ⟨s.psi z, (le_abs_self _).trans (a _ hz), r _ hz⟩
    christ := (le_abs_self _).trans (c _ hz)
    christ_grad := fun v hv => d (z, v) ⟨hz, hv⟩
    causal := fun v hv ht => ⟨m (z, v) ⟨⟨hz, hv⟩, ht⟩,
      (w (z, v) ⟨⟨hz, hv⟩, ht⟩).trans_eq (mul_assoc ..).symm⟩
  }

end Sheet

/-!
# Holder estimates by square-root reparametrization
-/

section

open Metric

variable {z : V 4} {G l r : ℝ}

def slide (d : ℝ) : V 4 := Pi.single 0 d

lemma inward (hz : z ∈ window G l r) :
    Tendsto (fun d => z + slide d) (𝓝[>] 0) (𝓝[inside G l r] z) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have c : Continuous slide := (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0).continuous
    simpa [slide] using (tendsto_const_nhds (x := z)).add ((c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hz.1.2)] with d hd
  have p : 0 < (z + slide d) 0 := by
    simpa [slide] using add_pos_of_nonneg_of_pos hz.1.1 hd.1
  refine ⟨⟨⟨p.le, ?_⟩, ?_, ?_⟩, p⟩
  · simpa [slide, add_comm] using lt_sub_iff_add_lt.mp hd.2
  · simpa [slide] using hz.2.1
  · have e : sp (z + slide d) = sp z := by ext; simp [sp, slide]
    rw [e]
    exact hz.2.2

lemma window_dense (hz : z ∈ window G l r) :
    z ∈ closure (inside G l r) :=
  mem_closure_iff_nhdsWithin_neBot.mpr (inward hz).neBot

lemma convex : Convex ℝ (inside G l r) := by
  intro z hz y hy a b p q h
  have d : a • z 0 + b • y 0 ∈ Ioo 0 G :=
    convex_Ioo _ _ (show z 0 ∈ Ioo 0 G from ⟨hz.2, hz.1.1.2⟩) ⟨hy.2, hy.1.1.2⟩ p q h
  exact ⟨⟨⟨d.1.le, d.2⟩, convex_Icc _ _ hz.1.2.1 hy.1.2.1 p q h,
    mem_ball_zero_iff.mp (convex_ball _ _ (mem_ball_zero_iff.mpr hz.1.2.2)
      (mem_ball_zero_iff.mpr hy.1.2.2) p q h)⟩, d.1⟩

lemma lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : V 4 → E}
    (c : ContinuousOn u (window G l r))
    (d : ∀ z ∈ inside G l r, DifferentiableAt ℝ u z)
    (b : ∀ i, Bound (inside G l r) (pd i u) 1) :
    ∃ C > 0, ∀ z ∈ window G l r, ∀ y ∈ window G l r, ‖u z - u y‖ ≤ C * ‖z - y‖ := by
  obtain ⟨C, p, h⟩ := (Bound.sum fun i => (b i).norm).viaReal
    (u := fderiv ℝ u) (fun _ _ => norm_fderiv_le_sum_pd ..)
  simp only [Pi.one_apply, mul_one] at h
  refine ⟨C, p, fun z hz y hy => ?_⟩
  have e (w) (hw : w ∈ window G l r) :=
    ((c w hw).mono (show inside G l r ⊆ _ from fun _ => And.left)).tendsto.comp (inward hw)
  refine le_of_tendsto (((e z hz).sub (e y hy)).norm) ?_
  filter_upwards [(inward hz).eventually self_mem_nhdsWithin,
    (inward hy).eventually self_mem_nhdsWithin] with t a b
  simpa using convex.norm_image_sub_le_of_norm_fderiv_le d h b a

namespace Sheet
variable (s : Sheet)

lemma shift_lip :
    ∃ C > 0, ∀ z ∈ s.W, ∀ y ∈ s.W, ‖bsh (s.K z) - bsh (s.K y)‖ ≤ C * ‖z - y‖ := by
  refine lip (u := bsh ∘ s.K) ?_ (fun _ hz => (s.b.cd () hz).differentiableAt (by decide))
    (fun i => Fin.cases s.shift.value (fun j => (s.b.tang j).value) i)
  exact ContinuousOn.comp (t := s.safe) (fun _ hm =>
    (cd_b (r := 0) contDiffAt_id (s.robust _ hm).screen.det_ne).continuousAt.continuousWithinAt)
    s.continuous (fun _ => s.closed_safe _)

def square (z : V 4) := tx (z 0 * z 0) (sp z)

lemma diff : DifferentiableAt ℝ square z :=
  ((diff_proj 0).mul (diff_proj 0)).tx (contDiff_sp.contDiffAt.differentiableAt one_ne_zero)

lemma square_maps : MapsTo square (window √s.G s.l s.r) s.W :=
  fun _ hz => ⟨⟨mul_self_nonneg _, ((sq _).symm.trans_lt ((Real.lt_sqrt hz.1.1).mp hz.1.2))⟩, hz.2⟩

lemma square_inside : MapsTo square (inside √s.G s.l s.r) s.U :=
  fun _ hz => ⟨s.square_maps hz.1, mul_pos hz.2 hz.2⟩

lemma square_pd (i) :
    pd i square z = (if i = 0 then 2 * z 0 else 1) • Pi.single i 1 := by
  unfold square
  rw [pd_tx ((diff_proj 0).fun_mul (diff_proj 0))
    (contDiff_sp.contDiffAt.differentiableAt one_ne_zero),
    pd_fun_mul (diff_proj 0) (diff_proj 0), pd_proj, pd_sp]
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · by_cases h : i = 0 <;> simp [h, eq_comm, two_mul]
  · by_cases h : i = 0 <;> simp [h, sp]

lemma pd_eq (h : z ∈ inside √s.G s.l s.r) (i) :
    pd i (s.K ∘ square) z = (if i = 0 then 2 * z 0 else 1) • pd i s.K (square z) := by
  rw [pd_comp ((s.k.cd () (s.square_inside h)).differentiableAt (by decide)) diff, square_pd, map_smul]
  rfl

lemma square_bound (i) : Bound (inside √s.G s.l s.r) (pd i (s.K ∘ square)) 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · have a := s.normal.value.pull s.square_inside
    have b : Bound (inside √s.G s.l s.r) (fun z => z 0) (fun z => z 0) :=
      .refl fun _ hz => hz.2.le
    refine (((Bound.const _ 2).mul_left b).smul a).mono ?_ |>.congr ?_
    · intro z hz
      change z 0 * (√(z 0 * z 0))⁻¹ ≤ 1
      rw [Real.sqrt_mul_self hz.2.le]
      exact mul_inv_le_one
    · exact fun _ hz => by simp [s.pd_eq hz]
  · exact ((s.k.tang j).value.pull s.square_inside).congr fun _ hz => by simp [s.pd_eq hz]

def half (z : V 4) := tx √(z 0) (sp z)

lemma half_lip :
    ∃ C > 0, ∀ z ∈ s.W, ∀ y ∈ s.W, ‖s.K z - s.K y‖ ≤ C * ‖half z - half y‖ := by
  obtain ⟨C, p, h⟩ := lip (s.continuous.comp
    (fun _ _ => diff.continuousAt.continuousWithinAt) s.square_maps)
    (fun _ hz => ((s.k.cd () (s.square_inside hz)).differentiableAt (by decide)).comp _ diff)
    s.square_bound
  have g : MapsTo half s.W (window √s.G s.l s.r) :=
    fun _ hz => ⟨⟨Real.sqrt_nonneg _, Real.sqrt_lt_sqrt hz.1.1 hz.1.2⟩, hz.2⟩
  have e (z) (hz : z ∈ s.W) : square (half z) = z := by
    simp [square, half, Real.mul_self_sqrt hz.1.1]
  exact ⟨C, p, fun z hz y hy => by
    simpa only [Function.comp_apply, e _ hz, e _ hy] using h _ (g hz) _ (g hy)⟩

end Sheet

end

/-!
# Displacement estimate; chart assembly
-/

namespace Sheet

structure Trial where
  z : V 4
  y : V 4
  v : V 4
  w : V 4
  d : ℝ

variable (s : Sheet)
open Trial

structure Valid (x : Trial) : Prop where
  left : x.z ∈ s.W
  right : x.y ∈ s.W
  unit : x.d ∈ Ioc 0 1
  small : ‖x.v‖ ≤ 1
  near : ‖x.y - x.z‖ ≤ x.d
  close : ‖x.w - x.v‖ ≤ x.d
  causal : bil (s.K x.z) x.v x.v ≤ 0

def pairs : Set Trial := {x | s.Valid x}

lemma near : Bound s.pairs (fun x => x.y - x.z) d := .of_le fun _ hx => hx.near
lemma close : Bound s.pairs (fun x => x.w - x.v) d := .of_le fun _ hx => hx.close

def left : s.Probe s.pairs := ⟨z, v, fun _ hx => hx.left, .of_const fun _ hx => hx.small⟩

def right : s.Probe s.pairs := ⟨Trial.y, w, fun _ hx => hx.right,
  ((s.close.mono (r := 1) (fun _ hx => hx.unit.2)).add s.left.small).congr
    fun _ _ => (sub_add_cancel ..).symm⟩

def h (x : Trial) := √(height x.z + x.d)
def gap (x : Trial) := x.d / h x
def costMove (x : Trial) := x.d * (1 + speed x.z x.v / h x)

variable {x : Trial}

lemma hpos (hx : x ∈ s.pairs) : 0 < h x :=
  Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (mul_nonneg (Real.exp_pos _).le hx.left.1.1) hx.unit.1)

lemma move_low : ∀ x ∈ s.pairs, d x ≤ costMove x :=
  fun _ hx => le_mul_of_one_le_right hx.unit.1.le
    (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) (s.hpos hx).le))

lemma move_high : ∀ x ∈ s.pairs, (gap * s.left.rate) x ≤ costMove x := by
  intro x hx
  change x.d / h x * speed x.z x.v ≤ _
  rw [costMove, mul_add, mul_one, div_mul_eq_mul_div, mul_div_assoc]
  exact le_add_of_nonneg_left hx.unit.1.le

lemma gap_small : ∀ x ∈ s.pairs, gap x ≤ √x.d := by
  intro x hx
  rw [gap, div_le_iff₀ (s.hpos hx)]
  exact (Real.mul_self_sqrt hx.unit.1.le).symm.trans_le
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le hx.left.1.1))) (Real.sqrt_nonneg _))

lemma gap_large : Bound s.pairs d gap := by
  refine ⟨√(Real.exp s.r + 1), by positivity, fun x hx => ?_⟩
  rw [Real.norm_of_nonneg hx.unit.1.le, gap, ← mul_div_assoc, le_div_iff₀ (s.hpos hx), mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add
    ((mul_le_of_le_one_right (Real.exp_pos _).le
      (hx.left.1.2.le.trans s.gate.2)).trans (Real.exp_le_exp.mpr hx.left.2.1.2))
    hx.unit.2)) hx.unit.1.le

lemma scalar {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) (hc : |a ^ 2 - b ^ 2| ≤ c) :
    |a - b| * √(e * b ^ 2 + c) ≤ √(e + 1) * c := by
  have r : |a - b| * (a + b) ≤ c := by
    rw [← abs_of_nonneg (add_nonneg ha hb), ← abs_mul]
    exact (show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring) ▸ hc
  have p : 0 ≤ c := (abs_nonneg _).trans hc
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity : 0 ≤ e + 1)]
  have d : |a - b| * b ≤ c := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left ha) (abs_nonneg _)).trans r
  have g : |a - b| * |a - b| ≤ c := (mul_le_mul_of_nonneg_left
    (by rw [abs_le]; constructor <;> rarith [ha, hb]) (abs_nonneg _)).trans r
  rarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d 2) he,
    mul_le_mul_of_nonneg_right g p]

lemma half_delta : Bound s.pairs (fun x => half x.y - half x.z) gap := by
  refine Bound.pi fun i => Fin.cases ?_ (fun j =>
    (s.near.app j.succ).trans s.gap_large) i
  refine ⟨√(Real.exp s.r + 1), by positivity, fun x hx => ?_⟩
  change |√(x.y 0) - √(x.z 0)| ≤ _
  rw [gap, ← mul_div_assoc, le_div_iff₀ (s.hpos hx)]
  have a : |√(x.y 0) ^ 2 - √(x.z 0) ^ 2| ≤ x.d := by
    rw [Real.sq_sqrt hx.left.1.1, Real.sq_sqrt hx.right.1.1]
    exact (norm_le_pi_norm (x.y - x.z) 0).trans hx.near
  have b := scalar (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.exp_pos (x.z 1)).le a
  rw [Real.sq_sqrt hx.left.1.1] at b
  exact b.trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (by gcongr; exact hx.left.2.1.2)) hx.unit.1.le)

lemma delta : Bound s.pairs (fun x => s.K x.y - s.K x.z) gap := by
  obtain ⟨C, _, g⟩ := s.half_lip
  exact Bound.viaReal ((Bound.const _ C).mul_left s.half_delta.norm)
    fun _ hx => g _ hx.right _ hx.left

lemma bit : Bound s.pairs (fun x => bsh (s.K x.y) - bsh (s.K x.z)) d := by
  obtain ⟨C, _, g⟩ := s.shift_lip
  exact Bound.viaReal ((Bound.const _ C).mul_left s.near.norm) fun _ hx => g _ hx.right _ hx.left

lemma change_a : Bound s.pairs (fun x => s.right.a x - s.left.a x) d := by
  refine ((s.close.app 0).add (((s.near.app 0).mul_right (s.right.small.app 1)).add
    ((s.closed_y.pull s.left.onW).mul_left (s.close.app 1)))).congr fun x _ => ?_
  simp only [Probe.a, left, right, transv, Pi.sub_apply]
  ring

lemma change_side : Bound s.pairs (fun x => s.right.side x - s.left.side x) d := by
  refine (s.close.sp.sp.sub (((s.close.app 1).smul_right (s.closed_b.pull s.right.onW)).add
    ((s.left.small.app 1).smul_left s.bit))).congr fun x _ => ?_
  simp only [Probe.side, left, right, Pi.sub_apply, Function.comp_apply, smul_sub, sub_smul,
    show sp (sp (x.w - x.v)) = sp (sp x.w) - sp (sp x.v) from rfl]
  abel

def longitudinal (p : s.Probe s.pairs) (x) :=
  2 * f (s.K (p.z x)) * p.v x 1 * p.a x

def lateral (p : s.Probe s.pairs) (x) :=
  bil (σ (s.K (p.z x))) (p.side x) (p.side x)

lemma long_move :
    Bound s.pairs (fun x => s.longitudinal s.right x - s.longitudinal s.left x) costMove := by
  have a := (((s.left.small.app 1).mul_left s.change_a).add
    ((s.close.app 1).mul_right s.right.cheap))
  have b := (((s.closed_k.pull s.right.onW).entry 0 1).mul_left a).mono s.move_low
  have c := ((s.delta.entry 0 1).mul ((s.left.small.app 1).mul_left s.left.rate_a)).mono s.move_high
  refine ((Bound.const _ (2 : ℝ)).mul_left (b.add c)).congr fun x _ => ?_
  simp only [longitudinal, left, right, Pi.sub_apply, Matrix.sub_apply, f]
  ring

lemma side_move : Bound s.pairs (fun x => s.lateral s.right x - s.lateral s.left x) costMove := by
  have a : Bound s.pairs (fun x => σ (s.K (s.right.z x))) 1 :=
    .pi fun i => .pi fun j => (s.closed_k.pull s.right.onW).entry (ang i) (ang j)
  have b : Bound s.pairs (fun x => σ (s.K (s.right.z x)) - σ (s.K (s.left.z x))) gap :=
    .pi fun i => .pi fun j => s.delta.entry (ang i) (ang j)
  have v := s.left.side_half (fun _ hx => hx.causal)
  have c := b.bil v v
  rw [s.left.sq] at c
  have e := a.bil s.change_side s.right.cheap_side
  have f' := a.bil s.left.cheap_side s.change_side
  simp only [mul_one, one_mul] at e f'
  refine (((e.add f').mono s.move_low).add (c.mono s.move_high)).congr fun x _ => ?_
  rw [bil_sub_left, bil_sub_right, sub_eq_add_neg (σ _) _, bil_add, bil_neg]
  unfold lateral
  ring

lemma move : Bound s.pairs (fun x => bil (s.K x.y) x.w x.w - bil (s.K x.z) x.v x.v) costMove := by
  refine (s.long_move.add s.side_move).congr fun x hx => ?_
  exact (congrArg₂ (· - ·) (s.right.quad x hx) (s.left.quad x hx)).trans (add_sub_add_comm ..)

lemma holder : ∀ᶠ C in atTop, ∀ z ∈ s.W, ∀ y ∈ s.W,
    ‖s.K z - s.K y‖ ≤ C * √‖z - y‖ := by
  obtain ⟨D, pos, b⟩ := s.closed_k
  simp only [Pi.one_apply, mul_one] at b
  filter_upwards [(s.delta.mono s.gap_small).eventually, eventually_ge_atTop (D + D)]
    with C g c z hz y hy
  obtain rfl | ne := eq_or_ne z y
  · simp
  rcases le_total ‖z - y‖ 1 with u | u
  · have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    exact g ⟨y, z, 0, 0, ‖z - y‖⟩ ⟨hy, hz, ⟨p, u⟩, by simp, le_rfl, by simp, by simp [bil]⟩
  · exact (norm_sub_le ..).trans ((add_le_add (b _ hz) (b _ hy)).trans
      (c.trans (le_mul_of_one_le_right ((add_pos pos pos).trans_le c).le (Real.one_le_sqrt.mpr u))))

lemma estimates [CurvatureAPI] [BianchiAPI] : ∃ C, ChartEst s.K s.W C := by
  obtain ⟨C, p, b, m⟩ := (s.point.and (s.holder.and s.move.eventually)).exists
  refine ⟨C, s.closed_shape, b, fun _ hz h => p _ ⟨hz, h⟩, s.normal_l2, ?_⟩
  intro z hz y hy v w a c d hd e f
  rw [norm_sub_rev] at e f
  rw [mul_assoc]
  exact m ⟨z, y, v, w, d⟩ ⟨hz, hy, hd, a, f, e, c⟩

end Sheet

/-- Optical estimates on a closed-face window in a scene. -/
public lemma Scene.chart [CurvatureAPI] [BianchiAPI] {I : Type} (s : Scene I) (i : I)
    (l r : ℝ) (h : r < s.top)
    (c : ContinuousOn (s.K i) (window s.G l r))
    (d : ∀ z ∈ window s.G l r, Shape (s.K i z) (z 0)) :
    ∃ C, ChartEst (s.K i) (window s.G l r) C := by
  have e : inside s.G l r ⊆ s.dom .sharp :=
    fun _ hz => ⟨⟨hz.2, hz.1.1.2.le⟩, hz.1.2.1.2.trans_lt h, hz.1.2.2⟩
  have f := e.trans s.sub
  have safe z (hz : z ∈ window s.G l r) : s.K i z ∈ s.safe := by
    have g := (c z hz).mono (show inside s.G l r ⊆ _ from fun _ => And.left)
    have := mem_closure_iff_nhdsWithin_neBot.mp (window_dense hz)
    refine s.compact.isClosed.mem_of_tendsto g ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using s.safeK i x (f hx)
  exact Sheet.estimates
    ⟨s.K i, s.G, l, r, s.A i, s.gate, s.safe, s.compact, s.robust, c, safe, d,
      fun hz => s.interior i (f hz),
      ((s.base.left.eval i).restrict f).lower (by decide),
      ((s.twist.left.eval i).restrict f).lower (by decide),
      ((s.normal.actual.eval i).restrict e).lower (by decide),
      (s.screen.left.eval i).value.restrict f,
      fun a => ((s.sy a).actual.eval i).value.restrict e,
      (s.kap.actual.eval i).value.restrict e⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.NullInfinity.Strip
