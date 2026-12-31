module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Bank.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim.Law
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Optic.RimJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.BudgetOps
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Gauge fiber calculus

The smooth map `effect`: both the nonlinear lifted constraint
and its linear version as functions of the base data and rows in jet space.
Prove the identity behind the incremental launch condition:

* the pure-wave case is exactly linear in the fast part (`constraint_wave`);
* in general, linearize at zero row. The result (`response`) is the raw
  linearized gauge with command, plus just the Lorenz contraction applied
  to the angle derivative of the wave. We use that the push through the
  nonlinear decoder has derivative identity on whole jets.

Also, jet bounds on the halo where we build graded expansions (`Gentle.effect_sj`);
we need not assume all inputs are limited on lower-level budgets.
`play_mount` gives convenient realization with linear increments in jet data;
we'll apply smooth expansion / grid interpolation in this form.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg Filter Matrix Stab.Laser WJ
open Render (rj1)
open scoped ContDiff Topology Matrix.Norms.Elementwise
open Ultra

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {B : Budget} {z : Hy (E × F)} {x y : Hy E} {a : Hy ℝ}

lemma bfst (h : ‖z‖ ≲[B] a) : ‖z.1‖ ≲[B] a :=
  .norm_of_le (.of_forall (norm_fst_le _)) h

lemma bsnd (h : ‖z‖ ≲[B] a) : ‖z.2‖ ≲[B] a :=
  .norm_of_le (.of_forall (norm_snd_le _)) h

lemma sfst (h : ‖z‖ ≺[B] a) : ‖z.1‖ ≺[B] a :=
  (bfst .rfl).trans_strict h

lemma ssnd (h : ‖z‖ ≺[B] a) : ‖z.2‖ ≺[B] a :=
  (bsnd .rfl).trans_strict h

lemma bpair {y : Hy F} (h : ‖x‖ ≲[B] a) (g : ‖y‖ ≲[B] a) : ‖(x, y)‖ ≲[B] a :=
  .norm_of_le (.of_forall (max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _)))) (h.add g)

lemma bshift (h : ‖x - y‖ ≲[B] a) (g : ‖y‖ ≲[B] a) : ‖x‖ ≲[B] a :=
  .trans (.norm_ev_eq (.of_forall (sub_add_cancel ..).symm)) (h.norm_add g)

end

open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4
local notation "G" => Ten ℝ

namespace Fiber
open scoped Ultra.Grow

abbrev Stack := Base × Front × Front

-- Specialized shortcuts for instance search on our larger products.

namespace Quick

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup Base := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ Base := inferInstance
scoped instance (priority := 1002) : FiniteDimensional ℝ Base := inferInstance

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup Front := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ Front := inferInstance
scoped instance (priority := 1002) : FiniteDimensional ℝ Front := inferInstance

@[reducible] scoped instance (priority := 1002) : NormedAddCommGroup Stack := inferInstance
@[reducible] scoped instance (priority := 1002) : NormedSpace ℝ Stack := inferInstance
set_option synthInstance.maxSize 512 in
scoped instance (priority := 1002) : FiniteDimensional ℝ Stack := inferInstance

end Quick

open scoped Quick

/-! ## Around the decoder's zero section -/

local notation "Dec" => Function.uncurry Bank.decode

section

variable [Bank.API]

lemma decode_da (c : Bank.Cell) (u : G) : DifferentiableAt ℝ Dec (c, u) :=
  Bank.decode_cd.contDiffAt.differentiableAt (by decide)

lemma Ddecode_vert (c : Bank.Cell) (u v : G) :
    fderiv ℝ Dec (c, u) (0, v) = Bank.gradDecode c u *ᵥ v := by
  have hi : HasFDerivAt (fun u : G => (c, u)) (ContinuousLinearMap.inr ℝ _ _) u :=
    (hasFDerivAt_const ..).prodMk (hasFDerivAt_id ..)
  have e := (decode_da c u).hasFDerivAt.comp u hi
  unfold Bank.gradDecode
  rw [samples_mulVec _ (map_add _) (map_smul _)]
  exact DFunLike.congr_fun e.fderiv.symm v

lemma Ddecode_zero (c a : Bank.Cell) (v : G) :
    fderiv ℝ Dec (c, 0) (a, v) = a.1 + v := by
  have hi : HasFDerivAt (fun c : Bank.Cell => (c, (0 : G))) (ContinuousLinearMap.inl ℝ _ _) c :=
    (hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..)
  rw [show (a, v) = (a, 0) + (0, v) by simp, map_add, Ddecode_vert, Bank.gradDecode_zero, one_mulVec]
  have e := (decode_da c 0).hasFDerivAt.comp c hi
  have eq : Dec ∘ (fun c => (c, 0)) = Prod.fst := funext Bank.decode_zero
  rw [eq] at e
  exact congrArg (· + v) (DFunLike.congr_fun (e.unique hasFDerivAt_fst) a)

lemma Ddecode_cd : ContDiff ℝ ∞ (fderiv ℝ Dec) :=
  Bank.decode_cd.fderiv_right le_rfl

lemma Ddecode_da (c : Bank.Cell) (u : G) :
    DifferentiableAt ℝ (fderiv ℝ Dec) (c, u) :=
  Ddecode_cd.contDiffAt.differentiableAt (by decide)

/-- Mixed Hessian vanishes since the vertical derivative is constant on the zero section. -/
lemma mixed (c a : Bank.Cell) (v : G) :
    fderiv ℝ (fderiv ℝ Dec) (c, 0) (0, v) (a, 0) = 0 := by
  rw [Bank.decode_cd.contDiffAt.isSymmSndFDerivAt (by simp) (0, v) (a, 0)]
  have hi : HasFDerivAt (fun c : Bank.Cell => (c, (0 : G))) (ContinuousLinearMap.inl ℝ _ _) c :=
    (hasFDerivAt_id ..).prodMk (hasFDerivAt_const ..)
  have e := (Ddecode_da c 0).hasFDerivAt.comp c hi
  have eq : fderiv ℝ Dec ∘ (fun c => (c, 0)) = fun _ => fderiv ℝ Dec (c, 0) := by
    refine funext fun b => DFunLike.ext _ _ fun ⟨_, _⟩ => ?_
    rw [Function.comp_apply, Ddecode_zero, Ddecode_zero]
  rw [eq] at e
  exact DFunLike.congr_fun (DFunLike.congr_fun (e.unique (hasFDerivAt_const ..)) a) (0, v)

lemma push_line (c : Jet1 Bank.Cell) (h : Jet1 G) :
    HasDerivAt (fun t : ℝ => push c (t • h)) h 0 := by
  have hi (b : Bank.Cell) (v : G) :
      HasDerivAt (fun t : ℝ => (b, t • v)) (0, v) 0 :=
    (hasDerivAt_const ..).prodMk (((hasDerivAt_id _).smul_const v).congr_deriv (one_smul _ _))
  unfold push
  refine HasDerivAt.prodMk (f₁' := h.1) (f₂' := h.2) ?_ (hasDerivAt_pi.mpr fun i => ?_)
  · refine ((decode_da ..).hasFDerivAt.comp_hasDerivAt _ (hi c.1 h.1)).congr_deriv ?_
    rw [zero_smul, Ddecode_zero]
    exact zero_add _
  · refine (((Ddecode_da ..).hasFDerivAt.comp_hasDerivAt _ (hi c.1 h.1)).clm_apply
      (hi (c.2 i) (h.2 i))).congr_deriv ?_
    rw [Function.comp_apply, zero_smul, zero_smul, mixed, zero_add, Ddecode_zero]
    exact zero_add _

end

def raw (c : Jet1 Bank.Cell) : Jet1 G :=
  (c.1.1, fun i => (c.2 i).1)

lemma push_principal [Bank.API] (c : Jet1 Bank.Cell) (k : Fin 4 → G) :
    push c (0, k) = (c.1.1, (raw c).2 + k) :=
  Prod.ext (Bank.decode_zero _) (funext fun _ => Ddecode_zero ..)

lemma push_zero [Bank.API] (c : Jet1 Bank.Cell) : push c 0 = raw c :=
  (push_principal c 0).trans (Prod.ext rfl (add_zero _))

/-! ## Pure wave and the Lorenz contraction -/

def wave (w : Jet1 G) (v : G) : Front := (0, w, v, 0)

lemma jet_wave (ξ : X4) (w : Jet1 G) (v : G) :
    jet ξ (wave w v) = (0, fun i => ξ i • v) := by
  change 0 + (0 : ℝ) • w + (0, fun i => (ξ i + 0) • v) = _
  simp only [zero_smul, zero_add, add_zero]

lemma principal {g : G} (h : (mat g).det ≠ 0) (k : Fin 4 → G) (d ξ : X4) (v : G) :
    House.gaugeFiber d (g, k + fun i => ξ i • v) - House.gaugeFiber d (g, k) =
      lorenz g ξ *ᵥ v := by
  simp only [House.gaugeFiber, PDE.Ein.gauge]
  rw [add_sub_add_right_eq_sub, Reduced.gaugePrincipal_eq_sum h, Reduced.gaugePrincipal_eq_sum h]
  simp only [Pi.add_apply, mulVec_add, Finset.sum_add_distrib, add_sub_cancel_left, mulVec_smul]
  simp only [lorenz_mulVec, ← mulVec_smul, ← Pi.single_smul, smul_eq_mul, mul_one,
    ← mulVec_sum, Finset.univ_sum_single]

/-- Even at finite wave amplitude, if it only enters through the phase
derivative, the gauge constraint is exactly linear. -/
lemma constraint_wave [Bank.API] {d : Base} (hd : (mat d.1.1.1).det ≠ 0)
    (w : Jet1 G) (v : G) :
    constraint d (wave w v) = lorenz d.1.1.1 d.2.2 *ᵥ v := by
  rw [constraint, jet_wave, push_principal, push_zero,
    show (wave w v).2.2.2 = 0 from rfl, add_zero]
  exact principal hd ..

/-! ## Smoothness -/

lemma jet_cd : ContDiff ℝ ∞ (Function.uncurry jet) := by
  have h : ContDiff ℝ ∞ (Prod.snd : X4 × Front → Front) := contDiff_snd
  refine (h.fst.snd.fst.add (h.fst.fst.smul h.snd.fst)).add (contDiff_const.prodMk ?_)
  exact contDiff_pi.mpr fun i =>
    (contDiff_pi.mp (contDiff_fst.add h.fst.snd.snd) i).smul h.snd.snd.fst

lemma push_cd [Bank.API] : ContDiff ℝ ∞ (Function.uncurry push) := by
  have h : ContDiff ℝ ∞ (fun z : Jet1 Bank.Cell × Jet1 G => (z.1.1, z.2.1)) :=
    contDiff_fst.fst.prodMk contDiff_snd.fst
  exact (Bank.decode_cd.comp h).prodMk (contDiff_pi.mpr fun i =>
    (Ddecode_cd.comp h).clm_apply
      ((contDiff_pi.mp contDiff_fst.snd i).prodMk (contDiff_pi.mp contDiff_snd.snd i)))

lemma gauge_cd (d : X4) {j : Jet1 G} (h : (mat j.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (Function.uncurry House.gaugeFiber) (d, j) :=
  PDE.Ein.gauge_cd (contDiffAt_const.prodMk (contDiffAt_fst.prodMk contDiffAt_const))
    (mat.contDiff.comp_contDiffAt _ contDiffAt_snd.fst)
    (contDiffAt_pi.mpr fun i =>
      mat.contDiff.comp_contDiffAt _ (contDiffAt_pi.mp contDiffAt_snd.snd i)) h

lemma gauge_da (d : X4) {j : Jet1 G} (h : (mat j.1).det ≠ 0) :
    DifferentiableAt ℝ (House.gaugeFiber d) j :=
  ((gauge_cd d h).comp j (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)

lemma jet_zero (ξ : X4) : jet ξ 0 = 0 := by
  change jet ξ (wave 0 0) = 0
  rw [jet_wave]
  exact Prod.ext rfl (funext fun _ => smul_zero ..)

lemma constraint_zero (d : Base) : constraint d 0 = 0 := by
  rw [constraint, jet_zero, sub_self, zero_add]
  rfl

def Good (d : Base) (q : Front) : Prop :=
  (mat (push d.1 (jet d.2.2 q)).1).det ≠ 0 ∧ (mat (push d.1 0).1).det ≠ 0

section

variable [Bank.API] {d : Base} {q : Front}

lemma good_zero (h : (mat d.1.1.1).det ≠ 0) : Good d 0 := by
  rw [Good, jet_zero, push_zero]
  exact ⟨h, h⟩

lemma isOpen_good : IsOpen {z : Base × Front | Good z.1 z.2} := by
  have j := jet_cd.continuous.comp
    ((continuous_fst (X := Base)).snd.snd.prodMk continuous_snd)
  have p := push_cd.continuous
  exact (isOpen_ne_fun (mat.continuous.comp
      (p.comp (continuous_fst.fst.prodMk j)).fst).matrix_det continuous_const).inter
    (isOpen_ne_fun (mat.continuous.comp
      (p.comp (continuous_fst.fst.prodMk continuous_const)).fst).matrix_det continuous_const)

lemma Good.cd (h : Good d q) :
    ContDiffAt ℝ ∞ (Function.uncurry constraint) (d, q) := by
  have D : ContDiffAt ℝ ∞ Prod.fst (d, q) := contDiffAt_fst
  have j := jet_cd.comp_contDiffAt _ (D.snd.snd.prodMk contDiffAt_snd)
  have h₁ := (gauge_cd d.2.1 h.1).comp (d, q) (D.snd.fst.prodMk
    (push_cd.comp_contDiffAt _ (D.fst.prodMk j)))
  have h₂ := (gauge_cd d.2.1 h.2).comp (d, q) (D.snd.fst.prodMk
    (push_cd.comp_contDiffAt _ (D.fst.prodMk contDiffAt_const)))
  exact (h₁.sub h₂).add contDiffAt_snd.snd.snd.snd

lemma Good.da (h : Good d q) : DifferentiableAt ℝ (constraint d) q :=
  (h.cd.comp _ (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)

lemma Good.fderiv_cd (h : Good d q) :
    ContDiffAt ℝ ∞ (fun z : Base × Front => fderiv ℝ (constraint z.1) z.2) (d, q) :=
  .fderiv (h.cd.comp ((d, q), q) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd le_rfl

end

/-! ## First variation -/

def slow (p : ℝ) (m : Jet1 G) (η β : X4) : Front :=
  ((p, m, η), 0, 0, β)

lemma jet_slow (ξ : X4) (p : ℝ) (m : Jet1 G) (η β : X4) :
    jet ξ (slow p m η β) = m := by
  change m + p • 0 + (0, fun i => (ξ i + η i) • 0) = _
  simp only [smul_zero, add_zero]
  exact add_zero _

lemma scale_slow (t p : ℝ) (m : Jet1 G) (η β : X4) :
    t • slow p m η β = slow (t • p) (t • m) (t • η) (t • β) :=
  Prod.ext rfl (Prod.ext (smul_zero _) (Prod.ext (smul_zero _) rfl))

lemma scale_wave (t : ℝ) (w : Jet1 G) (v : G) :
    t • wave w v = wave (t • w) (t • v) :=
  Prod.ext (smul_zero _) (Prod.ext rfl (Prod.ext rfl (smul_zero _)))

section

variable [Bank.API] {d : Base}

lemma constraint_line (hd : (mat d.1.1.1).det ≠ 0) (q : Front) :
    HasDerivAt (fun t : ℝ => constraint d (t • q)) (fderiv ℝ (constraint d) 0 q) 0 :=
  (good_zero hd).da.hasFDerivAt.comp_hasDerivAt_of_eq _
    (((hasDerivAt_id' _).smul_const q).congr_deriv (one_smul _ _)) (zero_smul _ _).symm

lemma fderiv_slow (hd : (mat d.1.1.1).det ≠ 0) (p : ℝ) (m : Jet1 G) (η β : X4) :
    fderiv ℝ (constraint d) 0 (slow p m η β) =
      fderiv ℝ (House.gaugeFiber d.2.1) (raw d.1) m + β := by
  apply (constraint_line hd _).unique
  simp only [scale_slow, constraint, jet_slow]
  have hg := (gauge_da d.2.1 (j := raw d.1) hd).hasFDerivAt
  exact ((hg.comp_hasDerivAt_of_eq _ (push_line d.1 m)
    (by rw [zero_smul, push_zero])).sub_const _).add
      (((hasDerivAt_id' _).smul_const β).congr_deriv (one_smul _ _))

lemma fderiv_wave (hd : (mat d.1.1.1).det ≠ 0) (w : Jet1 G) (v : G) :
    fderiv ℝ (constraint d) 0 (wave w v) = lorenz d.1.1.1 d.2.2 *ᵥ v := by
  apply (constraint_line hd _).unique
  simp only [scale_wave, constraint_wave hd, mulVec_smul]
  exact ((hasDerivAt_id' _).smul_const _).congr_deriv (one_smul _ _)

lemma fderiv_zero (hd : (mat d.1.1.1).det ≠ 0) (q : Front) :
    fderiv ℝ (constraint d) 0 q =
      fderiv ℝ (House.gaugeFiber d.2.1) (raw d.1) q.1.2.1 +
        q.2.2.2 + lorenz d.1.1.1 d.2.2 *ᵥ q.2.2.1 := by
  rw [← fderiv_wave hd q.2.1,
      ← fderiv_slow hd q.1.1 _ q.1.2.2,
      ← map_add]
  congr 1
  simp [slow, wave]

end

/-! ## Both modes at once -/

def effect : Bool → Stack → X4
  | false, z => constraint z.1 z.2.2
  | true, z => fderiv ℝ (constraint z.1) z.2.1 z.2.2

section

variable [Bank.API] {d : Base}

lemma effect_cd (l : Bool) (hd : (mat d.1.1.1).det ≠ 0) :
    ContDiffAt ℝ ∞ (effect l) (d, 0) := by
  cases l
  · exact (good_zero hd).cd.comp ((d, 0) : Stack) (contDiffAt_fst.prodMk contDiffAt_snd.snd)
  · exact ((good_zero hd).fderiv_cd.comp ((d, 0) : Stack)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).clm_apply
      contDiffAt_snd.snd

lemma effect_deriv (l : Bool) (hd : (mat d.1.1.1).det ≠ 0) (q : Front) :
    fderiv ℝ (effect l) (d, 0) (0, 0, q) = fderiv ℝ (constraint d) 0 q := by
  have hq : HasDerivAt (fun t : ℝ => t • q) q 0 :=
    ((hasDerivAt_id' _).smul_const q).congr_deriv (one_smul _ _)
  apply (((effect_cd l hd).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq _
    ((hasDerivAt_const _ d).prodMk ((hasDerivAt_const _ 0).prodMk hq))
    (by rw [zero_smul]; rfl)).unique
  cases l
  · exact constraint_line hd q
  · exact (fderiv ℝ (constraint d) 0).hasFDerivAt.comp_hasDerivAt _ hq

end

/-! ## Costs on a halo

At an expansion point we have cell, raw metric and damping near-standard
(at the station-control level). But the background phase gradient may live
on larger subpower scales. We verify smooth subpower bounds on the entire
power-saving halo of such points.
-/

def flat (d : Base) : Base := (d.1, d.2.1, 0)

def reduce (ξ : X4) (q : Front) : Front :=
  slow 0 (jet ξ q) 0 q.2.2.2

lemma constraint_flat (d : Base) (q : Front) :
    constraint (flat d) (reduce d.2.2 q) = constraint d q := by
  rw [constraint, reduce, jet_slow]
  rfl

lemma sj_near {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : E → F} {x y : Hy E}
    (hy : NearStd k x y) (hf : Ev (∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ f z)) :
    SmoothJetAt (Budget.level k) 1 f y :=
  ⟨fun n => (hy.nearJet (.const n) (.const f)
    (hf.mono fun h => h.self_of_nhds.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)))).jet, fun _ =>
    hy.ev (.const (ContDiffAt ℝ ∞ f)) hf⟩

variable {B : Budget}

lemma reduce_sj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Hy ℝ} {q : Hy (E → Front)} {ξ : Hy (E → X4)} {x : Hy E}
    (hA : A ≲[B] 1) (hξ : SmoothJetAt B 1 ξ x) (hq : SmoothJetAt B A q x) :
    SmoothJetAt B A (fun y => reduce (ξ y) (q y)) x := by
  have q1 := hq.mono hA
  have j : SmoothJetAt B A (fun y => jet (ξ y) (q y)) x := by
    refine (hq.fst.snd.fst.add ((q1.fst.fst.smul hq.snd.fst).mono (by ugrow []))).add
      (.prodMk .zero (.pi fun i => ?_))
    exact (((hξ.apply i).add (q1.fst.snd.snd.apply i)).smul hq.snd.snd.fst).mono (by ugrow [])
  exact .prodMk (.prodMk .zero (j.prodMk .zero)) (.prodMk .zero (.prodMk .zero hq.snd.snd.snd))

structure Gentle (B : Budget) (d : Hy Base) : Prop where
  le : Budget.level 1 ≤ B
  norm : ‖d‖ ≲[B] 1
  ref : ∃ d₀ : Hy Base, NearStd 1 d₀ (flat d) ∧ Ev ((mat d₀.1.1.1).det ≠ 0)

namespace Gentle

variable {d : Hy Base}

lemma shift (hd : Gentle B d) {d' : Hy Base} (e : ‖d' - d‖ ≺[B] 1) : Gentle B d' := by
  obtain ⟨d₀, h, det⟩ := hd.ref
  refine ⟨hd.le, bshift e.bound hd.norm, d₀, h.of_close ?_, det⟩
  simp only [dist_eq_norm]
  change ‖((d' - d).1, (d' - d).2.1, (0:X4) - 0)‖ ≺[_] _
  simp only [sub_zero]
  exact ((bpair (bfst .rfl) (bpair (bfst (bsnd .rfl)) .norm_zero_bound)).trans_strict e).antitone hd.le

lemma reduced (hd : Gentle B d) {q : Hy Front} (hq : ‖q‖ ≺[B] 1) :
    NearStd 1 0 (reduce d.2.2 q) := by
  have h : SmoothJetAt B ‖q‖ (fun _ : ℝ => reduce d.2.2 q) 0 :=
    reduce_sj hq.bound (.const (bsnd (bsnd hd.norm))) (.const .rfl)
  rw [NearStd.iff_dist (.const 0)]
  simp only [dist_zero_right]
  exact (h.val.trans_strict hq).antitone hd.le

end Gentle

lemma Good.ev_cd [Bank.API] {d : Base} {q : Front} (h : Good d q) :
    ∀ᶠ z in 𝓝 (d, q), ContDiffAt ℝ ∞ (Function.uncurry constraint) z :=
  (show ∀ᶠ z in 𝓝 (d, q), Good z.1 z.2 from isOpen_good.eventually_mem h).mono fun _ hg => hg.cd

namespace Gentle

variable {d : Hy Base}

lemma halo [Bank.API] (hd : Gentle B d) {q : Hy Front} (hq : ‖q‖ ≺[B] 1) :
    SmoothJetAt B 1 (Function.uncurry constraint) (d, q) := by
  have h : SmoothJetAt B 1 (fun x => x) (d, q) := .id (bpair hd.norm hq.bound)
  have f : SmoothJetAt B 1 (fun x => (flat x.1, reduce x.1.2.2 x.2)) (d, q) :=
    (h.fst.fst.prodMk (h.fst.snd.fst.prodMk .zero)).prodMk
      (reduce_sj .rfl h.fst.snd.snd h.snd)
  obtain ⟨d₀, hn, det⟩ := hd.ref
  have s : SmoothJetAt (Budget.level 1) 1 (Function.uncurry constraint) (flat d, reduce d.2.2 q) :=
    sj_near (hn.prod (hd.reduced hq)) (det.mono fun h => (good_zero h).ev_cd)
  exact (f.comp_left (s.mono_budget hd.le)).congr
    (.of_forall (.of_forall fun _ => (constraint_flat ..).symm))

end Gentle

lemma partial_eq {d : Base} {r : Front}
    (h : DifferentiableAt ℝ (Function.uncurry constraint) (d, r)) (q : Front) :
    fderiv ℝ (constraint d) r q =
      fderiv ℝ (Function.uncurry constraint) (d, r) (0, q) :=
  DFunLike.congr_fun (h.hasFDerivAt.comp r
    ((hasFDerivAt_const d r).prodMk (hasFDerivAt_id r))).fderiv q

lemma effect_germ {d : Base} {r : Front}
    (h : ContDiffAt ℝ ∞ (Function.uncurry constraint) (d, r)) (q : Front) :
    effect true =ᶠ[𝓝 (d, r, q)] (fun z =>
      fderiv ℝ (Function.uncurry constraint) (z.1, z.2.1) (0, z.2.2)) :=
  ((continuousAt_fst.prodMk_nhds continuousAt_snd.fst).eventually
    ((h.of_le (m := 1) (by decide)).eventually (by decide))).mono fun _ hy =>
    partial_eq (hy.differentiableAt (by decide)) _

lemma Gentle.effect_sj [Bank.API] {d : Hy Base} (hd : Gentle B d) (l : Bool)
    {z : Hy Stack} (hz : ‖z - (d, 0)‖ ≺[B] 1) :
    SmoothJetAt B 1 (effect l) z := by
  have i : SmoothJetAt B 1 (fun y => y) z :=
    .id (bshift hz.bound (bpair hd.norm .norm_zero_bound))
  have d' : Gentle B z.1 := hd.shift (sfst hz)
  have he : ‖z.2‖ ≺[B] 1 := by
    have e := ssnd hz
    change ‖z.2 - 0‖ ≺[B] 1 at e
    simpa only [sub_zero] using e
  cases l
  · exact (i.fst.prodMk i.snd.snd).comp_left (d'.halo (ssnd he))
  · have s := d'.halo (sfst he)
    exact ((((i.fst.prodMk i.snd.fst).comp_left s.fderiv).clm_apply
      (.prodMk .zero i.snd.snd)).mono (by ugrow [])).congr (s.sm.mono fun h => effect_germ h _)

end Fiber

open Optic
open scoped Fiber.Quick

/-! ## Field jets

Use linear extensions of differentiation to package pointwise linear
combinations in the histories (there will be interpolation both across
log weights and across lanes of a grid). These automatically act on germs.
-/

section

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ F]

lemma exists_xD (x : E) :
    ∃ L : (E → F) →ₗ[ℝ] E →L[ℝ] F, ∀ f, DifferentiableAt ℝ f x → L f = fderiv ℝ f x := by
  let M : Submodule ℝ (E → F) :=
    { carrier := {f | DifferentiableAt ℝ f x}
      zero_mem' := differentiableAt_const _
      add_mem' := fun hf hg => DifferentiableAt.add hf hg
      smul_mem' := fun a f hf => DifferentiableAt.const_smul hf a }
  let D : M →ₗ[ℝ] E →L[ℝ] F :=
    { toFun f := fderiv ℝ f.val x
      map_add' f g := fderiv_add f.property g.property
      map_smul' a f := fderiv_const_smul f.property a }
  obtain ⟨L, hL⟩ := D.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun hL (⟨f, hf⟩ : M)⟩

def xD (x : E) : (E → F) →ₗ[ℝ] E →L[ℝ] F :=
  (exists_xD x).choose

lemma xD_eq {x : E} {f : E → F} (hf : DifferentiableAt ℝ f x) :
    xD x f = fderiv ℝ f x :=
  (exists_xD x).choose_spec f hf

attribute [irreducible] xD

lemma xD_congr {x : E} {f g : E → F} (e : f =ᶠ[𝓝 x] g) : xD x f = xD x g := by
  have h : f - g =ᶠ[𝓝 x] (0 : E → F) :=
    e.mono fun _ e => sub_eq_zero.mpr e
  apply sub_eq_zero.mp
  rw [← map_sub, xD_eq, h.fderiv_eq, fderiv_zero]
  · rfl
  exact (differentiableAt_const (𝕜 := ℝ) _).congr_of_eventuallyEq h

def xJet (x : X4) : (X4 → E) →ₗ[ℝ] Jet1 E where
  toFun f := (f x, fun i => rad x • xD x f (Pi.single i 1))
  map_add' f g := Prod.ext rfl (funext fun i => by
    simp only [Prod.snd_add, Pi.add_apply, map_add, _root_.add_apply, smul_add])
  map_smul' a f := Prod.ext rfl (funext fun i => by
    simp only [map_smul, _root_.smul_apply, RingHom.id_apply]
    exact smul_comm _ _ _)

variable {x : X4} {f g : X4 → E}

lemma xJet_eq (hf : DifferentiableAt ℝ f x) : xJet x f = rj1 f x := by
  change (_, fun i => _ • xD x f (Pi.single i 1)) = _
  rw [xD_eq hf]
  rfl

lemma xJet_congr (e : f =ᶠ[𝓝 x] g) : xJet x f = xJet x g :=
  Prod.ext e.eq_of_nhds (funext fun _ =>
    congrArg (rad x • ·) (DFunLike.congr_fun (xD_congr e) _))

lemma rj1_congr (e : f =ᶠ[𝓝 x] g) : rj1 f x = rj1 g x :=
  Prod.ext e.eq_of_nhds (funext fun _ =>
    congrArg (rad x • ·) (DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) _))

lemma rj1_zero (x : X4) : rj1 (0 : X4 → E) x = 0 :=
  (xJet_eq (differentiableAt_const _)).symm.trans (map_zero _)

lemma rj1_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    rj1 (f + g) x = rj1 f x + rj1 g x := by
  rw [← xJet_eq (hf.add hg), ← xJet_eq hf, ← xJet_eq hg, map_add]

end

namespace Fiber

def load (p : ℝ) : Front := ((p, 0), 0)

/-- Everything in a front except the load (explicit scale factor).
Extended linearly. -/
def feed (z : X4 × ℝ) : Film →ₗ[ℝ] Front where
  toFun u :=
    ((0, xJet z.1 u.g, (xJet z.1 u.p).2),
      xJet z.1 (fun y => u.v (y, z.2)), xD z u.v (0, 1), u.β z.1)
  map_add' u v := by
    simp only [map_add]
    refine Prod.ext (Prod.ext (zero_add _).symm rfl) (Prod.ext ?_ rfl)
    exact map_add (xJet z.1) (fun y => u.v (y, z.2)) (fun y => v.v (y, z.2))
  map_smul' t u := by
    simp only [map_smul, RingHom.id_apply]
    refine Prod.ext (Prod.ext (smul_zero t).symm rfl) (Prod.ext ?_ rfl)
    exact map_smul (xJet z.1) t (fun y => u.v (y, z.2))

structure Sharp (u : Film) (z : X4 × ℝ) : Prop where
  g : DifferentiableAt ℝ u.g z.1
  p : DifferentiableAt ℝ u.p z.1
  v : DifferentiableAt ℝ u.v z

variable {u : Film} {z : X4 × ℝ}

lemma Sharp.slice (hu : Sharp u z) :
    DifferentiableAt ℝ (fun y => u.v (y, z.2)) z.1 :=
  hu.v.comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))

lemma Sharp.feed_eq (hu : Sharp u z) : feed z u = front 0 u z := by
  simp only [Fiber.feed, LinearMap.coe_mk, AddHom.coe_mk,
    xJet_eq hu.g, xJet_eq hu.p, xJet_eq hu.slice, xD_eq hu.v]
  rfl

lemma load_front (p : ℝ) : load p + front 0 u z = front p u z :=
  Prod.ext (Prod.ext (add_zero _) (zero_add _)) (zero_add _)

lemma load_one (p : ℝ) : load p = p • load 1 :=
  (Prod.ext (Prod.ext (mul_one _) (smul_zero _)) (smul_zero _)).symm

lemma constraint_load (d : Base) (p : ℝ) : constraint d (load p) = 0 := by
  change constraint d (slow p 0 0 0) = 0
  rw [constraint, jet_slow, sub_self, zero_add]
  rfl

def mount (s : Site) (l : Bool) (p : ℝ) (bg u : Film) (z : X4 × ℝ) : Stack :=
  (base s z.1, load p + feed z bg, load (if l then 0 else p) + feed z u)

lemma play_mount {bg : Film} (s : Site) (c : Cue) (p : ℝ)
    (hb : Sharp bg z) (hu : Sharp u z) :
    play s c p bg u z = effect c.linear (mount s c.linear p bg u z) := by
  rw [play, mount, hb.feed_eq, hu.feed_eq, load_front, load_front]
  cases c.linear <;> rfl

lemma Sharp.zero (z : X4 × ℝ) : Sharp 0 z where
  g := differentiableAt_const _
  p := differentiableAt_const _
  v := differentiableAt_const _

lemma front_zero (p : ℝ) (z : X4 × ℝ) : front p 0 z = load p := by
  rw [← load_front, ← (Sharp.zero z).feed_eq, map_zero, add_zero]

lemma play_zero (s : Site) (c : Cue) (p : ℝ) (bg : Film) : play s c p bg 0 = 0 := by
  funext z
  unfold play
  split
  · simp only [front_zero, show load 0 = 0 from rfl, map_zero, Pi.zero_apply]
  · rw [reel, front_zero, constraint_load]; rfl

open Stab.Laser.GlobalK (WaveFn)

lemma feed_wave (z : X4 × ℝ) (v : WaveFn) :
    feed z (Film.wave v) = wave (xJet z.1 (fun y => v (y, z.2))) (xD z v (0, 1)) := by
  simp only [feed, LinearMap.coe_mk, AddHom.coe_mk, Film.wave,
    Film.g_mk, Film.p_mk, Film.v_mk, Film.β_mk, map_zero]
  rfl

lemma feed_slow (hv : u.v =ᶠ[𝓝 z] 0) :
    feed z u = slow 0 (xJet z.1 u.g) (xJet z.1 u.p).2 (u.β z.1) := by
  have h : (fun y => u.v (y, z.2)) =ᶠ[𝓝 z.1] 0 :=
    (continuousAt_id.prodMk_nhds continuousAt_const).eventually hv
  simp only [feed, LinearMap.coe_mk, AddHom.coe_mk]
  rw [xJet_congr h, xD_congr hv, map_zero, map_zero]
  rfl

lemma raw_base {s : Site} {x : X4} (h : DifferentiableAt ℝ s.mint.cell x) :
    raw (base s x).1 = rj1 s.mint.g x := by
  refine Prod.ext rfl (funext fun i => ?_)
  have d := DFunLike.congr_fun h.hasFDerivAt.fst.fderiv (Pi.single i 1)
  exact congrArg (rad x • ·) d.symm

lemma response [Bank.API] {s : Site} (l : Bool)
    (hx : z.1 ≠ 0) (hd : (mat (s.mint.g z.1)).det ≠ 0)
    (hc : DifferentiableAt ℝ s.mint.cell z.1)
    (hu : Sharp u z) :
    fderiv ℝ (effect l) (base s z.1, 0) (0, 0, feed z u) =
      entry s u.g u.β z.1 + accent s u.v z.1 z.2 := by
  have hd' : (mat (base s z.1).1.1.1).det ≠ 0 := hd
  rw [effect_deriv _ hd', fderiv_zero hd', hu.feed_eq, raw_base hc, entry,
    Pi.add_apply, House.lin, puncture, Set.indicator_of_mem (show z.1 ∈ ({0}ᶜ : Set X4) from hx),
    accent, (dTheta_slice hu.v).deriv]
  rfl

/-! ## Covariance -/

lemma front_match {v : Film} (p a δ : ℝ) (ha : 0 < a) {x : X4}
    (h : ∀ᶠ y in 𝓝 x, u.g (a • y) = v.g y ∧ u.p (a • y) = v.p y ∧
      u.β (a • y) = v.β y ∧ ∀ t, u.v (a • y, t + δ) = v.v (y, t))
    (t : ℝ) :
    front p u (a • x, t + δ) = front p v (x, t) := by
  let w : WaveFn := fun z => u.v (a • z.1, z.2)
  have he : (fun z => w (z + (0, δ))) =ᶠ[𝓝 (x, t)] v.v :=
    (continuousAt_fst.eventually h).mono fun z hz => by
      simp only [w, Prod.fst_add, Prod.snd_add, add_zero]
      exact hz.2.2.2 _
  simp only [front]
  rw [← rj1_rescale ha.le, ← rj1_rescale ha.le, ← rj1_rescale ha.le]
  have ep := congrArg Prod.snd (rj1_congr (h.mono fun _ h => h.2.1))
  refine Prod.ext (Prod.ext rfl (Prod.ext (rj1_congr (h.mono fun _ h => h.1)) ep))
    (Prod.ext (rj1_congr (h.mono fun _ h => h.2.2.2 t)) (Prod.ext ?_ h.self_of_nhds.2.2.1))
  change dTheta u.v _ = dTheta v.v _
  rw [← dTheta_rescale ha.ne' u.v (x, t+δ)]
  unfold dTheta
  rw [← he.fderiv_eq, fderiv_comp_add_right, Prod.mk_add_mk, add_zero]

end Fiber

section

lemma blow (x : X4) : Tendsto (rad x • ·) (𝓝 (dir x)) (𝓝 x) := by
  have hc : Continuous (fun y : X4 => rad x • y) :=
    (show Continuous (fun y : X4 => y) from continuous_id').const_smul (rad x)
  simpa only [rad_smul_dir] using hc.tendsto (dir x)

lemma blowFast (x : X4) (t : ℝ) :
    Tendsto (fun z => (rad x • z.1, z.2)) (𝓝 (dir x, t)) (𝓝 (x, t)) :=
  ((blow x).comp (continuous_fst.tendsto (dir x, t))).prodMk_nhds (continuous_snd.tendsto (dir x, t))

variable {B : Budget} {A t : Hy ℝ} {x : Hy X4}

/-- Switch between extended and ordinary jets. -/
lemma cj_xJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Hy (X4 → E)}
    (h : CJ B A f x) (hx : Ev (x ≠ 0))
    (hf : Ev (∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)) :
    CJ B A (fun y => xJet y f) x :=
  (h.rj1 hx).congr (hf.mono fun h =>
    (blow x).eventually (h.mono fun _ => xJet_eq))

namespace Fiber

variable {u : Hy Film}

lemma cj_front (hx : Ev (x ≠ 0)) (hg : CJ B A u.g x) (hp : CJ B A u.p x)
    (hv : CJfast B A u.v x t) (hb : CJ B A u.β x) :
    CJfast B A (front 0 u) x t :=
  (JAt.zero.prodMk (((hg.rj1 hx).fast t).prodMk ((hp.rj1 hx).fast t).snd)).prodMk
    ((hv.rj1 hx).prodMk ((hv.dTheta hx).prodMk (hb.fast t)))

lemma cj_feed (hx : Ev (x ≠ 0)) (hg : CJ B A u.g x) (hp : CJ B A u.p x)
    (hv : CJfast B A u.v x t) (hb : CJ B A u.β x)
    (hu : Ev (∀ᶠ z in 𝓝 (x, t), Sharp u z)) :
    CJfast B A (fun z => feed z u) x t :=
  (cj_front hx hg hp hv hb).congr (hu.mono fun h =>
    (blowFast x t).eventually (h.mono fun _ => Sharp.feed_eq))

end Fiber

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Rim
