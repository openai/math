module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SymAPI
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Est
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify

/-!
# A stable symmetric system on a half-space

The abstract problem behind our variant of the far-region construction in CLK W2.
Global existence and control for small data (in the classical derivative norms),
including data with no extra spatial decay.

Here we define the system (`Stable.System`) and prove the key pointwise
facts, in particular differential inequalities on high-order energies.
They capture stable behavior including the nonlinear errors, thanks to
the tame calculus while low derivatives are small.

Then we prove the uniform estimate `System.energy_estimate` in a
spatially periodic setting. Under bootstrap smallness in the
classical low-order derivative norm, we get control in higher
classical norms by the data; constants do not depend on the
period or final time.

This uses averages of the energies on a fixed large spatial
scale with exponentially decaying tails. Averages are convenient
to realize by successively integrating in each of the three
coordinates. Integration by parts in such a coordinate costs a
small constant (inverse length scale). We use this on the divergence
of the flux, with damping absorbing the cost. To handle the
undamped modes, we keep a second energy for them with growth
controlled by an integrable coefficient times the total energy.
We estimate the maximum of the averaged total energy and twice the
averaged second energy: if the former dominates, damping is available.
Then we pass back to pointwise bounds by the fundamental theorem
of calculus in each spatial coordinate (costing three derivatives).

Finally pass to global existence, `System.solve`.
First work on a fixed bounded slab, spatially periodic smooth data,
and continue in the initial amplitude by small steps. The perturbative
local theory allows uniform step size thanks to the spare derivatives
from the estimate.

Then pass to general data by smooth approximation, periodization,
and compactness. This also removes the final-time cutoff.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Stable

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith

section
open SmoothBranching.Extensions

open _root_.Set PDE _root_.Filter Asymptotics Est
open scoped _root_.ContDiff Topology FastInstances FastInstances.Normed

attribute [local irreducible] jnorm

/-- Integrable coefficient. Time is usually a logarithmic variable. -/
def decay (s : ℝ) := Real.exp (-s / 8)

/-- A quasilinear system with parameter space P, state space E, and
a stable structure at the limit decay=0.

At this limit the linearization has constant coefficients; its zero-order part D
damps all but some distinguished modes (read off by `g`). The distinguished modes
themselves have no spatial derivatives in their equation, and a factor of decay
in the RHS. -/
structure System (P E : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  A : Fin 3 → (ℝ × P) × E → E →L[ℝ] E
  F : (ℝ × P) × E → E
  B : E →L[ℝ] E →L[ℝ] ℝ
  g : E →L[ℝ] E
  D : E →L[ℝ] E
  smooth_A : ∀ i, ContDiff ℝ ∞ (A i)
  smooth_F : ContDiff ℝ ∞ F
  symm : ∀ v w, B v w = B w v
  coercive : ∀ v, ‖v‖^2 ≤ B v v
  sym : ∀ i z, IsSym B (A i z)
  eq_zero : ∀ q, F (q, 0) = 0
  g_A : ∀ i z v, g (A i z v) = 0
  g_F : ∀ p u, g (F ((0,p), u)) = 0
  lin_A : ∀ i p, A i ((0,p), 0) = A i ((0,0), 0)
  lin_F : ∀ p v, HasDerivAt (fun t : ℝ => F ((0,p), t • v)) (D v) 0
  damp : ∃ c > 0, ∀ v, B v (D v) ≤ c * (B (g v) (g v) - B v v)

local notation "X" => Fin 3 → ℝ
local notation "Y" => Fin 4 → ℝ

def System.At {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : System P E) (p : Y → P) (u : Y → E) (y : Y) : Prop :=
  let z := ((decay (y 0), p y), u y)
  pd 0 u y = (∑ i : Fin 3, S.A i z (pd i.succ u y)) + S.F z

variable {α : Type} {n : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem jnorm_char {f : E → ℝ} (hf : ContDiff ℝ n f)
    (ha : ∀ x y, f (x+y) = f x * f y) (x) :
    jnorm n f x = ‖f x‖ * jnorm n f 0 := by
  have e : f x • f = fun y => f (x + y) := funext fun y => (ha x y).symm
  rw [← jnorm_const_smul _ hf.contDiffAt, e, jnorm_comp_add_left, add_zero]

omit [NormedSpace ℝ E] in
theorem top_one {f : α → E} {C} (h : ∀ x, ‖f x‖ ≤ C) :
    f =O[⊤] (1 : α → ℝ) :=
  .of_bound C (.of_forall fun x => by simpa using h x)

end

theorem decay_pos (s) : 0 < decay s := Real.exp_pos _

theorem decay_add (s t) : decay (s + t) = decay s * decay t := by
  rw [decay, neg_add, add_div, Real.exp_add]; rfl

theorem decay_deriv (s) : HasDerivAt decay (-decay s / 8) s :=
  (((hasDerivAt_id' s).neg.div_const 8).exp).congr_deriv (by unfold decay; rarith)

theorem decay_anti : Antitone decay := fun _ _ h =>
  Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by norm_num))

def rho (y : Y) := decay (y 0)

theorem rho_pos (y) : 0 < rho y := decay_pos _

theorem rho_cd {m} : ContDiff ℝ m rho :=
  (((contDiff_apply ℝ ℝ 0).neg).div_const 8).exp

theorem rho_norm (n y) : jnorm n rho y = rho y * jnorm n rho 0 := by
  rw [jnorm_char rho_cd (fun x y => decay_add (x 0) (y 0)),
    Real.norm_of_nonneg (rho_pos y).le]

namespace System

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def state (p : Y → P) (u : Y → E) (y : Y) := ((rho y, p y), u y)

variable (S : System P E)

theorem energy : IsEnergy S.B :=
  ⟨S.symm, fun v hv => (pow_pos (norm_pos_iff.mpr hv) 2).trans_le (S.coercive v)⟩

def mat (p : Y → P) (u : Y → E) (i : Fin 3) (y : Y) := S.A i (state p u y)

def src (p : Y → P) (u : Y → E) (y : Y) := S.F (state p u y)

def op (p : Y → P) (u v : Y → E) (y : Y) :=
  ∑ i, S.mat p u i y (pd i.succ v y)

def err (p : Y → P) (u v : Y → E) (y : Y) :=
  pd 0 v y - S.op p u v y - S.D (v y)

def Smooth (u : Y → E) (y : Y) := ContDiffAt ℝ ∞ u y

namespace Smooth

variable {u : Y → E} {p : Y → P} {y : Y}

theorem cd (h : Smooth u y) (m : ℕ) : ContDiffAt ℝ m u y :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

theorem diff (h : Smooth u y) : DifferentiableAt ℝ u y :=
  h.differentiableAt (by simp)

theorem word (h : Smooth u y) (w) : Smooth (pds w u) y :=
  h.pds w (WithTop.coe_le_coe.mpr le_top)

theorem pd_smooth (h : Smooth u y) (i) : Smooth (pd i u) y := h.word [i]

theorem point (hp : Smooth p y) (hu : Smooth u y) : Smooth (state p u) y :=
  (rho_cd.contDiffAt.prodMk hp).prodMk hu

theorem mat_smooth (hp : Smooth p y) (hu : Smooth u y) (i) : Smooth (S.mat p u i) y :=
  (S.smooth_A i).contDiffAt.comp _ (hp.point hu)

theorem src_smooth (hp : Smooth p y) (hu : Smooth u y) : Smooth (S.src p u) y :=
  S.smooth_F.contDiffAt.comp _ (hp.point hu)

theorem op_smooth (hp : Smooth p y) (hu : Smooth u y) : Smooth (S.op p u u) y :=
  ContDiffAt.sum fun i _ => (hp.mat_smooth S hu i).clm_apply (hu.pd_smooth i.succ)

end Smooth

/-! ## Calculus of the equation at a point -/

section

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem factor :
    ∃ H : (ℝ × P) × E → E →L[ℝ] E,
      ContDiff ℝ ∞ H ∧ (∀ q v, S.F (q,v) = H (q,v) v) ∧ (∀ p, H ((0,p),0) = S.D) := by
  obtain ⟨T,hT,h,hd⟩ := smooth_secant S.smooth_F
  let J := ContinuousLinearMap.inr ℝ (ℝ × P) E
  refine ⟨fun z => (T (z, z.1, 0)).comp J, ?_, ?_, ?_⟩
  · exact (hT.comp (contDiff_id.prodMk (contDiff_fst.prodMk contDiff_const))).clm_comp contDiff_const
  · intro q v
    simpa only [S.eq_zero, sub_zero, Prod.mk_sub_mk, sub_self] using! h (q,v) (q,0)
  · intro p
    apply ContinuousLinearMap.ext
    intro v
    dsimp only
    rw [hd]
    let j (t : ℝ) := (((0:ℝ),p), t • v)
    have hj : HasDerivAt j (J v) 0 := (hasDerivAt_const _ _).prodMk (by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v)
    have hj0 : j 0 = ((0,p),0) := by simp [j]
    rw [← hj0]
    exact (((S.smooth_F.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt _ hj).unique
      (S.lin_F p v)

end

def R (Q : Frame α (Fin 4)) := fun a => rho (Q.x a)

/-- Pointwise hypotheses in a family of solutions. `r` measures
the solution, `b` dominates both `r` and decay. Losses specified
by the jet frame, to allow high derivatives to be large. -/
structure Reg (Q : Frame α (Fin 4)) (n : ℕ)
    (p : α → Y → P) (u : α → Y → E) (r b : α → ℝ) : Prop where
  cp : ∀ a, Smooth (p a) (Q.x a)
  cu : ∀ a, Smooth (u a) (Q.x a)
  sol : ∀ a, ∀ᶠ y in 𝓝 (Q.x a), S.At (p a) (u a) y
  hp : Jet Q n p 1
  hu : Jet Q n u r
  one : b =O[⊤] (1 : α → ℝ)
  rb : r =O[⊤] b
  Rb : R Q =O[⊤] b

theorem jet_zero {Q : Frame α (Fin 4)} (hn : n ≤ 2 * Q.k) (r) :
    Jet Q n (fun _ _ => (0:E)) r :=
  Jet.const hn (isBigO_zero ..)

namespace Reg

variable {S} {Q : Frame α (Fin 4)} {p : α → Y → P} {u : α → Y → E} {r b : α → ℝ}
  (h : Reg S Q n p u r b)

include h

theorem rr : Jet Q n (fun _ => rho) (R Q) := by
  apply jet_of_jnorm h.hp.order (fun _ => rho_cd.contDiffAt)
  refine ((isBigO_refl (R Q) _).const_mul_left (jnorm n rho 0)).congr_left fun _ => ?_
  rw [mul_comm]; exact (rho_norm ..).symm

theorem point : Jet Q n (fun a => state (p a) (u a)) 1 :=
  (((h.rr.mono h.Rb).mono h.one).prod h.hp).prod (h.hu.mono (h.rb.trans h.one))

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem coeff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H : (ℝ × P) × E → F} (hH : ContDiff ℝ ∞ H)
    {c} (hc : ∀ q, H ((0,q),0) = c) :
    Jet Q n (fun a y => H (state (p a) (u a) y) - c) b := by
  have hg := ((jet_zero (E := ℝ) h.hp.order 1).prod h.hp).prod (jet_zero (E := E) h.hp.order 1)
  have d := ((h.rr.mono h.Rb).prod (jet_zero (E := P) h.hp.order b)).prod (h.hu.mono h.rb)
  simpa only [hc] using Jet.diff (by simpa [state]) h.point hg hH

theorem mat_one (i) : Jet Q n (fun a => S.mat (p a) (u a) i) 1 :=
  h.point.comp (S.smooth_A i)

theorem mat_coeff (i) : Jet Q n (fun a y => S.mat (p a) (u a) i y - S.A i ((0,0),0)) b :=
  h.coeff (S.smooth_A i) (S.lin_A i)

theorem src_err :
    Jet Q n (fun a y => S.src (p a) (u a) y - S.D (u a y)) (b * r) := by
  obtain ⟨H,hH,e,e0⟩ := S.factor
  refine ((h.coeff hH e0).app h.hu).congr fun a => .of_forall fun y => ?_
  dsimp only
  rw [src, state, e]
  rfl

theorem src_g :
    Jet Q n (fun a y => S.g (S.src (p a) (u a) y)) (R Q * r) := by
  obtain ⟨H,hH,e,-⟩ := S.factor
  let v a y := (((0:ℝ),p a y),u a y)
  have hv : Jet Q n v 1 := ((jet_zero h.hp.order 1).prod h.hp).prod (h.hu.mono (h.rb.trans h.one))
  have hd : Jet Q n (fun a y => state (p a) (u a) y - v a y) (R Q) := by
    simp only [state, v, Prod.mk_sub_mk, sub_zero, sub_self]
    exact (h.rr.prod (jet_zero h.hp.order _)).prod (jet_zero h.hp.order _)
  refine (((hd.diff h.point hv hH).app h.hu).clm S.g).congr fun a => .of_forall fun y => ?_
  simp only [src, state, v, sub_apply, ← e, map_sub, S.g_F, sub_zero]

/-- Pointwise estimate in a commuted equation. -/
theorem comm {w : List (Fin 4)} (hw : w.length ≤ n) :
    (fun a => S.err (p a) (u a) (pds w (u a)) (Q.x a)) =O[⊤] Q.cost (b*r) w.length := by
  have h1 := h.hu.comm (A := fun i a => S.mat (p a) (u a) i) (fun a => (h.cu a).cd _)
    (fun i _ => S.A i ((0,0),0)) h.mat_coeff Fin.succ w hw
  refine (h1.add (h.src_err.bound w hw)).congr_left fun a => ?_
  have hs : pd 0 (u a) =ᶠ[𝓝 (Q.x a)]
      (fun y => S.op (p a) (u a) (u a) y + S.src (p a) (u a) y) := h.sol a
  have c1 := ((h.cp a).op_smooth S (h.cu a)).cd w.length
  have c2 := ((h.cp a).src_smooth S (h.cu a)).cd w.length
  have c3 : ContDiffAt ℝ w.length (fun y => S.D (u a y)) (Q.x a) :=
    S.D.contDiff.contDiffAt.comp _ ((h.cu a).cd _)
  rw [err, pd_pds _ _ ((h.cu a).cd _), hs.pds_eq, pds_fun_add c1 c2,
    pds_fun_sub c2 c3, pds_clm_comp _ ((h.cu a).cd _), add_sub_right_comm, add_sub_assoc]
  rfl

/-- The distinguished modes have an extra factor of decay. -/
theorem distinguished {w : List (Fin 4)} (hw : w.length ≤ n) :
    (fun a => S.g (pd 0 (pds w (u a)) (Q.x a))) =O[⊤] Q.cost (R Q*r) w.length := by
  refine (h.src_g.bound w hw).congr_left fun a => ?_
  have e : (fun y => S.g (S.src (p a) (u a) y)) =ᶠ[𝓝 (Q.x a)]
      (fun y => S.g (pd 0 (u a) y)) := by
    filter_upwards [h.sol a] with y hy
    dsimp only [At] at hy
    simp only [hy, map_add, map_sum, S.g_A, Finset.sum_const_zero, zero_add]
    rfl
  rw [e.pds_eq, pds_clm_comp _ (((h.cu a).pd_smooth _).cd _), pd_pds _ _ ((h.cu a).cd _)]

end Reg

/-! ## Initial jets

At an initial point, the spatial derivatives can be bounded
from the data. Then we use the commuted equations to
bound time derivatives.
-/

theorem slice_cd {u : Y → E} {s x} {m}
    (h : ContDiffAt ℝ m u (tx s x)) : ContDiffAt ℝ m (u ∘ tx s) x :=
  h.comp _ (contDiffAt_const.tx contDiffAt_id)

theorem slice_word {u : Y → E} {s x} (h : Smooth u (tx s x)) (l : List (Fin 3)) :
    pds (l.map Fin.succ) u (tx s x) = pds l (u ∘ tx s) x := by
  induction l using List.reverseRecOn generalizing u with
  | nil => rfl
  | append_singleton l i ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, pds_append, pds_cons, pds_nil]
    rw [ih (h.pd_smooth _)]
    refine Filter.EventuallyEq.pds_eq ?_
    have hf : ContinuousAt (tx (n := 3) s) x := continuousAt_const.tx continuousAt_id
    filter_upwards [hf.tendsto.eventually ((h.cd 1).eventually (by simp))]
      using fun y hy => (pd_tx_right (hy.differentiableAt (by simp)) _).symm

theorem slice_le {u : Y → E} {y} (h : Smooth u y) {w : List (Fin 4)} (hw : w.length ≤ n)
    (hz : 0 ∉ w) :
    ‖pds w u y‖ ≤ jnorm n (u ∘ tx (y 0)) (sp y) := by
  let prev : Fin 4 → Fin 3 := Fin.cases 0 id
  have e : (w.map prev).map Fin.succ = w := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro i
    cases i using Fin.cases
    · exact fun h0 => absurd h0 hz
    · intro; rfl
  have hx : Smooth u (tx (y 0) (sp y)) := by rwa [tx_sp]
  have he := slice_word hx (w.map prev)
  rw [e, tx_sp] at he
  rw [he]
  exact norm_pds_le_jnorm (slice_cd (hx.cd n)) (by rwa [List.length_map])

theorem initial [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    {x : α → Y} {p : α → Y → P} {u : α → Y → E} {r : α → ℝ}
    (cp : ∀ a, Smooth (p a) (x a)) (cu : ∀ a, Smooth (u a) (x a))
    (sol : ∀ a, ∀ᶠ y in 𝓝 (x a), S.At (p a) (u a) y)
    (hp : Simple x n p 1)
    (hx : (fun a => rho (x a)) =O[⊤] (1 : α → ℝ))
    (hr : r =O[⊤] (1 : α → ℝ))
    (hs : ∀ a, jnorm n (u a ∘ tx (x a 0)) (sp (x a)) ≤ r a)
    (w : List (Fin 4)) (hw : w.length ≤ n) :
    (fun a => pds w (u a) (x a)) =O[⊤] r := by
  let Q := plain x n
  induction m : w.length using Nat.strong_induction_on generalizing w with
  | h k ih =>
    induction c : w.count 0 using Nat.strong_induction_on generalizing w with
    | h j ih' =>
      by_cases hz : 0 ∉ w
      · exact .of_norm_le fun a => (slice_le (cu a) hw hz).trans (hs a)
      replace hz := not_not.mp hz
      let v := w.erase 0
      have e : w.Perm (0 :: v) := List.perm_cons_erase hz
      have hk : v.length + 1 = k := e.length_eq.symm.trans m
      have hv : v.length ≤ n := by omega
      have h : Reg S Q v.length p u r 1 := by
        refine ⟨cp, cu, sol, hp.lower hv, ?_, isBigO_refl .., hr, hx⟩
        refine ⟨hv.trans hp.order, fun a => (cu a).cd _, fun l hl => ?_⟩
        rw [Q.low _ (hl.trans hv)]
        exact ih _ (by omega) l (hl.trans hv) rfl
      have hd : (fun a => S.D (pds v (u a) (x a))) =O[⊤] r :=
        (S.D.isBigO_comp ..).trans (ih _ (by omega) v hv rfl)
      have ho : (fun a => S.op (p a) (u a) (pds v (u a)) (x a)) =O[⊤] r := by
        unfold op
        refine IsBigO.fun_sum fun i _ => ?_
        rw [← one_mul r]
        apply app_bound (h.mat_one i).val
        refine ih' _ ?_ (i.succ :: v) (by rwa [List.length_cons, hk, ← m]) hk rfl
        rw [← c, e.count_eq]
        simp
      have er := h.comm (w := v) le_rfl
      rw [one_mul, Q.low _ hv] at er
      refine ((er.add hd).add ho).congr_left fun a => ?_
      dsimp only [err, Q, plain]
      rw [sub_add_cancel, sub_add_cancel, pds_perm e ((cu a).cd _)]
      rfl

/-! ## Energy identity -/

open Finset

/-- Total energy density. -/
def e (n : ℕ) (u : Y → E) (y : Y) :=
  ∑ w ∈ words _ n, S.B (pds w u y) (pds w u y)

/-- Distinguished modes density. -/
def z (n : ℕ) (u : Y → E) (y : Y) :=
  ∑ w ∈ words _ n, S.B (S.g (pds w u y)) (S.g (pds w u y))

def flux (n : ℕ) (p : Y → P) (u : Y → E) (i : Fin 3) (y : Y) :=
  ∑ w ∈ words _ n, S.B (pds w u y) (S.mat p u i y (pds w u y))

def reaction (n : ℕ) (u : Y → E) (y : Y) :=
  ∑ w ∈ words _ n, 2 * S.B (pds w u y) (S.D (pds w u y))

theorem nonneg (n u y) : 0 ≤ S.e n u y :=
  sum_nonneg fun _ _ => S.energy.nonneg _

theorem z_nonneg (n u y) : 0 ≤ S.z n u y :=
  sum_nonneg fun _ _ => S.energy.nonneg _

theorem mono {m} (h : m ≤ n) (u y) : S.e m u y ≤ S.e n u y :=
  sum_le_sum_of_subset_of_nonneg
    (fun _ hw => mem_words.mpr ((mem_words.mp hw).trans h))
    (fun _ _ _ => S.energy.nonneg _)

theorem dissipate : ∃ c > 0, ∀ n u y, S.reaction n u y ≤ c * (S.z n u y - S.e n u y) := by
  obtain ⟨c,hc,h⟩ := S.damp
  refine ⟨2*c, by positivity, fun _ _ _ => ?_⟩
  rw [reaction, z, e, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun w _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _) (by norm_num)

section

variable {p : Y → P} {u v : Y → E} {y : Y}

theorem Smooth.g_map (hv : Smooth v y) : Smooth (fun x => S.g (v x)) y :=
  S.g.contDiff.contDiffAt.comp _ hv

theorem Smooth.pair (hu : Smooth u y) (hv : Smooth v y) :
    Smooth (fun x => S.B (u x) (v x)) y :=
  (S.B.contDiff.contDiffAt.comp _ hu).clm_apply hv

theorem smooth_e (hu : Smooth u y) (n) : Smooth (S.e n u) y :=
  ContDiffAt.sum fun w _ => (hu.word w).pair S (hu.word w)

theorem smooth_z (hu : Smooth u y) (n) : Smooth (S.z n u) y :=
  ContDiffAt.sum fun w _ => ((hu.word w).g_map S).pair S ((hu.word w).g_map S)

theorem Smooth.mv (hp : Smooth p y) (hu : Smooth u y) (hv : Smooth v y) (i) :
    Smooth (fun x => S.mat p u i x (v x)) y :=
  (hp.mat_smooth S hu i).clm_apply hv

theorem smooth_flux (hp : Smooth p y) (hu : Smooth u y) (n i) :
    Smooth (S.flux n p u i) y :=
  ContDiffAt.sum fun w _ => (hu.word w).pair S (hp.mv S hu (hu.word w) i)

theorem pd_pair (hu : Smooth u y) (hv : Smooth v y) (i) :
    pd i (fun x => S.B (u x) (v x)) y =
      S.B (v y) (pd i u y) + S.B (u y) (pd i v y) := by
  have h : Smooth (fun x => S.B (u x)) y := S.B.contDiff.contDiffAt.comp _ hu
  rw [pd_clm_apply h.diff hv.diff, pd_clm_comp _ hu.diff, S.energy.1]

theorem pd_e (hu : Smooth u y) (n i) :
    pd i (S.e n u) y = ∑ w ∈ words _ n, 2 * S.B (pds w u y) (pd i (pds w u) y) := by
  unfold e
  rw [pd_fun_sum (fun w _ => ((hu.word w).pair S (hu.word w)).diff)]
  simp only [S.pd_pair (hu.word _) (hu.word _), two_mul]

theorem pd_z (hu : Smooth u y) (n i) :
    pd i (S.z n u) y = ∑ w ∈ words _ n, 2 * S.B (S.g (pds w u y)) (S.g (pd i (pds w u) y)) := by
  unfold z
  have h w := (hu.word w).g_map S
  rw [pd_fun_sum (fun w _ => ((h w).pair S (h w)).diff)]
  simp only [S.pd_pair (h _) (h _), two_mul, pd_clm_comp _ (hu.word _).diff]

theorem pd_flux (hp : Smooth p y) (hu : Smooth u y) (n i j) :
    pd j (S.flux n p u i) y = ∑ w ∈ words _ n,
      (2 * S.B (pds w u y) (S.mat p u i y (pd j (pds w u) y)) +
        S.B (pds w u y) (pd j (S.mat p u i) y (pds w u y))) := by
  unfold flux
  have h w := hp.mv S hu (hu.word w) i
  rw [pd_fun_sum (fun w _ => ((hu.word w).pair S (h w)).diff)]
  refine sum_congr rfl fun w _ => ?_
  have hs : IsSym S.B (S.mat p u i y) := S.sym _ _
  rw [S.pd_pair (hu.word w) (h w), pd_clm_apply (hp.mat_smooth S hu i).diff
    (hu.word w).diff, map_add, hs]
  rarith

def balance (n : ℕ) (p : Y → P) (u : Y → E) (y : Y) :=
  pd 0 (S.e n u) y - ∑ i, pd i.succ (S.flux n p u i) y

theorem identity (hp : Smooth p y) (hu : Smooth u y) (n) :
    S.balance n p u y - S.reaction n u y =
      ∑ w ∈ words _ n, (2 * S.B (pds w u y) (S.err p u (pds w u) y) -
        ∑ i, S.B (pds w u y) (pd i.succ (S.mat p u i) y (pds w u y))) := by
  simp only [balance, S.pd_e hu, S.pd_flux hp hu, reaction]
  rw [sum_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_add_distrib, ← mul_sum, ← map_sum, err, map_sub, map_sub, op]
  rarith

end

theorem word_le {w : List (Fin 4)} (hw : w.length ≤ n) (u y) :
    ‖pds w u y‖ ≤ Real.sqrt (S.e n u y) := by
  refine Real.le_sqrt_of_sq_le ((S.coercive _).trans ?_)
  exact single_le_sum (f := fun v => S.B (pds v u y) (pds v u y))
    (fun _ _ => S.energy.nonneg _) (mem_words.mpr hw)

theorem jnorm_le {u y} (hu : Smooth u y) (n) :
    jnorm n u y ≤ 4 ^ n * Real.sqrt (S.e n u y) := by
  have h := jnorm_le_of_pds (hu.cd n) fun _ hw => S.word_le hw u y
  norm_num at h
  exact h

/-- One spatial derivative costs raising the truncation by one. -/
theorem pd_e_le {u y} (hu : Smooth u y) (n i) :
    |pd i (S.e n u) y| ≤
      ((words (Fin 4) n).card * (2 * ‖S.B‖)) * S.e (n+1) u y := by
  rw [pd_e _ hu, mul_assoc]
  rw [← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun w hw => ?_)
  replace hw := mem_words.mp hw
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc, ← Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (S.B.le_opNorm₂ ..).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (mul_le_mul (S.word_le (hw.trans n.le_succ) u y)
    (S.word_le (w := i::w) (Nat.succ_le_succ hw) u y)
    (norm_nonneg _) (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt (S.nonneg ..)).le

/-! ## Differential inequalities -/

variable {M : ℝ}

/-- A solution point with parameter jets bounded.
`M` also bounds decay. -/
structure Here (n : ℕ) (M : ℝ) (p : Y → P) (u : Y → E) (y : Y) : Prop where
  cp : Smooth p y
  cu : Smooth u y
  sol : ∀ᶠ z in 𝓝 y, S.At p u z
  param : jnorm n p y ≤ M
  decay : rho y ≤ M

section

variable {S} {p : α → Y → P} {u : α → Y → E} {x : α → Y}
  (h : ∀ a, S.Here n M (p a) (u a) (x a))

include h

theorem family_param : Simple x n p 1 :=
  simple_iff.mpr ⟨fun a => (h a).cp.cd n, top_one fun a => by
    rw [Real.norm_of_nonneg (jnorm_nonneg ..)]
    exact (h a).param⟩

theorem family_rho : (fun a => rho (x a)) =O[⊤] (1 : α → ℝ) :=
  top_one fun a => by rw [Real.norm_of_nonneg (rho_pos _).le]; exact (h a).decay

end

theorem pair_bound {v w : α → E} {r s : α → ℝ}
    (hv : v =O[⊤] r) (hw : w =O[⊤] s) :
    (fun a => S.B (v a) (w a)) =O[⊤] (r*s) :=
  app_bound ((S.B.isBigO_comp ..).trans hv) hw

structure Start (n : ℕ) (M : ℝ) where
  p : Y → P
  u : Y → E
  x : Y
  here : S.Here n M p u x
  r : ℝ
  hs : jnorm n (u ∘ tx (x 0)) (sp x) ≤ r
  le : r ≤ 1

theorem start [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (n : ℕ) (M : ℝ) :
    ∃ C > 0, ∀ {p u y}, S.Here n M p u y →
      ∀ {δ}, jnorm n (u ∘ tx (y 0)) (sp y) ≤ δ → δ ≤ 1 →
        S.e n u y + 2 * S.z n u y ≤ C * δ^2 := by
  let r : S.Start n M → ℝ := Start.r
  have hr : r =O[⊤] (1 : S.Start n M → ℝ) := top_one fun a => by
    rw [Real.norm_of_nonneg ((jnorm_nonneg ..).trans a.hs)]
    exact a.le
  have w := S.initial (fun a => a.here.cp) (fun a => a.here.cu) (fun a => a.here.sol)
    (family_param Start.here) (family_rho Start.here) hr Start.hs
  have he : (fun a => S.e n (Start.u a) a.x + 2 * S.z n a.u a.x) =O[⊤] (r*r) := by
    refine IsBigO.add (IsBigO.fun_sum fun v hv => ?_)
      ((IsBigO.fun_sum fun v hv => ?_).const_mul_left 2)
    · exact S.pair_bound (w v (mem_words.mp hv)) (w v (mem_words.mp hv))
    · have b := (S.g.isBigO_comp ..).trans (w v (mem_words.mp hv))
      exact S.pair_bound b b
  obtain ⟨C,hC,h⟩ := extract he (fun _ => mul_self_nonneg _)
  exact ⟨_, hC, fun h0 _ hs hl => by
    rw [pow_two]
    exact (Real.le_norm_self _).trans (h ⟨_,_,_,h0,_,hs,hl⟩)⟩

/-- Include the low-order bootstrap and a sign parameter
(for the short backward interval). -/
structure Test (n k : ℕ) (M : ℝ) where
  p : Y → P
  u : Y → E
  x : Y
  here : S.Here n M p u x
  β : ℝ
  low : jnorm k u x ≤ β
  pos : 0 < β
  le : β ≤ 1
  σ : ℝ
  small : |σ-1| ≤ M * rho x

namespace Test

variable {k : ℕ}

variable {S}

def U (a : S.Test n k M) := Real.sqrt (S.e n a.u a.x)

theorem U_sq (a : S.Test n k M) : U a * U a = S.e n a.u a.x :=
  Real.mul_self_sqrt (S.nonneg ..)

def r (a : S.Test n k M) := min (U a) a.β
def b (a : S.Test n k M) := rho a.x + a.β

theorem b_lower (a : S.Test n k M) : rho a.x ≤ b a :=
  le_add_of_nonneg_right a.pos.le

theorem b_pos (a : S.Test n k M) : 0 < b a :=
  (rho_pos _).trans_le a.b_lower

/-- Loss `max 1 (U/β)` turns the low-order budget `r` into
the full energy scale `U`. -/
def Q : Frame (S.Test n k M) (Fin 4) :=
  ⟨x, k, fun a => max 1 (a.U / a.β), fun _ => le_max_left ..⟩

local notation "T" => S.Test n k M

theorem high : r * Q.L = (U : T → ℝ) := by
  funext a
  simp only [r, Q, Pi.mul_apply]
  rcases le_total a.U a.β with h|h
  · rw [min_eq_left h, max_eq_left ((div_le_one a.pos).mpr h), mul_one]
  · rw [min_eq_right h, max_eq_right ((one_le_div a.pos).mpr h), mul_div_cancel₀ _ a.pos.ne']

theorem reg (hn : n ≤ 2*k) : Reg S Q n p u r (b : T → ℝ) where
  cp a := a.here.cp
  cu a := a.here.cu
  sol a := a.here.sol
  hp :=
    jet_of_jnorm hn (fun a => a.here.cp.cd _) (simple_iff.mp (family_param here)).2
  hu := by
    refine ⟨hn, fun a => a.here.cu.cd _, fun w hw => ?_⟩
    unfold Frame.cost
    split
    · rename_i h
      exact .of_norm_le fun a => le_min (S.word_le hw _ _)
        ((norm_pds_le_jnorm (a.here.cu.cd k) h).trans a.low)
    · rw [high]
      exact .of_norm_le fun _ => S.word_le hw _ _
  one := top_one fun a => by
    rw [Real.norm_of_nonneg a.b_pos.le]
    exact add_le_add a.here.decay a.le
  rb := .of_norm_le fun a => by
    rw [r, U, Real.norm_of_nonneg (le_min (Real.sqrt_nonneg _) a.pos.le)]
    exact (min_le_right ..).trans (le_add_of_nonneg_left (rho_pos _).le)
  Rb := .of_norm_le fun a => by
    rw [R, Real.norm_of_nonneg (rho_pos _).le]
    exact a.b_lower

theorem high_cost (s : T → ℝ) (m) : Q.cost (s*r) m =O[⊤] (s*U) := by
  rw [← high, ← mul_assoc]
  exact Q.high _ _

theorem word {w} (hw : w ∈ words (Fin 4) n) :
    (fun a : T => pds w a.u a.x) =O[⊤] U :=
  .of_norm_le fun _ => S.word_le (mem_words.mp hw) _ _

theorem react : (fun a : T => S.reaction n a.u a.x) =O[⊤] (U*U) :=
  IsBigO.fun_sum fun _ hw =>
    (S.pair_bound (word hw) ((S.D.isBigO_comp ..).trans (word hw))).const_mul_left 2

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (hn : n ≤ 2*k)
include hn

theorem fl (i) : (fun a : T => S.flux n a.p a.u i a.x) =O[⊤] (U*U) := by
  refine IsBigO.fun_sum fun w hw => S.pair_bound (word hw) ?_
  rw [← one_mul (U : T → ℝ)]
  exact app_bound ((reg hn).mat_one i).val (word hw)

theorem zd : (fun a : T => pd 0 (S.z n a.u) a.x) =O[⊤] (R Q*(U*U)) := by
  simp only [S.pd_z (here _).cu]
  rw [mul_left_comm]
  refine IsBigO.fun_sum fun w hw => (S.pair_bound ((S.g.isBigO_comp ..).trans (word hw)) ?_).const_mul_left 2
  exact ((reg hn).distinguished (mem_words.mp hw)).trans (high_cost ..)

theorem grad (h1 : 1 ≤ n) (i j) :
    (fun a : T => pd j (S.mat a.p a.u i) a.x) =O[⊤] b := by
  have h := ((reg (M := M) (S := S) hn).mat_coeff i).bound [j] h1
  rw [List.length_singleton, Q.low _ (show 1 ≤ k from by omega)] at h
  refine h.congr_left fun a => ?_
  simp only [pds_cons, pds_nil, Q]
  rw [pd_fun_sub (a.here.cp.mat_smooth S a.here.cu i).diff (differentiableAt_const _),
    pd_const, sub_zero]

theorem rem (h1 : 1 ≤ n) :
    (fun a : T => S.balance n a.p a.u a.x - S.reaction n a.u a.x) =O[⊤] (b*(U*U)) := by
  simp only [S.identity (here _).cp (here _).cu]
  rw [mul_left_comm]
  refine IsBigO.fun_sum fun w hw =>
    ((S.pair_bound (word hw) ?_).const_mul_left 2).sub (IsBigO.fun_sum fun i _ => ?_)
  · exact ((reg hn).comm (mem_words.mp hw)).trans (high_cost ..)
  · exact S.pair_bound (word hw) (app_bound (grad hn h1 i i.succ) (word hw))

theorem signed (h1 : 1 ≤ n) :
    (fun a : T => a.σ * S.balance n a.p a.u a.x - S.reaction n a.u a.x)
      =O[⊤] (b*(U*U)) := by
  have h : (fun a : T => S.balance n a.p a.u a.x) =O[⊤] (U*U) := by
    have bo : (b*(U*U) : T → ℝ) =O[⊤] (U*U) :=
      ((reg hn).one.mul (isBigO_refl ..)).congr_right fun _ => one_mul _
    exact (((rem hn h1).trans bo).add react).congr_left fun _ => sub_add_cancel ..
  have hs : (fun a : T => a.σ - 1) =O[⊤] R Q :=
    .of_bound M (.of_forall fun a => by
      rw [R, Real.norm_of_nonneg (rho_pos _).le]; exact a.small)
  refine (((hs.trans (reg hn).Rb).mul h).add (rem hn h1)).congr_left fun _ => ?_
  rarith

end Test

theorem extractLarge {f r : α → ℝ} (hf : f =O[⊤] r) (hr : ∀ a, 0 ≤ r a) :
    ∀ᶠ K in atTop, ∀ a, |f a| ≤ K * r a := by
  obtain ⟨C,-,h⟩ := extract hf hr
  filter_upwards [eventually_ge_atTop C] with K hK a
  exact (h a).trans (mul_le_mul_of_nonneg_right hK (hr a))

end System

/-- Pointwise energy laws. `d` is damping strength. `K` bounds speeds
and error coefficients. `β` bounds the low derivatives of the solution.
`σ` allows flipping the time orientation on a bounded slab. -/
structure Laws (d K β σ : ℝ) (e z : Y → ℝ) (f : Fin 3 → Y → ℝ) (y : Y) : Prop where
  nonneg : 0 ≤ e y
  flux (i) : |f i y| ≤ K * e y
  main : σ * (pd 0 e y - ∑ i, pd i.succ (f i) y) ≤
    d * (z y - e y) + K * ((rho y + β) * e y)
  distinguished : |pd 0 z y| ≤ K * (rho y * e y)

namespace System

theorem laws {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (S : System P E) {k} (h1 : 1 ≤ n) (hn : n ≤ 2*k) (M : ℝ) :
    ∃ d > 0, ∃ K > 0, ∀ {p u y}, S.Here n M p u y →
      ∀ {β}, 0 < β → β ≤ 1 → jnorm k u y ≤ β →
        ∀ {σ}, |σ-1| ≤ M * rho y →
          Laws d K β σ (S.e n u) (S.z n u) (S.flux n p u) y := by
  obtain ⟨d,hd,hd'⟩ := S.dissipate
  have z := extractLarge (Test.zd (S := S) (M := M) hn)
    (fun _ => mul_nonneg (rho_pos _).le (mul_self_nonneg _))
  have e := extractLarge (Test.signed (S := S) (M := M) hn h1)
    (fun a => mul_nonneg a.b_pos.le (mul_self_nonneg _))
  have f := eventually_all.mpr (fun i => extractLarge (Test.fl (S := S) (M := M) hn i)
    (fun _ => mul_self_nonneg _))
  obtain ⟨K,hK,fK,zK,eK⟩ := ((eventually_gt_atTop 0).and (f.and (z.and e))).exists
  simp only [Pi.mul_apply, Test.U_sq] at fK zK eK
  refine ⟨_, hd, _, hK, ?_⟩
  intro p u y h β hβ hβ1 low σ hs
  let a : S.Test n k M := ⟨p,u,y,h,β,low,hβ,hβ1,σ,hs⟩
  refine ⟨S.nonneg .., fun i => fK i a, ?_, zK a⟩
  exact (sub_le_iff_le_add'.mp (abs_le.mp (eK a)).2).trans (add_le_add_left (hd' ..) _)

end System

/-! ## Local averaging

The spatial energy integrals here are localized on a fixed
large spatial scale with exponential tails. In a periodic setting
there is a convenient realization of such averages using just
one-dimensional integrals around each axis, in turn. Integration by
parts along an axis then easy; this serves both to control the flux
terms and to obtain pointwise estimates from the averages.
-/

variable {I : Set ℝ}

def ray (i : Fin 3) (t : ℝ) : Y := Pi.single i.succ t

theorem time_ray (y : Y) (i t) : (y + ray i t) 0 = y 0 := by
  rw [Pi.add_apply, ray, Pi.single_eq_of_ne i.succ_ne_zero.symm, add_zero]

theorem mem_ray {y : Y} (hy : y ∈ slab I) (i t) : y + ray i t ∈ slab I := by
  rwa [mem_slab, time_ray]

theorem simple_ray (i t) : ray i t = t • ray i 1 := by
  ext j; simp [ray, Pi.single_apply]

def Per {F : Type} (I : Set ℝ) (L : ℝ) (f : Y → F) : Prop :=
  ∀ y ∈ slab I, ∀ i, f (y + ray i L) = f y

theorem Per.word {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Y → F} {L} (hf : Per I L f) (ho : IsOpen I) (w) :
    Per I L (pds w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    intro y hy i
    have e : (fun x => pds w f (x + ray i L)) =ᶠ[𝓝 y] pds w f :=
      ((isOpen_slab ho).eventually_mem hy).mono fun x hx => ih x hx i
    rw [pds_cons, pd, pd, ← fderiv_comp_add_right, e.fderiv_eq]

namespace Blur

open Stable.System MeasureTheory

local notation "Fieldℝ" => Y → ℝ

def OK (I : Set ℝ) (f : Fieldℝ) : Prop := ∀ y ∈ slab I, Smooth f y

variable {f g : Fieldℝ}

namespace OK

theorem const (c) : OK I (fun _ => c) := fun _ _ => contDiffAt_const

theorem zero : OK I 0 := const 0

theorem add (hf : OK I f) (hg : OK I g) : OK I (f + g) :=
  fun y hy => (hf y hy).add (hg y hy)

theorem sub (hf : OK I f) (hg : OK I g) : OK I (f - g) :=
  fun y hy => (hf y hy).sub (hg y hy)

theorem smul (hf : OK I f) (c : ℝ) : OK I (c • f) :=
  fun y hy => contDiffAt_const.smul (hf y hy)

theorem neg (hf : OK I f) : OK I (-f) :=
  fun y hy => (hf y hy).neg

theorem d (hf : OK I f) (i) : OK I (pd i f) :=
  fun y hy => (hf y hy).pd_smooth _

end OK

/-- Markov averaging, preserving smoothness, local to the
time slice. -/
structure Kernel (I : Set ℝ) (L : ℝ) (T : Fieldℝ →ₗ[ℝ] Fieldℝ) : Prop where
  ok {u} : OK I u → OK I (T u)
  per {u} : Per I L u → Per I L (T u)
  comm {u y} : OK I u → y ∈ slab I → ∀ j, pd j (T u) y = T (pd j u) y
  const (c) : T (fun _ => c) = fun _ => c
  mono {u v y} : OK I u → OK I v → y ∈ slab I →
    (∀ x : Y, x 0 = y 0 → u x ≤ v x) → T u y ≤ T v y

variable {L : ℝ} {y : Y}

theorem same {x : Y} (hy : y ∈ slab I) (e : x 0 = y 0) : x ∈ slab I := by rwa [mem_slab, e]

namespace Kernel

variable {T : Fieldℝ →ₗ[ℝ] Fieldℝ}

theorem congr (h : Kernel I L T) (hf : OK I f) (hg : OK I g) (hy : y ∈ slab I)
    (e : ∀ x : Y, x 0 = y 0 → f x = g x) :
    T f y = T g y :=
  le_antisymm (h.mono hf hg hy (fun x hx => (e x hx).le))
    (h.mono hg hf hy (fun x hx => (e x hx).ge))

theorem abs (h : Kernel I L T) (hf : OK I f) (hg : OK I g) (hy : y ∈ slab I)
    (b : ∀ x : Y, x 0 = y 0 → |f x| ≤ g x) :
    |T f y| ≤ T g y := by
  refine abs_le.mpr ⟨?_, h.mono hf hg hy (fun _ e => (abs_le.mp (b _ e)).2)⟩
  simpa using h.mono hg.neg hf hy (fun _ e => (abs_le.mp (b _ e)).1)

theorem nonneg (h : Kernel I L T) (hf : OK I f) (hy : y ∈ slab I)
    (b : ∀ x : Y, x 0 = y 0 → 0 ≤ f x) :
    0 ≤ T f y := by simpa using h.mono OK.zero hf hy b

theorem comp {S} (h : Kernel I L T) (h' : Kernel I L S) :
    Kernel I L (T.comp S) where
  ok hf := h.ok (h'.ok hf)
  per hf := h.per (h'.per hf)
  comm hf hy j := (h.comm (h'.ok hf) hy j).trans <|
    h.congr ((h'.ok hf).d j) (h'.ok (hf.d j)) hy (fun _ e => h'.comm hf (same hy e) j)
  const c := by rw [LinearMap.comp_apply, h'.const, h.const]
  mono hf hg hy b := h.mono (h'.ok hf) (h'.ok hg) hy fun _ e =>
    h'.mono hf hg (same hy e) fun _ e' => b _ (e'.trans e)

end Kernel

/-- Extend the interval integral (on continuous functions)
linearly, so averages are total linear maps. -/
theorem exists_int (L : ℝ) :
    ∃ T : (ℝ → ℝ) →ₗ[ℝ] ℝ, ∀ f, Continuous f → T f = ∫ t in (0:ℝ)..L, f t := by
  let C : Submodule ℝ (ℝ → ℝ) :=
    { carrier := {f | Continuous f}
      add_mem' := Continuous.add
      zero_mem' := continuous_const
      smul_mem' := fun c _ h => continuous_const.smul h }
  have hi (f : C) : IntervalIntegrable f.val volume 0 L :=
    Continuous.intervalIntegrable f.property _ _
  let B : C →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ t in (0:ℝ)..L, f.val t
      map_add' := fun f g => intervalIntegral.integral_add (hi f) (hi g)
      map_smul' := fun c f => intervalIntegral.integral_smul c f.val }
  obtain ⟨T,h⟩ := B.exists_extend
  exact ⟨T, fun f hf => DFunLike.congr_fun h ⟨f, hf⟩⟩

def arg (i : Fin 3) (s : ℝ) (y : Y) (t : ℝ) := y + ray i (s*t)

theorem arg_cd (i s) : ContDiff ℝ ∞ (Function.uncurry (arg i s)) := by
  have h : ContDiff ℝ ∞ (ray i) := by
    rw [funext (simple_ray i)]
    exact contDiff_id.smul contDiff_const
  exact contDiff_fst.add (h.comp (contDiff_const.mul contDiff_snd))

def weight (L k t : ℝ) :=
  k / (1 - Real.exp (-k * L)) * Real.exp (-k*t)

theorem weight_cd (L k) : ContDiff ℝ ∞ (weight L k) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).exp

def path (L k : ℝ) (i : Fin 3) (s : ℝ) (f : Fieldℝ) (y : Y) (t : ℝ) :=
  weight L k t * f (arg i s y t)

def resolv (L k : ℝ) (i : Fin 3) (s : ℝ) : Fieldℝ →ₗ[ℝ] Fieldℝ where
  toFun f y := (exists_int L).choose (path L k i s f y)
  map_add' f g := by
    funext y; rw [Pi.add_apply, ← map_add]; congr 1
    funext t; simp [path, mul_add]
  map_smul' c f := by
    funext y; rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]; congr 1
    funext t; simp [path]; exact mul_left_comm ..

section

variable (L) (k : ℝ) (i : Fin 3) (s : ℝ)

theorem path_cd (hf : OK I f) (hy : y ∈ slab I) (t) :
    ContDiffAt ℝ ∞ (Function.uncurry (path L k i s f)) (y,t) :=
  ((weight_cd L k).comp contDiff_snd).contDiffAt.mul
    ((show Smooth f (Function.uncurry (arg i s) (y,t)) from hf _ (mem_ray hy _ _)).comp _ (arg_cd i s).contDiffAt)

theorem path_cts (hf : OK I f) (hy : y ∈ slab I) :
    Continuous (path L k i s f y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (path_cd L k i s hf hy t).continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem resolv_eq (hf : OK I f) (hy : y ∈ slab I) :
    resolv L k i s f y = ∫ t in (0:ℝ)..L, path L k i s f y t :=
  (exists_int L).choose_spec _ (path_cts L k i s hf hy)

theorem resolv_event (ho : IsOpen I) (hf : OK I f) (hy : y ∈ slab I) :
    resolv L k i s f =ᶠ[𝓝 y] (fun x => ∫ t in (0:ℝ)..L, path L k i s f x t) :=
  ((isOpen_slab ho).eventually_mem hy).mono fun _ hx => resolv_eq L k i s hf hx

theorem resolv_ok (ho : IsOpen I) (hf : OK I f) :
    OK I (resolv L k i s f) :=
  fun _ hy =>
    (contDiffAt_const.integral contDiffAt_const
      (fun t _ => path_cd L k i s hf hy t) (by simp)).congr_of_eventuallyEq
      (resolv_event L k i s ho hf hy)

theorem resolv_comm (ho : IsOpen I) (hf : OK I f) (hy : y ∈ slab I) (j) :
    pd j (resolv L k i s f) y = resolv L k i s (pd j f) y := by
  let D x t := weight L k t • fderiv ℝ f (arg i s x t)
  have hc x (hx : x ∈ slab I) t : ContinuousAt (Function.uncurry D) (x,t) := by
    have h : Smooth f (Function.uncurry (arg i s) (x,t)) := hf _ (mem_ray hx _ _)
    exact ((weight_cd L k).comp contDiff_snd).continuous.continuousAt.smul
      ((h.fderiv_right (m := ∞) (by simp)).continuousAt.comp
        (arg_cd i s).continuous.continuousAt)
  have hd : Continuous (D y) := continuous_iff_continuousAt.mpr fun t =>
    (hc y hy t).comp (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨K,hk,hk',hK⟩ := exists_compact_subset (isOpen_slab ho) hy
  rw [mem_interior_iff_mem_nhds] at hk'
  obtain ⟨C,hC⟩ := (hk.prod (isCompact_uIcc (a := 0) (b := L))).exists_bound_of_continuousOn
    (f := Function.uncurry D) fun z hz => (hc _ (hK hz.1) z.2).continuousWithinAt
  have e : HasFDerivAt (fun x => ∫ t in (0:ℝ)..L, path L k i s f x t)
      (∫ t in (0:ℝ)..L, D y t) y := by
    refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := D) (bound := fun _ => C) hk'
      (mem_of_superset hk' fun x hx => (path_cts L k i s hf (hK hx)).aestronglyMeasurable)
      ((path_cts L k i s hf hy).intervalIntegrable _ _) hd.aestronglyMeasurable
      (.of_forall fun t ht x hx => hC (x,t) ⟨hx, uIoc_subset_uIcc ht⟩)
      (continuous_const.intervalIntegrable _ _)
      (.of_forall fun t _ x hx => ?_)
    have hx' : Smooth f (arg i s x t) := hf _ (mem_ray (hK hx) _ _)
    unfold arg at hx'
    exact (hx'.diff.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const _)).const_smul (weight L k t)
  rw [(resolv_event L k i s ho hf hy).pd_eq, pd, e.fderiv,
    ContinuousLinearMap.intervalIntegral_apply (hd.intervalIntegrable _ _),
    resolv_eq L k i s (hf.d j) hy]
  rfl

end

variable {k : ℝ} (hL : 0 < L) (hk : 0 < k)
include hL hk

theorem weight_gap : 0 < 1 - Real.exp (-k * L) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hk) hL))

/-- Resolvent identity by integrating a total derivative. -/
theorem resolv_id (i : Fin 3) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hf : OK I f) (hp : Per I L f) (hy : y ∈ slab I) :
    resolv L k i s (f - (s/k) • pd i.succ f) y = f y := by
  let D := 1 - Real.exp (-k*L)
  have hD : D ≠ 0 := (weight_gap hL hk).ne'
  let g t := (-D⁻¹ * Real.exp (-k*t)) * f (arg i s y t)
  let u := f - (s/k) • pd i.succ f
  have hu : OK I u := hf.sub ((hf.d _).smul _)
  have hd t : HasDerivAt g (path L k i s u y t) t := by
    have ha : HasDerivAt (arg i s y) (s • ray i 1) t := by
      unfold arg
      rw [show (fun t => y + ray i (s*t)) = (fun t => y + (s*t) • ray i 1) from
        funext fun t => congrArg _ (simple_ray i _)]
      simpa using (((hasDerivAt_id' t).const_mul s).smul_const (ray i 1)).const_add y
    have h : Smooth f (arg i s y t) := hf _ (mem_ray hy _ _)
    refine (((((hasDerivAt_id' t).const_mul (-k)).exp).const_mul _).mul
      (h.diff.hasFDerivAt.comp_hasDerivAt _ ha)).congr_deriv ?_
    rw [map_smul]
    simp only [Function.comp_apply, path, u, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, weight, pd]
    change (_ + _ * (s * _)) = k / D * _ * _
    rw [ray, div_eq_mul_inv]
    rarith [mul_div_cancel₀ s hk.ne' *
      (D⁻¹ * Real.exp (-k*t) * fderiv ℝ f (arg i s y t) (Pi.single i.succ 1))]
  have a0 : arg i s y 0 = y := by simp [arg, ray]
  have aL : f (arg i s y L) = f y := by
    rcases hs with rfl | rfl
    · rw [arg, one_mul, hp y hy]
    · rw [arg, ← hp _ (mem_ray hy i (-1 * L)) i]
      rw [simple_ray, simple_ray i L]
      simp
  rw [resolv_eq L k i s hu hy, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hd t) ((path_cts _ _ _ _ hu hy).intervalIntegrable _ _)]
  unfold g
  rw [aL, a0, mul_zero, Real.exp_zero]
  unfold D at hD ⊢
  rarith [inv_mul_cancel₀ hD * f y]

variable (ho : IsOpen I) (i : Fin 3)
include ho

theorem resolv_kernel {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Kernel I L (resolv L k i s) where
  ok := resolv_ok L k i s ho
  per {f} hf y hy j := by
    change (exists_int L).choose _ = (exists_int L).choose _
    congr 1
    funext t
    rw [path, path, arg, arg, add_right_comm, hf _ (mem_ray hy _ _)]
  comm := resolv_comm L k i s ho
  const c := by
    have e (y : Y) := resolv_id hL hk i hs (OK.const (I := univ) c)
      (fun _ _ _ => rfl) (y := y) trivial
    have z : pd i.succ (fun _ : Y => c) = 0 := funext fun _ => pd_const c
    simp only [z, smul_zero, sub_zero] at e
    exact funext e
  mono {f g y} hf hg hy b := by
    rw [resolv_eq L k i s hf hy, resolv_eq L k i s hg hy]
    apply intervalIntegral.integral_mono hL.le
      ((path_cts _ _ _ _ hf hy).intervalIntegrable _ _)
      ((path_cts _ _ _ _ hg hy).intervalIntegrable _ _)
    intro t
    have hw : 0 < weight L k t :=
      mul_pos (div_pos hk (weight_gap hL hk)) (Real.exp_pos _)
    exact mul_le_mul_of_nonneg_left (b (arg i s y t) (time_ray ..)) hw.le

def axis (L k : ℝ) (i : Fin 3) : Fieldℝ →ₗ[ℝ] Fieldℝ :=
  (2⁻¹ : ℝ) • (resolv L k i 1 + resolv L k i (-1))

omit hL hk ho in
theorem axis_eq (f y) : axis L k i f y =
    2⁻¹ * (resolv L k i 1 f y + resolv L k i (-1) f y) := rfl

theorem axis_kernel : Kernel I L (axis L k i) := by
  have p := resolv_kernel hL hk ho i (.inl rfl)
  have n := resolv_kernel hL hk ho i (.inr rfl)
  refine ⟨fun hf => ((p.ok hf).add (n.ok hf)).smul (2⁻¹ : ℝ), ?_, ?_, ?_, ?_⟩
  · intro f hf y hy j
    rw [axis_eq, axis_eq, p.per hf y hy, n.per hf y hy]
  · intro f y hf hy j
    change pd j ((2⁻¹ : ℝ) • (resolv L k i 1 f + resolv L k i (-1) f)) y = _
    rw [pd_const_smul, pd_add (p.ok hf y hy).diff (n.ok hf y hy).diff,
      p.comm hf hy, n.comm hf hy]
    rfl
  · intro c; funext y
    rw [axis_eq, p.const, n.const]; rarith
  · intro f g y hf hg hy b
    rw [axis_eq, axis_eq]
    exact mul_le_mul_of_nonneg_left (add_le_add (p.mono hf hg hy b) (n.mono hf hg hy b))
      (by norm_num)

/-- Integrating by parts. -/
theorem axis_pd (hf : OK I f) (hg : OK I g) (hp : Per I L f) (hy : y ∈ slab I)
    (b : ∀ x : Y, x 0 = y 0 → |f x| ≤ g x) :
    |axis L k i (pd i.succ f) y| ≤ k * axis L k i g y := by
  have bp := (resolv_kernel hL hk ho i (.inl rfl)).abs hf hg hy b
  have bn := (resolv_kernel hL hk ho i (.inr rfl)).abs hf hg hy b
  have r s (hs : s = 1 ∨ s = -1) :
      s * resolv L k i s (pd i.succ f) y = k * (resolv L k i s f y - f y) := by
    have e := resolv_id hL hk i hs hf hp hy
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [sub_eq_iff_eq_add'.mpr (sub_eq_iff_eq_add.mp e), ← mul_assoc,
      mul_div_cancel₀ _ hk.ne']
  have rp := r _ (.inl rfl)
  have rn := r _ (.inr rfl)
  rw [axis_eq, axis_eq, abs_le]
  rw [abs_le] at bp bn
  constructor
  · rarith [rp, rn, bp.1 * hk, bn.2 * hk]
  · rarith [rp, rn, bp.2 * hk, bn.1 * hk]

theorem axis_lower (hf : OK I f) (hg : OK I g) (hp : Per I L f) (hy : y ∈ slab I)
    (b : ∀ x : Y, x 0 = y 0 → f x + k⁻¹ * |pd i.succ f x| ≤ g x) :
    f y ≤ axis L k i g y := by
  have h s (hs : s = 1 ∨ s = -1) : f y ≤ resolv L k i s g y := by
    rw [← resolv_id hL hk i hs hf hp hy]
    refine (resolv_kernel hL hk ho i hs).mono (hf.sub ((hf.d i.succ).smul _)) hg hy
      (fun x e => le_trans ?_ (b x e))
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs with rfl | rfl
    · rarith [neg_le_abs (pd i.succ f x) * inv_pos.mpr hk]
    · rarith [le_abs_self (pd i.succ f x) * inv_pos.mpr hk]
  rw [axis_eq]
  rarith [h _ (.inl rfl), h _ (.inr rfl)]

def avg (L k : ℝ) : List (Fin 3) → Fieldℝ →ₗ[ℝ] Fieldℝ
  | [] => LinearMap.id
  | j::l => (axis L k j).comp (avg L k l)

theorem kernel (l) : Kernel I L (avg L k l) := by
  induction l with
  | nil => exact ⟨id, id, fun _ _ _ => rfl, fun _ => rfl, fun _ _ _ b => b _ rfl⟩
  | cons j _ h => exact (axis_kernel hL hk ho j).comp h

theorem avg_pd {l} (hi : i ∈ l) (hf : OK I f) (hg : OK I g)
    (hp : Per I L f) (hy : y ∈ slab I) (b : ∀ x : Y, x 0 = y 0 → |f x| ≤ g x) :
    |avg L k l (pd i.succ f) y| ≤ k * avg L k l g y := by
  induction l generalizing y with
  | nil => simp at hi
  | cons j l ih =>
    have a := axis_kernel hL hk ho j
    have t := kernel hL hk ho l
    simp only [avg, LinearMap.comp_apply]
    rcases List.mem_cons.mp hi with rfl|hi
    · have e : axis L k i (pd i.succ (avg L k l f)) y =
          axis L k i (avg L k l (pd i.succ f)) y :=
        a.congr ((t.ok hf).d _) (t.ok (hf.d _)) hy fun _ e => t.comm hf (same hy e) _
      rw [← e]
      exact axis_pd hL hk ho i (t.ok hf) (t.ok hg) (t.per hp) hy fun _ e =>
        t.abs hf hg (same hy e) fun _ e' => b _ (e'.trans e)
    · have h := a.abs (t.ok (hf.d i.succ)) ((t.ok hg).smul k) hy (fun _ e =>
        ih hi (same hy e) fun _ e' => b _ (e'.trans e))
      rwa [map_smul] at h

def box (L k : ℝ) := avg L k [0,1,2]

theorem box_kernel : Kernel I L (box L k) := kernel hL hk ho _

/-- When averaged energy dominates twice the distinguished part,
damping absorbs the small terms; this and the distinguished
inequality are estimates on whichever component is larger. -/
theorem max_diff {d K σ} (hd : 0 < d) (hK : 0 < K) (hs : |σ| = 1)
    (hsmall : 4*K*k ≤ d/2)
    {u v : Fieldℝ} {p : Fin 3 → Fieldℝ}
    (hu : OK I u) (hv : OK I v) (hp : ∀ j, OK I (p j))
    (per : ∀ j, Per I L (p j)) (hy : y ∈ slab I)
    (h : ∀ x : Y, x 0 = y 0 → Laws d K k σ u v p x) :
    let T := box L k
    (2 * T v y ≤ T u y →
      σ * pd 0 (T u) y ≤ 2 * K * rho y * T u y) ∧
    (T u y ≤ 2 * T v y →
      σ * pd 0 (T v) y ≤ 2 * K * rho y * T v y) := by
  intro T
  have t : Kernel I L T := box_kernel hL hk ho
  have hr := rho_pos y
  have re {x : Y} (e : x 0 = y 0) : rho x = rho y := congrArg decay e
  have nn := t.nonneg hu hy fun _ e => (h _ e).nonneg
  have sign (x : ℝ) : σ*x ≤ |x| := by simpa [abs_mul, hs] using le_abs_self (σ*x)
  constructor
  · intro cmp
    have hs' : OK I (∑ j, pd j.succ (p j)) := by
      simp only [Fin.sum_univ_three]
      exact (((hp _).d _).add ((hp _).d _)).add ((hp _).d _)
    have main := t.mono (((hu.d 0).sub hs').smul σ)
      (((hv.sub hu).smul d).add ((hu.smul (rho y + k)).smul K)) hy (fun x e => by
        rw [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, ← re e]
        exact (h _ e).main)
    simp only [map_smul, map_sub, map_add, map_sum, Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      smul_eq_mul, Finset.sum_apply] at main
    have flux : σ * ∑ j, T (pd j.succ (p j)) y ≤ 3 * (k * (K * T u y)) := by
      rw [Finset.mul_sum]
      apply le_trans (Finset.sum_le_sum (g := fun _ => k * (K * T u y)) _) (by simp)
      intro j _
      have e : |T (pd j.succ (p j)) y| ≤ k * T (K • u) y :=
        avg_pd hL hk ho j (by fin_cases j <;> simp) (hp j) (hu.smul _) (per j) hy
          fun _ h' => (h _ h').flux j
      rw [map_smul] at e
      exact (sign _).trans e
    rw [t.comm hu hy]
    rarith [main, flux, cmp * hd, hsmall * nn, nn * hK * hr]
  · intro cmp
    have e := t.abs (hv.d 0) ((hu.smul (rho y)).smul K) hy (fun x e => by
      rw [← re e]; exact (h _ e).distinguished)
    simp only [map_smul, Pi.smul_apply, smul_eq_mul] at e
    rw [t.comm hv hy]
    rarith [(sign _).trans e, cmp * hK * hr]

end Blur

/-! ## Scalar comparison -/

/-- Grönwall applied to an envelope, with integrable coefficient.
At each point we need just a supporting function from below
satisfying the differential inequality. -/
theorem compare {a b K D M : ℝ} {F : ℝ → ℝ} (hK : 0 < K)
    (hc : ContinuousOn F (uIcc a b))
    (ha : F a ≤ D) (hD : 0 ≤ D)
    (hM : decay a ≤ M) (hM' : decay b ≤ M)
    (h : ∀ x ∈ uIcc a b, ∀ σ : ℝ, |σ| = 1 → 0 ≤ σ * (x-a) →
      ∃ f f' , f x = F x ∧ (∀ t ∈ uIcc a b, f t ≤ F t) ∧ HasDerivAt f f' x ∧
        σ * f' ≤ 2 * K * decay x * F x) :
    F b ≤ Real.exp (24*K*M) * D := by
  obtain ⟨σ,hs,hx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ uIcc a b, 0 ≤ σ * (x-a) := by
    rcases le_total a b with hab|hab
    · rw [uIcc_of_le hab]; exact ⟨_, .inl rfl, fun _ e => by rarith [e.1]⟩
    · rw [uIcc_of_ge hab]; exact ⟨_, .inr rfl, fun _ e => by rarith [e.2]⟩
  let w t := Real.exp (24*K*σ*(decay t - decay b))
  have wp t : 0 < w t := Real.exp_pos _
  have wd t : HasDerivAt w (w t * (24*K*σ*(-decay t / 8))) t :=
    (((decay_deriv t).sub_const (decay b)).const_mul (24*K*σ)).exp
  have wc : ContinuousOn w (uIcc a b) := fun t _ => (wd t).continuousAt.continuousWithinAt
  obtain ⟨x,hx',m⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc (wc.mul hc)
  have hh : F b ≤ w x * F x := by simpa [w] using m right_mem_uIcc
  apply hh.trans
  rcases eq_or_ne x a with rfl | ne
  · apply le_trans (mul_le_mul_of_nonneg_left ha (wp _).le)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hD
    rcases hs with hs|hs <;> rw [hs]
    · rarith [hK * hM, hK * decay_pos b]
    · rarith [hK * hM', hK * decay_pos x]
  rcases le_or_gt (F x) 0 with h0|h0
  · exact (mul_nonpos_of_nonneg_of_nonpos (wp _).le h0).trans (by positivity)
  exfalso
  obtain ⟨f,f',e,hf,hd,q⟩ := h x hx' σ (by rcases hs with rfl|rfl <;> simp) (hx _ hx')
  have l : IsMaxOn (w*f) (uIcc a b) x := by
    intro y hy
    change w y * f y ≤ w x * f x
    rw [e]
    exact (mul_le_mul_of_nonneg_left (hf y hy) (wp y).le).trans (m hy)
  have d := l.isLocalMaxOn.hasFDerivWithinAt_nonpos
    ((wd x).mul hd).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((convex_uIcc a b).segment_subset hx' left_mem_uIcc))
  rw [e] at d
  change (a-x) * _ ≤ 0 at d
  have sp : 0 < σ * (x-a) := lt_of_le_of_ne (hx _ hx') (Ne.symm (mul_ne_zero
    (by rcases hs with rfl|rfl <;> norm_num) (sub_ne_zero.mpr ne)))
  rcases hs with rfl|rfl <;>
    rarith [d, q * sp * wp x, sp * wp x * hK * decay_pos x * h0]

namespace Blur

theorem estimate {L a k M d K D : ℝ} (hL : 0 < L) (ho : IsOpen I)
    (hc : I.OrdConnected) (ha : a ∈ I) (hM : ∀ t ∈ I, decay t ≤ M)
    (hk : 0 < k) (hd : 0 < d) (hK : 0 < K) (hsmall : 4*K*k ≤ d/2)
    {u v : Y → ℝ} {p : Fin 3 → Y → ℝ}
    (hu : OK I u) (hv : OK I v) (hp : ∀ j, OK I (p j))
    (per : ∀ j, Per I L (p j))
    (h : ∀ y ∈ slab I, ∀ σ : ℝ, |σ| = 1 → 0 ≤ σ * (y 0 - a) →
      Laws d K k σ u v p y)
    (hD : 0 ≤ D) (hi : ∀ y : Y, y 0 = a → u y ≤ D ∧ 2 * v y ≤ D)
    (y) (hy : y ∈ slab I) :
    box L k u y ≤ Real.exp (24*K*M) * D := by
  let T := box L k
  have t : Kernel I L T := box_kernel hL hk ho
  let r s := tx s (sp y)
  have re (s) : r s 0 = s := rfl
  have hm {s} (hs : s ∈ uIcc a (y 0)) : r s ∈ slab I := hc.uIcc_subset ha hy hs
  let U := T u ∘ r
  let V := T v ∘ r
  have ud s hs : HasDerivAt U (pd 0 (T u) (r s)) s :=
    hasDerivAt_tx_left ((t.ok hu) _ (hm hs)).diff
  have vd s hs : HasDerivAt V (pd 0 (T v) (r s)) s :=
    hasDerivAt_tx_left ((t.ok hv) _ (hm hs)).diff
  let F s := max (U s) (2 * V s)
  have e : r (y 0) = y := tx_sp y
  have b : T u y ≤ F (y 0) :=
    (show T u y ≤ U (y 0) by simp only [U, Function.comp_apply, e, le_refl]).trans (le_max_left ..)
  refine b.trans (compare hK ?_ ?_ hD (hM _ ha) (hM _ hy) ?_)
  · intro s hs
    exact ContinuousAt.continuousWithinAt ((ud s hs).continuousAt.max
      (continuousAt_const.mul (vd s hs).continuousAt))
  · have b1 := t.mono hu (OK.const D) (hm left_mem_uIcc) (fun _ e => (hi _ e).1)
    have b2 := t.mono (hv.smul 2) (OK.const D) (hm left_mem_uIcc) (fun _ e => (hi _ e).2)
    rw [t.const] at b1
    rw [t.const, map_smul] at b2
    exact max_le b1 b2
  · intro s hs σ n ns
    obtain ⟨mu,mv⟩ := max_diff hL hk ho hd hK n hsmall hu hv hp per (hm hs)
      (fun x e => h x (same (hm hs) e) _ n (by rwa [e, re]))
    rcases le_total (2 * V s) (U s) with le|le
    · rw [show F s = U s from max_eq_left le]
      exact ⟨_, _, rfl, fun _ _ => le_max_left .., ud s hs, mu le⟩
    · rw [show F s = 2 * V s from max_eq_right le]
      refine ⟨fun b => 2 * V b, _, rfl, fun _ _ => le_max_right .., (vd s hs).const_mul 2, ?_⟩
      have m : σ * pd 0 (T v) (r s) ≤ 2 * K * decay s * V s := mv le
      rarith [m]

end Blur

/-! ## Uniform improvement of the solution bootstrap -/

namespace System

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (S : System P E)

section

variable {u : Y → E} {p : Y → P} {L : ℝ}

theorem e_per (ho : IsOpen I) (hu : Per I L u) (n) : Per I L (S.e n u) := by
  intro y hy j
  simp only [e, hu.word ho _ y hy j]

theorem flux_per (ho : IsOpen I) (hp : Per I L p) (hu : Per I L u) (n i) :
    Per I L (S.flux n p u i) := by
  intro y hy j
  simp only [flux, mat, state, rho, hu.word ho _ y hy j, time_ray,
    hu y hy j, hp y hy j]

end

theorem extract_point {β : ℝ} (hb : 0 < β) (l : List (Fin 3)) (n : ℕ) :
    ∃ C > 0, ∀ {I L u}, IsOpen I → 0 < L →
      (∀ x ∈ slab I, Smooth u x) → Per I L u →
      ∀ y ∈ slab I, S.e n u y ≤ C * Blur.avg L β l (S.e (n+l.length) u) y := by
  induction l generalizing n with
  | nil =>
    exact ⟨1, one_pos, fun _ _ _ _ _ _ => by rw [one_mul]; exact le_rfl⟩
  | cons i l ih =>
    obtain ⟨C,hC,h⟩ := ih (n+1)
    let c := 1 + β⁻¹ * ((words (Fin 4) n).card * (2 * ‖S.B‖))
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c*C, mul_pos hc hC, ?_⟩
    intro I L u ho hL hu hp y hy
    rw [List.length_cons, show n + (l.length+1) = n+1+l.length by omega]
    rw [Blur.avg, LinearMap.comp_apply, ← smul_eq_mul, ← Pi.smul_apply, ← map_smul]
    have he m : Blur.OK I (S.e m u) := fun x hx => S.smooth_e (hu x hx) m
    apply Blur.axis_lower hL hb ho i (he _)
      (((Blur.kernel hL hb ho l).ok (he _)).smul _) (S.e_per ho hp _) hy
    intro x hx
    replace hx := Blur.same hy hx
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h ho hL hu hp _ hx) hc.le)
    unfold c
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add (S.mono n.le_succ u x)
      (mul_le_mul_of_nonneg_left (S.pd_e_le (hu _ hx) _ _) (by positivity))

structure Sol (I : Set ℝ) (L : ℝ) (p : Y → P) (u : Y → E) : Prop where
  smooth : ∀ y ∈ slab I, Smooth u y
  per : Per I L u
  sol : ∀ y ∈ slab I, S.At p u y

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- The uniform estimate, independent of the period and the top
of the slab. Lose three derivatives passing to pointwise bounds,
leaving seven in hand over the bootstrap order. -/
theorem energy_estimate (k : ℕ) (hk : 12 ≤ k) (a B : ℝ) :
    ∃ β > 0, ∃ C > 0,
      ∀ {I L}, IsOpen I → I.OrdConnected → a ∈ I → I ⊆ Ici (a-1) → 0 < L →
      ∀ {p}, CBall (k+10) (slab I) p B →
      (∀ y ∈ slab I, Smooth p y) → Per I L p →
      ∀ {u}, S.Sol I L p u → CBall k (slab I) u β →
      ∀ {δ}, δ ≤ 1 → CBall (k+10) univ (slice u a) δ →
        CBall (k+7) (slab I) u (C * δ) := by
  let M := max (max B (decay (a-1))) (2 / decay a)
  have bM : B ≤ M := le_max_of_le_left (le_max_left ..)
  have dM : decay (a-1) ≤ M := le_max_of_le_left (le_max_right ..)
  have pM : 0 < M := (decay_pos _).trans_le dM
  let n := k+10
  obtain ⟨d,hd,K,hK,laws⟩ := S.laws (k := k) (n := n) (by omega) (by omega) M
  obtain ⟨D,hD,start⟩ := S.start n M
  let β := min 1 ((d/2)/(4*K))
  have hb : 0 < β := by unfold β; positivity
  have small : 4*K*β ≤ d/2 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < 4*K)]
    exact min_le_right ..
  obtain ⟨H,hH,extract⟩ := S.extract_point hb [0,1,2] (k+7)
  let F := H * (Real.exp (24*K*M) * D)
  have hF : 0 < F := by unfold F; positivity
  refine ⟨β, hb, 4^(k+7) * Real.sqrt F, by positivity, ?_⟩
  intro I L ho hc ha hlo hL p bp cp pp u hu boot δ hδ init
  have dec x (hx : x ∈ I) : decay x ≤ M := (decay_anti (hlo hx)).trans dM
  have here x hx : S.Here n M p u x :=
    ⟨cp x hx, hu.smooth x hx, ((isOpen_slab ho).eventually_mem hx).mono hu.sol,
      (bp.bound x hx).trans bM, dec _ hx⟩
  have est (y) (hy : y ∈ slab I) :
      Blur.box L β (S.e n u) y ≤ Real.exp (24*K*M) * (D * δ^2) := by
    refine Blur.estimate hL ho hc ha dec hb hd hK small
      (fun x hx => S.smooth_e (hu.smooth x hx) n)
      (fun x hx => S.smooth_z (hu.smooth x hx) n)
      (fun i x hx => S.smooth_flux (cp x hx) (hu.smooth x hx) n i)
      (S.flux_per ho pp hu.per n) ?_ (by positivity) ?_ y hy
    · intro x hx σ hs q
      refine laws (here x hx) hb (min_le_left ..) (boot.bound x hx) ?_
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl | rfl
      · simpa using (mul_nonneg pM.le (rho_pos x).le)
      · norm_num
        exact le_trans ((div_le_iff₀ (decay_pos a)).mp (le_max_right ..))
          (mul_le_mul_of_nonneg_left (decay_anti (by rarith [q])) pM.le)
    · intro x hx
      have h := start (here x (by rwa [mem_slab, hx]))
        (by rw [hx]; exact init.bound _ trivial) hδ
      exact ⟨by rarith [h, S.z_nonneg n u x], by rarith [h, S.nonneg n u x]⟩
  have nd := init.nonneg
  refine ⟨by positivity, fun y hy => (hu.smooth y hy).cd _, fun y hy => ?_⟩
  have e : S.e (k+7) u y ≤ F * δ^2 := by
    rw [show F * δ^2 = H * (Real.exp (24*K*M) * (D * δ^2)) by simp only [F, mul_assoc]]
    exact (extract ho hL hu.smooth hu.per y hy).trans (mul_le_mul_of_nonneg_left (est y hy) hH.le)
  have r := Real.sqrt_le_sqrt e
  rw [Real.sqrt_mul hF.le, Real.sqrt_sq nd] at r
  rw [mul_assoc]
  exact (S.jnorm_le (hu.smooth y hy) _).trans (mul_le_mul_of_nonneg_left r (by positivity))

end System

end

open Filter Set PDE
open scoped Topology ContDiff FastInstances FastInstances.Normed

attribute [local irreducible] jnorm

local notation "X" => Fin 3 → ℝ
local notation "Y" => Fin 4 → ℝ

/-! ## The continuity method via small steps -/

theorem steps {G : ℝ → Prop} (h0 : G 0)
    (step : ∀ x : ℕ → ℝ, (∀ n, x n ∈ Icc (0:ℝ) 1) → (∀ n, G (x n)) →
      ∃ n, G (x n + 1/((n:ℝ)+1))) :
    G 1 := by
  by_contra h
  have bad (n : ℕ) : ∃ x ∈ Icc (0:ℝ) 1, G x ∧ ¬ G (x + 1/((n:ℝ)+1)) := by
    by_contra! hb
    have hp : 0 < (n:ℝ)+1 := by positivity
    have grid (m) (hm : m ≤ n+1) : G ((m:ℕ) / ((n:ℝ)+1)) := by
      induction m with
      | zero => simpa using h0
      | succ m ih =>
        have hl : m ≤ n+1 := by omega
        rw [Nat.cast_succ, add_div]
        exact hb _ ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast hl)⟩ (ih hl)
    have e := grid _ le_rfl
    rw [Nat.cast_add_one, div_self hp.ne'] at e
    exact h e
  choose x hx hx' bad using bad
  obtain ⟨n, hn⟩ := step x hx hx'
  exact bad n hn

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure TorusSolution (W : SymSystem P E) (I : Set ℝ) (a : ℝ) (p : Y → P)
    (d : X → E) (v : Y → E) : Prop where
  cd : ContDiffOn ℝ ∞ v (slab I)
  per : PerOn I v
  eqn : EqOn (W.resid p v) 0 (slab I)
  data : slice v a = d

theorem perturb [SymAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (W : SymSystem P E) (hdom : W.dom = univ)
    {a b t : ℝ} (ht : t ∈ Ioo a b) {k} (hk : 12 ≤ k)
    {p : Y → P} {d : X → E} {x : ℕ → ℝ} {v : ℕ → Y → E} {A B C ε : ℝ}
    (cp : ContDiffOn ℝ ∞ p (slab (Ioo a b))) (pp : PerOn (Ioo a b) p)
    (bp : CBall (k+6) (slab (Ioo a b)) p A)
    (cd : ContDiff ℝ ∞ d) (pd : IsPeriodic d) (bd : CBall (k+6) univ d B)
    (hv : ∀ n, TorusSolution W (Ioo a b) t p (x n • d) (v n))
    (bv : ∀ n, CBall (k+7) (slab (Ioo a b)) (v n) C)
    (he : 0 < ε) :
    ∃ n u, TorusSolution W (Ioo a b) t p ((x n + 1/((n:ℝ)+1)) • d) u ∧
      CBall k (slab (Ioo a b)) (u - v n) ε := by
  let m := k+6
  let I := Ioo a b
  have ho : IsOpen I := isOpen_Ioo
  have hm : 10 ≤ m := by omega
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have dn n : 0 ≤ δ n := by unfold δ; positivity
  have dt : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let K := Metric.closedBall (0 : P × E) (max A C)
  let d' n := (x n + δ n) • d
  have hd : OK (HBall m) atTop (fun n => d' n - slice (v n) t) δ := by
    refine ⟨max (2^m * B) 1, by positivity, .of_forall fun n => ?_⟩
    simpa only [d', (hv n).data, add_smul, add_sub_cancel_left] using!
      ((bd.hBall pd).smul (δ n)).mono (show |δ n| * (2^m * B) ≤ _ by
        rw [abs_of_nonneg (dn n), mul_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left ..) (dn n))
  have hg : OK (HFull m I) atTop (fun n => 0 - W.resid p (v n)) δ :=
    .of_eventually (.of_forall fun n =>
      ((HMixed.zero.mono (dn n)).congr ho fun y hy => by
        rw [Pi.sub_apply, (hv n).eqn hy, sub_self]; rfl))
  have pv (n) (y) (hy : y ∈ slab I) : (p y, v n y) ∈ K :=
    mem_closedBall_zero_iff.mpr (max_le_max (bp.norm_le hy) ((bv n).norm_le hy))
  obtain ⟨u,⟨M,_,bu⟩,hu⟩ := SymAPI.solve W hm ht (isCompact_closedBall _ _)
    (by rw [hdom]; exact subset_univ _)
    (.of_bound (.of_forall fun _ => bp.hFull ho pp))
    (.of_bound (.of_forall fun n => (bv n).hFull ho (hv n).per))
    (.of_forall pv) dt hd hg
  have hlim : Tendsto (fun n => 4^k * embConst * (M * δ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (dt.const_mul M).const_mul (4^k * embConst)
  obtain ⟨n,small,b,init,resid⟩ := ((hlim.eventually (ge_mem_nhds he)).and (bu.and hu)).exists
  change HFull m I (u n - v n) _ at b
  have b' := b.add (((bv n).lower (Nat.le_succ m)).hFull ho (hv n).per)
  rw [sub_add_cancel] at b'
  refine ⟨n, u n, ⟨?_, b'.perOn, resid, init⟩, (HFull.cBall b ho le_rfl).mono small⟩
  exact SymAPI.smooth W hm ht (bp.hFull ho pp) b'
    (by rw [hdom]; intros; trivial) cp
    (by rw [init]; exact contDiff_const.smul cd)
    (contDiffOn_const.congr resid)

/-! ## Rescaling space to unit period -/

def scale (L : ℝ) : Y →L[ℝ] Y :=
  (txCLE 3).toContinuousLinearMap.comp
    ((ContinuousLinearMap.proj 0).prod (L • spCLM 3))

theorem scale_eq (L y) : scale L y = tx (y 0) (L • sp y) := rfl

theorem scale_zero (L y) : scale L y 0 = y 0 := rfl

theorem scale_tx (L t x) : scale L (tx t x) = tx t (L • x) := by
  rw [scale_eq, tx_zero, sp_tx]

theorem desc {L : ℝ} (h : L ≠ 0) (y) : scale L (scale L⁻¹ y) = y := by
  rw [scale_eq L⁻¹, scale_tx, smul_inv_smul₀ h, tx_sp]

theorem asc {L : ℝ} (h : L ≠ 0) (y) : scale L⁻¹ (scale L y) = y := by
  rw [scale_eq L, scale_tx, inv_smul_smul₀ h, tx_sp]

def cost (k : ℕ) (L : ℝ) := max 1 ‖scale L‖ ^ k

theorem cost_pos (k L) : 0 < cost k L := pow_pos (by positivity) _

theorem scale_bound {k I} {u : Y → E} {C} (hu : CBall k (slab I) u C) (L) :
    CBall k (slab I) (u ∘ scale L) (cost k L * C) := hu.comp_clm (scale L)

theorem zero_pd {u : Y → E} {L y} (hu : DifferentiableAt ℝ u (scale L y)) :
    pd 0 (u ∘ scale L) y = pd 0 u (scale L y) := by
  rw [pd, fderiv_comp _ hu (scale L).differentiableAt, (scale L).fderiv,
    ContinuousLinearMap.comp_apply, ← tx_single_zero, scale_tx, smul_zero]
  rw [tx_single_zero]
  rfl

theorem space_scale (L : ℝ) (i : Fin 3) :
    scale L (Pi.single i.succ 1) = L • Pi.single i.succ 1 := by
  rw [← tx_single_succ, scale_tx, ← tx_smul, mul_zero]

theorem space_pd {u : Y → E} {L y} (hu : DifferentiableAt ℝ u (scale L y)) (i : Fin 3) :
    pd i.succ (u ∘ scale L) y = L • pd i.succ u (scale L y) := by
  rw [pd, fderiv_comp _ hu (scale L).differentiableAt, (scale L).fderiv,
    ContinuousLinearMap.comp_apply, space_scale, map_smul]
  rfl

theorem lattice (i : Fin 3) : ray i 1 = latt4 (Pi.single i 1) := by
  rw [ray, ← tx_single_succ, latt4]
  congr 1
  funext j
  simp [latt, Pi.single_apply]

theorem scale_per {F : Type} {u : Y → F} {I L} (h : L ≠ 0)
    (hp : PerOn I u) : Per I L (u ∘ scale L⁻¹) := by
  intro y hy i
  rw [Function.comp_apply, map_add, simple_ray, map_smul, ray, space_scale,
    smul_inv_smul₀ h, ← ray, lattice]
  exact hp.add_latt4 (show scale L⁻¹ y ∈ slab I from hy) _

def back (L : ℝ) (u : Y → E) := u ∘ scale L⁻¹

theorem back_scale {F : Type} (u : Y → F) {L} (h : L ≠ 0) :
    (u ∘ scale L) ∘ scale L⁻¹ = u :=
  funext fun y => congrArg u (desc h y)

def par (L : ℝ) (p : Y → P) (y : Y) := (rho y, p (scale L y))

def dat (L : ℝ) (d : X → E) (x : X) := d (L • x)

namespace System

variable (S : System P E)

def W (L : ℝ) : SymSystem (ℝ × P) E where
  dom := univ
  A i z := L⁻¹ • S.A i z
  F := S.F
  open_dom := isOpen_univ
  smooth_A i := ((contDiff_const (c := L⁻¹)).smul (S.smooth_A i)).contDiffOn
  smooth_F := S.smooth_F.contDiffOn
  sym := by
    refine ⟨_, S.energy, fun i z _ v w => ?_⟩
    rw [smul_apply, map_smul, smul_apply, smul_apply, map_smul, S.sym]

def Witness (I : Set ℝ) (L a : ℝ) (p : Y → P) (d : X → E) (r : ℝ) (v : Y → E) : Prop :=
  TorusSolution (S.W L) I a (par L p) (r • dat L d) v

theorem transfer {I L a p d r v} (ho : IsOpen I) (hl : L ≠ 0)
    (h : S.Witness I L a p d r v) :
    S.Sol I L p (back L v) ∧ slice (back L v) a = r • d := by
  have c (y) (hy : y ∈ slab I) : Smooth v (scale L⁻¹ y) :=
    h.cd.contDiffAt ((isOpen_slab ho).mem_nhds hy)
  refine ⟨⟨fun y hy => (c y hy).comp _ (scale L⁻¹).contDiff.contDiffAt, scale_per hl h.per, ?_⟩, ?_⟩
  · intro y hy
    have cy := (c y hy).diff
    have eq := h.eqn (show scale L⁻¹ y ∈ slab I from hy)
    have e : par L p (scale L⁻¹ y) = (rho y, p y) := by rw [par, desc hl]; rfl
    simp only [SymSystem.resid, W, e, smul_apply, Pi.zero_apply,
      add_zero, sub_eq_iff_eq_add'] at eq
    simp only [At, back, zero_pd cy, space_pd cy, map_smul]
    exact eq
  · funext x
    change v (scale L⁻¹ (tx a x)) = r • d x
    rw [scale_tx]
    simpa only [slice, Pi.smul_apply, dat, smul_inv_smul₀ hl] using congrFun h.data (L⁻¹ • x)

theorem trivial_solution {I L a p d} : S.Witness I L a p d 0 0 where
  cd := contDiffOn_const
  per := PerOn.const _
  eqn := by
    intro y _
    simp [SymSystem.resid, W, pd, S.eq_zero]
  data := by rw [zero_smul]; rfl

variable [SymAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

theorem periodic (k : ℕ) (hk : 12 ≤ k) (a B : ℝ) :
    ∃ C > 0, ∃ ε > 0, ∀ {b L}, a < b → 0 < L →
      ∀ {p d δ}, δ ≤ ε →
        ContDiff ℝ ∞ p → PerOn (Ioo (a-1) b) (p ∘ scale L) →
        CBall (k+10) (slab (Ioo (a-1) b)) p B →
        ContDiff ℝ ∞ d → IsPeriodic (dat L d) → CBall (k+10) univ d δ →
        ∃ u, S.Sol (Ioo (a-1) b) L p u ∧ slice u a = d ∧
          CBall (k+7) (slab (Ioo (a-1) b)) u (C * δ) := by
  obtain ⟨β,hβ,C,hC,estimate⟩ := S.energy_estimate k hk a B
  refine ⟨_, hC, min 1 (β / 2 / C), by positivity, ?_⟩
  intro b L hb hL p d δ hδ cp pp bp cd pe bd
  let I := Ioo (a-1) b
  have ho : IsOpen I := isOpen_Ioo
  have ha : a ∈ I := ⟨by rarith, hb⟩
  have per : Per I L p := by
    simpa only [back_scale _ hL.ne'] using scale_per hL.ne' pp
  obtain ⟨d1,d2⟩ := le_min_iff.mp hδ
  have sm : C * δ ≤ β/2 := by rw [mul_comm]; exact (le_div_iff₀ hC).mp d2
  let W := S.Witness I L a p d
  let boot (v : Y → E) := CBall k (slab I) (back L v) β
  have improve {r v} (hr : r ∈ Icc 0 1) (hv : W r v) (hb : boot v) :
      CBall (k+7) (slab I) (back L v) (C * δ) := by
    obtain ⟨sol,init⟩ := S.transfer ho hL.ne' hv
    refine estimate ho ordConnected_Ioo ha (fun _ h => h.1.le) hL bp
      (fun _ _ => cp.contDiffAt) per sol hb d1 ?_
    rw [init]
    exact (bd.smul r).mono (by rw [abs_of_nonneg hr.1]; rarith [hr.2 * bd.nonneg])
  suffices goal : ∃ v, W 1 v ∧ boot v by
    obtain ⟨v,hv,h⟩ := goal
    obtain ⟨sol,init⟩ := S.transfer ho hL.ne' hv
    exact ⟨_, sol, by simpa using init, improve (right_mem_Icc.mpr zero_le_one) hv h⟩
  refine steps (G := fun r => ∃ v, W r v ∧ boot v)
    ⟨0, S.trivial_solution, CBall.zero.mono hβ.le⟩ ?_
  intro x hx ex
  choose v hv bootv using ex
  have bv n : CBall (k+7) (slab I) (v n) (cost (k+7) L * (C * δ)) := by
    have e : back L (v n) ∘ scale L = v n :=
      funext fun y => congrArg _ (asc hL.ne' y)
    exact e ▸ scale_bound (improve (hx n) (hv n) (bootv n)) L
  -- Smooth parameter with bounded jets on unit torus by compactness.
  have cpar : ContDiff ℝ ∞ (par L p) := rho_cd.prodMk (cp.comp (scale L).contDiff)
  have ppar : PerOn I (par L p) := by
    refine PerOn.mk fun y hy n => ?_
    change (rho _, (p ∘ scale L) _) = (rho _, (p ∘ scale L) _)
    rw [pp.add_latt4 hy, rho, time_add_latt4]; rfl
  obtain ⟨_, bpar⟩ := ppar.exists_cBall (m := k+6) ho isCompact_Icc Ioo_subset_Icc_self
    (fun _ _ => cpar.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  let J := L • ContinuousLinearMap.id ℝ X
  have cdat : ContDiff ℝ ∞ (dat L d) := cd.comp J.contDiff
  have bdat := (bd.lower (show k+6 ≤ k+10 by omega)).comp_clm J
  have co := cost_pos k L⁻¹
  obtain ⟨n,u,wu,close⟩ := perturb (S.W L) rfl ha hk
    cpar.contDiffOn ppar bpar cdat pe bdat hv bv
    (show 0 < β / 2 / cost k L⁻¹ by positivity)
  have near : CBall k (slab I) (back L u - back L (v n)) (β/2) :=
    (scale_bound close L⁻¹).mono (mul_div_cancel₀ _ co.ne').le
  have h := near.add ((improve (hx n) (hv n) (bootv n)).lower (show k ≤ k+7 by omega))
  rw [sub_add_cancel] at h
  exact ⟨n, u, wu, h.mono (by rarith [sm])⟩

end System

/-! ## Periodization

Approximate finite-order functions by smooth periodic functions
with globally controlled derivative bounds. Mollify with control
on a compact cube, then precompose with a scaled sine wave in
each coordinate. -/

namespace Wrap

def freq (n : ℕ) := 1/((n:ℝ)+1)

theorem pos (n) : 0 < freq n := by unfold freq; positivity

theorem small (n) : freq n ≤ 1 := by
  exact one_div_le_one_div_of_le zero_lt_one (show 1 ≤ (n:ℝ)+1 by simp) |>.trans (by simp)

def length (n) := (freq n)⁻¹ * (2 * Real.pi)

theorem length_pos (n) : 0 < length n := mul_pos (inv_pos.mpr (pos n)) (by positivity)

def wave (n) (x : ℝ) := (freq n)⁻¹ * Real.sin (freq n * x)

theorem cd_wave {k} (n) : ContDiff ℝ k (wave n) :=
  contDiff_const.mul (contDiff_const.mul contDiff_id).sin

theorem tendsto_freq : Tendsto freq atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem tendsto_wave (x) : Tendsto (fun n => wave n x) atTop (𝓝 x) := by
  have ht : Tendsto freq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_freq, .of_forall fun n => (pos n).ne'⟩
  simpa [wave, Function.comp_def] using
    (((hasDerivAt_id' (0:ℝ)).mul_const x).sin.tendsto_slope_zero.comp ht)

theorem bound_wave (k n x) :
    jnorm k (fun y => wave n y - wave n x) x ≤ 1 := by
  have e : deriv (fun y => wave n y - wave n x) = fun y => Real.cos (freq n * y) := by
    funext y
    refine (((((hasDerivAt_id' y).const_mul (freq n)).sin.const_mul (freq n)⁻¹).sub_const
      (wave n x)).deriv.trans ?_)
    rw [mul_one, mul_comm _ (freq n), inv_mul_cancel_left₀ (pos n).ne']
  refine jnorm_le_iff.mpr fun i _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  cases i with
  | zero => simp
  | succ i =>
    rw [iteratedDeriv_succ', e, iteratedDeriv_comp_const_mul Real.contDiff_cos,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (pos n).le (small n))).trans
      (Real.abs_iteratedDeriv_cos_le_one ..)

variable {m : ℕ}

def φ (n : ℕ) (x : V m) (i : Fin m) := wave n (x i)

theorem tendsto (x : V m) : Tendsto (fun n => φ n x) atTop (𝓝 x) :=
  tendsto_pi_nhds.mpr fun i => tendsto_wave (x i)

theorem cd {k} (n) : ContDiff ℝ k (φ (m := m) n) :=
  contDiff_pi.mpr fun i => (cd_wave n).comp (contDiff_apply ℝ ℝ i)

theorem bound (k n) (x : V m) :
    jnorm k (fun y => φ n y - φ n x) x ≤ 1 := by
  refine (jnorm_pi_le_iff (((cd n).sub contDiff_const).contDiffAt) zero_le_one).mpr fun i => ?_
  let L : V m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z =>
    (norm_le_pi_norm z i).trans (one_mul _).ge
  refine (jnorm_comp_clm L (f := fun y => wave n y - wave n (L x))
    (((cd_wave n).sub contDiff_const).contDiffAt)).trans ?_
  rw [max_eq_left h, one_pow, one_mul]
  exact bound_wave ..

theorem image (n) (x : V m) : ‖φ n x‖ ≤ (freq n)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (inv_pos.mpr (pos n)).le).mpr fun i => ?_
  rw [φ, wave, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (pos _)]
  exact mul_le_of_le_one_right (inv_pos.mpr (pos n)).le (Real.abs_sin_le_one _)

def Repeats {F : Type} (n : ℕ) (f : V m → F) : Prop :=
  ∀ x y, (∀ i, ∃ j : ℤ, y i = x i + length n * j) → f y = f x

theorem repeats (n) : Repeats n (φ (m := m) n) := by
  intro x y h
  funext i
  obtain ⟨j,e⟩ := h i
  rw [φ, φ, e, wave, wave, mul_add, ← mul_assoc (freq n), length,
    mul_inv_cancel_left₀ (pos n).ne', mul_comm _ (j:ℝ), Real.sin_add_int_mul_two_pi]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem Repeats.par {n} {p : Y → P} (h : Repeats n p) (I) :
    PerOn I (p ∘ scale (length n)) := by
  intro t _ x j
  simp only [slice, Function.comp_apply, scale_tx]
  refine h _ _ fun i => ?_
  cases i using Fin.cases with
  | zero => exact ⟨0, by simp⟩
  | succ i =>
    refine ⟨j i, ?_⟩
    simp

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Repeats.dat {n} {d : X → E} (h : Repeats n d) :
    IsPeriodic (dat (length n) d) :=
  fun _ j => h _ _ fun i => ⟨j i, by simp [mul_add]⟩

def loss (k : ℕ) := (k.factorial:ℝ) * 2

theorem loss_pos (k) : 0 < loss k :=
  mul_pos (by exact_mod_cast k.factorial_pos) (by norm_num)

theorem approx [FiniteDimensional ℝ E] {k B} {f : V m → E} (hB : 0 < B)
    (hf : CBall k univ f B) :
    ∃ u : ℕ → V m → E, (∀ x, Tendsto (fun n => u n x) atTop (𝓝 (f x))) ∧
      (∀ n, ContDiff ℝ ∞ (u n)) ∧ (∀ n, Repeats n (u n)) ∧
      ∀ n, CBall k univ (u n) (loss k * B) := by
  obtain ⟨g,cg,tg,-⟩ := smoothApprox (n := k) hf.contDiff
  let K n := Metric.closedBall (0 : V m) (freq n)⁻¹
  have ex n : ∃ i ≥ n, CBall k (K n) (g i) (B+B) := by
    have h := (tg.sub_limit.mono (subset_univ (K n))).shrinks_cBall (k := k) le_rfl
      (isCompact_closedBall _ _) B hB
    obtain ⟨i, hi, bg⟩ := ((eventually_ge_atTop n).and h).exists
    exact ⟨i, hi, by simpa using bg.add (hf.restrict (subset_univ _))⟩
  choose s hs b using ex
  refine ⟨fun n => g (s n) ∘ φ n, ?_, fun n => (cg _).comp (cd _),
    fun n x y h => congrArg (g _) (repeats n x y h), ?_⟩
  · have ts : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_id
    exact fun x => (tg x trivial).tendsto.comp (ts.prodMk (tendsto x))
  · intro n
    refine ⟨(mul_pos (loss_pos _) hB).le,
      fun _ _ => (((cg _).of_le (WithTop.coe_le_coe.mpr le_top)).comp (cd _)).contDiffAt,
      fun x _ => ?_⟩
    let F y := φ n y - φ n x
    have bf : CBall k {x} F 1 :=
      ⟨zero_le_one, fun _ _ => ((cd _).sub contDiff_const).contDiffAt,
        by rintro _ rfl; exact bound ..⟩
    have h := (((b n).comp_add_right (φ n x)).comp bf (by
      rintro y _
      change φ n y - φ n x + φ n x ∈ K n
      rw [sub_add_cancel]
      exact mem_closedBall_zero_iff.mpr (image ..))).bound x rfl
    simpa only [Function.comp_def, F, sub_add_cancel, loss, mul_assoc, two_mul, max_self,
      one_pow, mul_one] using h

end Wrap

namespace System

theorem limit_eqn (S : System P E) {pn : ℕ → Y → P} {un : ℕ → Y → E} {p u} {y : Y}
    (hp : Tendsto (fun n => pn n y) atTop (𝓝 (p y)))
    (hu : TendsCAt 1 atTop un u y)
    (h : ∀ᶠ n in atTop, S.At (pn n) (un n) y) :
    S.At p u y := by
  have tz : Tendsto (fun n => state (pn n) (un n) y) atTop (𝓝 (state p u y)) :=
    (tendsto_const_nhds.prodMk_nhds hp).prodMk_nhds (hu.tendsto_apply tendsto_const_nhds)
  have td (i) : Tendsto (fun n => pd i (un n) y) atTop (𝓝 (pd i u y)) :=
    ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
      (((hu.fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds).prodMk_nhds
        tendsto_const_nhds)
  have top : Tendsto (fun n => S.op (pn n) (un n) (un n) y) atTop (𝓝 (S.op p u u y)) :=
    tendsto_finsetSum _ fun i _ =>
      ((continuous_fst.clm_apply continuous_snd).tendsto _).comp
        ((((S.smooth_A i).continuous.tendsto _).comp tz).prodMk_nhds (td i.succ))
  exact tendsto_nhds_unique_of_eventuallyEq (td 0)
    (top.add ((S.smooth_F.continuous.tendsto _).comp tz)) h

variable [SymAPI] [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

open Wrap

/-- Global existence and control for the stable system, general
data. The ten-derivative loss includes slack from the continuity
argument; no effort to minimize. -/
theorem solve (S : System P E) (k : ℕ) (hk : 12 ≤ k) (a : ℝ) {B : ℝ} (hB : 0 < B) :
    ∃ C > 0, ∃ ε > 0, ∀ {p d δ}, 0 < δ → δ ≤ ε →
      CBall (k+10) univ p B → CBall (k+10) univ d δ →
      ∃ u, CBall k (slab (Ioi (a-1))) u (C * δ) ∧
        slice u a = d ∧ ∀ y, a-1 < y 0 → S.At p u y := by
  let Q := loss (k+10)
  have hQ : 0 < Q := loss_pos _
  obtain ⟨C,hC,ε,he,solve⟩ := S.periodic k hk a (Q * B)
  refine ⟨C * Q, mul_pos hC hQ, ε / Q, div_pos he hQ, ?_⟩
  intro p d δ d0 d1 hp hd
  have d2 : Q * δ ≤ ε := by rw [mul_comm]; exact (le_div_iff₀ hQ).mp d1
  obtain ⟨pn,tp,cp,pp,bp⟩ := approx hB hp
  obtain ⟨dn,td,cd,pe,bd⟩ := approx d0 hd
  let b (n : ℕ) := a + ((n:ℝ)+1)
  have ha n : a ∈ Ioo (a-1) (b n) :=
    ⟨by rarith, by unfold b; simpa using (show 0 < (n:ℝ)+1 by positivity)⟩
  choose v sol init bv using fun n =>
    solve (ha n).2 (length_pos n) d2 (cp n) ((pp n).par _)
      ((bp n).restrict (subset_univ _)) (cd n) (pe n).dat (bd n)
  have tb : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let Ω := slab (Ioi (a-1))
  have mem (y : Y) (hy : y ∈ Ω) :
      ∀ᶠ n in atTop, y ∈ slab (Ioo (a-1) (b n)) :=
    (tb.eventually (eventually_gt_atTop (y 0))).mono fun _ h => ⟨hy,h⟩
  obtain ⟨u,s,hs,tu⟩ : ∃ u, ∃ s : ℕ → ℕ, StrictMono s ∧ TendsCOn k atTop (v ∘ s) u Ω := by
    apply TendsCOn.ascoli_seq
    intro y hy
    obtain ⟨t, ht⟩ := exists_gt (y 0)
    refine ⟨C * (Q * δ), ?_⟩
    filter_upwards [tendsto_fst.eventually (tb.eventually (eventually_gt_atTop t)),
      tendsto_snd.eventually ((isOpen_slab isOpen_Ioo).eventually_mem
        (show y ∈ slab (Ioo (a-1) t) from ⟨hy,ht⟩))]
      with z hz hz'
    have hz'' : z.2 ∈ slab (Ioo (a-1) (b z.1)) := ⟨hz'.1, hz'.2.trans hz⟩
    have b1 := (bv z.1).lower (show k+1 ≤ k+7 by omega)
    exact ⟨by simpa using b1.contDiffAt _ hz'', b1.bound _ hz''⟩
  have ts := hs.tendsto_atTop
  refine ⟨u, ⟨by positivity, fun y hy => (tu y hy).contDiffAt, ?_⟩, ?_, ?_⟩
  · intro y hy
    have t : Tendsto (fun i => jnorm k (v (s i)) y) atTop (𝓝 (jnorm k u y)) :=
      ((tu y hy).tendsto_jnorm le_rfl).comp (tendsto_id.prodMk tendsto_const_nhds)
    rw [mul_assoc]
    exact le_of_tendsto t ((ts.eventually (mem y hy)).mono fun i hi =>
      ((bv (s i)).lower (show k ≤ k+7 by omega)).bound _ hi)
  · funext x
    exact tendsto_nhds_unique_of_eventuallyEq
      ((tu (tx a x) (ha 0).1).tendsto_apply tendsto_const_nhds) ((td x).comp ts)
      (.of_forall fun i => congrFun (init (s i)) x)
  · intro y hy
    exact S.limit_eqn ((tp y).comp ts)
      ((tu y hy).of_le (by exact_mod_cast (show 1 ≤ k by omega)))
      ((ts.eventually (mem y hy)).mono fun i hi => (sol (s i)).sol y hi)

end System

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Stable
