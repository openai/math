module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.GAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cartan.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof.Table
import Mathlib.Tactic.ScopedNS

/-!
# Curvature transport constraints

Two uses of the tangential Yang–Mills equations on the cone (cf. CLK §NP).
The pullbacks in two tangent slots are already fixed by the shear. Bianchi
allows one to write the currents on tangent arguments using **only tangential
derivatives**, so vanishing currents reduce to transport of the remaining
curvature components. We prove uniqueness, and also verify the explicit
prescription of these components in `GAPI`, so the tangential constraints
will hold when preparing the changed data.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open scoped TangentTactic TensorLinear

open _root_.Set _root_.Filter News Cartan Dir
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

variable {p : V 4} {σ : News} {T : SkyFrame} {A : Conn} {z v : V 4 → V 4} {w : V 4 → ℝ}

/-! ## The tractor and spacetime connections

We do not assume we have chosen any extension of the conformal scale to
a neighborhood in spacetime. Round computations along the surface
are conveniently done with the following modification by a 1-form.
-/

def solder (A : Conn) (z f : V 4 → V 4) (p : V 4) :=
  evalOne (e (A (z p))) (f p)

def native (A : Conn) (z : V 4 → V 4) (s : Dir) (f : V 4 → V 4) (p : V 4) : V 4 :=
  tang s f p + (fun k =>
    ∑ i, ∑ j, Gamma A (z p) k i j * tang s z p i * f p j)

def rho (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ) (p : V 4) : V 4 :=
  fun i => -(w p * pair (T.Y p) (e (A (z p)) i))

def shiftConn (g : Mat 4 4) (r x y : V 4) : V 4 :=
  (r ⬝ᵥ x) • y + (r ⬝ᵥ y) • x - bil g x y • (g⁻¹ *ᵥ r)

def conn (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ)
    (s : Dir) (f : V 4 → V 4) (p : V 4) : V 4 :=
  native A z s f p + shiftConn (metric (A (z p))) (rho T A z w p) (tang s z p) (f p)

lemma cov_solder_aux {f : V 4 → V 4} (ha : Regular A ∞ (z p))
    (hz : ContDiffAt ℝ ∞ z p) (hf : ContDiffAt ℝ ∞ f p) (s : Dir) :
    cov A z s (solder A z f) p =
      evalOne (e (A (z p))) (tang s f p) +
      ∑ i, ∑ j, (tang s z p i * f p j) • D A (fun x => e (A x) j) (z p) i := by
  let E (j : Fin 4) (x : V 4) := e (A x) j
  have ce (j) : ContDiffAt ℝ ∞ (E j) (z p) := contDiffAt_pi.mp (cd_e ha.cd) j
  change cov A z s (fun x => ∑ j, f x j • E j (z x)) p =
    (∑ j, tang s f p j • E j (z p)) +
    ∑ i, ∑ j, (tang s z p i * f p j) • D A (E j) (z p) i
  unfold cov
  tangent_deriv (along := tang) (disch := cov_cd)
  simp_rw [fderiv_apply_eq_sum_pd]
  tensor_linear unfolding [D, pot, evalOne]

lemma cov_solder [GeometryAPI] {f : V 4 → V 4} (ha : Regular A ∞ (z p))
    (hk : K A (z p) = 0)
    (hz : ContDiffAt ℝ ∞ z p) (hf : ContDiffAt ℝ ∞ f p) (s : Dir) :
    cov A z s (solder A z f) p =
      evalOne (e (A (z p))) (native A z s f p) -
      bil (metric (A (z p))) (tang s z p) (f p) • Y (A (z p)) -
      bil (sch A (z p)) (tang s z p) (f p) • X := by
  rw [cov_solder_aux ha hz hf]
  simp_rw [GeometryAPI.D_e_of_K (ha.of_le (by decide)) hk]
  unfold toMetric
  tensor_linear unfolding [evalOne, bil, native, Gamma]

def asDir : Dir → Slot
| .time => .l
| .ang i => .e i

lemma tangent_arg (z v : V 4 → V 4) (s : Dir) :
    arg z v (asDir s) = tang s z := by cases s <;> rfl

def α (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ)
    (v : V 4 → V 4) (t : Slot) (p : V 4) :=
  w p * (rho T A z w p ⬝ᵥ arg z v t p)

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma repEq (s : Slot) (c : ℝ)
    (hc : vec T s p = w p • solder A z (arg z v s) p + c • X) :
    c = α T A z w v s p := by
  have hy : pair (T.Y p) (vec T s p) = 0 := by
    cases s with
    | l => exact h.b.YL
    | e i => exact h.b.YE i
    | n => exact h.b.YN
  calc
    _ = c * pair (T.Y p) (w p • X) := by rw [← h.ξ, Cartan.pair_comm, h.b.ξY, mul_one]
    _ = _ := by
      rw [hc] at hy
      tensor_linear unfolding [pair, bil, solder, evalOne, α, rho] [hy]

lemma rep' (s : Slot) :
    vec T s p = w p • solder A z (arg z v s) p + α T A z w v s p • X := by
  obtain ⟨c, e⟩ := h.rep s
  rw [← h.repEq s c e]
  exact e

lemma weight (s : Dir) :
    tang s w p = w p * (rho T A z w p ⬝ᵥ tang s z p) := by
  rw [← tangent_arg z v s]
  apply h.repEq (asDir s)
  cases s with
  | time => exact h.here.adapted.L
  | ang i => exact h.here.adapted.E i

lemma cd_arg (s : Slot) : ContDiffAt ℝ ∞ (arg z v s) p := by
  have := h.here.cdZ
  have := h.here.cdV
  cases s <;> dsimp [arg] <;> cov_cd

lemma cd_vec (s : Slot) : ContDiffAt ℝ ∞ (vec T s) p := by
  cases h.sm
  cases s <;> dsimp [vec] <;> cov_cd

lemma cd_solder (s : Slot) : ContDiffAt ℝ ∞ (solder A z (arg z v s)) p :=
  cd_evalOne (cd_e (h.reg.cd.comp p h.here.cdZ)) (h.cd_arg s)

lemma cd_α (s : Slot) : ContDiffAt ℝ ∞ (α T A z w v s) p := by
  have := h.cd_arg s
  have := h.here.cdW
  have := h.sm.cdY
  have : ContDiffAt ℝ ∞ (fun y => e (A (z y))) p := cd_e (h.reg.cd.comp p h.here.cdZ)
  unfold α rho
  cov_cd

lemma cov_vec (s : Dir) (t : Slot) :
    cov A z s (vec T t) p =
      tang s w p • solder A z (arg z v t) p +
      w p • cov A z s (solder A z (arg z v t)) p +
      (tang s (α T A z w v t) p • X +
       α T A z w v t p • evalOne (e (A (z p))) (tang s z p)) := by
  have := h.cd_vec t
  have := h.cd_solder t
  have := h.cd_α t
  have := h.here.cdW
  have ex : cov A z s (fun _ => X) p = evalOne (e (A (z p))) (tang s z p) := by
    simp [cov, tang]
    tensor_linear unfolding [pot, tang, evalOne, e]
  rw [cov_congr h.hp (h.near.mono fun _ h => rep' h t) (by cov_cd) (by cov_cd),
    cov_add (by cov_cd) (by cov_cd), cov_smul (by cov_cd) (by cov_cd),
    cov_smul (by cov_cd) (by cov_cd), ex]

lemma vec_y (s : Slot) : pair (vec T s p) (Y (A (z p))) = α T A z w v s p := by
  rw [h.rep']
  tensor_linear unfolding [pair, bil, solder, evalOne] [h.reg.good.basis.unit, h.reg.good.basis.orth_y']

lemma bridge [GeometryAPI] (hk : K A (z p) = 0) (s : Dir) (t r : Slot) :
    bil (bar A z w p) (arg z v r p) (conn T A z w s (arg z v t) p) =
      pair (vec T r p) (cov A z s (vec T t) p) := by
  rw [h.cov_vec, cov_solder h.reg hk h.here.cdZ (h.cd_arg t), h.weight]
  tensor_linear unfolding [pair, bil, conn, bar, shiftConn, α, solder, evalOne]
    [h.vecX r, h.vec_y r, h.test_pair r (tang s z p), h.test_pair r (arg z v t p),
     h.test_pair r (native A z s (arg z v t) p),
     Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.reg.good.det)]

variable [GeometryAPI] (hk : K A (z p) = 0)
include hk

lemma sp_conn (s : Dir) (t : Slot) :
    conn T A z w s (arg z v t) p =
      pair (T.N p) (cov A z s (vec T t) p) • pd 0 z p +
      pair (T.L p) (cov A z s (vec T t) p) • v p +
      ∑ i, pair (T.E i p) (cov A z s (vec T t) p) • da i z p := by
  refine (spacetime_expand h.slots.1 h.slots.2 _).symm.trans ?_
  have en := h.bridge hk s t .n
  have el := h.bridge hk s t .l
  have ee i := h.bridge hk s t (.e i)
  dsimp [arg, vec] at en el ee ⊢
  simp_rw [en, el, ee]

lemma par (s : Dir) : conn T A z w s (arg z v .l) p = 0 := by
  have hz : cov A z s (vec T .l) p = 0 := by
    cases s with
    | time => exact h.r.lL
    | ang i => exact h.r.eL i
  rw [h.sp_conn hk, hz]
  tensor_linear unfolding [pair, bil]

lemma parE (i : Fin 3) : conn T A z w time (arg z v (.e i)) p = 0 := by
  rw [h.sp_conn hk, vec, h.r.lE]
  tensor_linear unfolding [pair, bil]

lemma parN : conn T A z w time (arg z v .n) p = 0 := by
  rw [h.sp_conn hk, vec, h.r.lN]
  frame_linear h.b

lemma dE (i j : Fin 3) :
    conn T A z w (ang i) (arg z v (.e j)) p =
      -(sp p j • da i z p) - σ p i j • pd 0 z p := by
  rw [h.sp_conn hk, vec, h.r.eE]
  frame_linear h.b [pr_e h.slots.1, q_symm p]

lemma dN (i : Fin 3) :
    conn T A z w (ang i) (arg z v .n) p = ∑ j, σ p i j • da j z p := by
  rw [h.sp_conn hk, vec, h.r.eN]
  frame_linear h.b [pr_e h.slots.1]

end Trace

variable {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ}

lemma mark_of_config [GeometryAPI] (h : Trace T A z w v σ p)
    (hk : K A (z p) = 0) (hm : Matches A g Ω (z p) (T.L p)) :
    RoundAt g Ω z w v p ∧ ShearAt g z w v σ p := by
  obtain ⟨s, t⟩ := h.slots
  have barEq (x y) : bil (bar A z w p) x y =
      w p ^ 2 * bil (g (z p)) x y := by
    rw [hm.metric_eq]
    tensor_linear unfolding [bar, bil]
  constructor
  · refine ⟨h.pos, h.here.cdW, h.here.cdV, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ _; rw [← barEq, s.ee]
    · intro x
      rw [hm.scale_deriv]
      apply mul_left_cancel₀ h.pos.ne'
      rw [← mul_assoc, ← sq, ← barEq]
      exact (h.test_pair .l x).symm
    · apply mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne')
      rw [← barEq, t.vv, mul_zero]
    · intro i
      apply mul_left_cancel₀ (pow_ne_zero 2 h.pos.ne')
      rw [← barEq, t.ve, mul_zero]
    · rw [← barEq, t.vl]
  · refine ⟨h.here.angular, rho T A z w p ⬝ᵥ v p, fun i j => ?_⟩
    have e : native A z (ang i) (arg z v (.e j)) p = d₂ g z i j p := by
      unfold d₂ Coord.christApply
      rw [hm.christ_eq]
      rfl
    have d := h.dE hk i j
    unfold conn at d
    rw [e, tang_ang, arg, ← eq_sub_iff_add_eq] at d
    rw [← barEq, d]
    tensor_linear unfolding [bil, bar, shiftConn]
      [t.vl, t.ve, s.ee,
       Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.reg.good.det)]

lemma shear_unique {τ : News} (hp : p ∈ cyl)
    (hs : ShearAt g z w v σ p) (ht : ShearAt g z w v τ p) :
    σ p = τ p := by
  obtain ⟨s, a, ha⟩ := hs
  obtain ⟨t, b, hb⟩ := ht
  have he (i j) : σ p i j - τ p i j = (a - b) * q p i j := by tensor_linear [ha, hb]
  have hemi : a = b := by
    have z : ∑ i, (a - b) * q p i i = 0 := by
      have st : ∑ i, σ p i i = 0 := s.trace
      have tt : ∑ i, τ p i i = 0 := t.trace
      tensor_linear [he => [2], st, tt]
    rwa [← Finset.mul_sum, q_trace hp, mul_eq_zero, or_iff_left two_ne_zero, sub_eq_zero] at z
  tensor_linear [he, hemi]

/-! ## Current and Bianchi -/

/-- Weyl shift of the spacetime connection. -/
def delta (g : Mat 4 4) (r : V 4) (k i j : Fin 4) :=
  r i * (1 : Mat 4 4) k j + r j * (1 : Mat 4 4) k i - g i j * (g⁻¹ *ᵥ r) k

def nab (A : Conn) (x r : V 4) (i j k : Fin 4) :=
  nablaF A x i j k -
  (∑ l, delta (metric (A x)) r l i j • F A x l k) -
  (∑ l, delta (metric (A x)) r l i k • F A x j l)

lemma nab_div {x : V 4} (hg : Good (A x)) (r : V 4) (k : Fin 4) :
    (∑ i, ∑ j, (metric (A x))⁻¹ i j • nab A x r i j k) = ym A x k := by
  have sy : (metric (A x)).IsSymm := isSymm_gram _
  tensor_linear unfolding [nab, delta, ym, gInv]
    [sy, sy.inv, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg.det), F_antisymm A x]

lemma nab_cyc [YMAPI] {x : V 4} (ha : Regular A ∞ x) (r : V 4) (i j k : Fin 4) :
    nab A x r i j k + nab A x r j k i + nab A x r k i j = 0 := by
  have sy : (metric (A x)).IsSymm := isSymm_gram _
  have d (a b c) : delta (metric (A x)) r a b c = delta (metric (A x)) r a c b := by
    tensor_linear unfolding [delta] [sy]
  tensor_linear unfolding [nab]
    [YMAPI.bianchi (ha.of_le (by decide)), d, F_antisymm A x]

lemma nab_flip {x : V 4} (ha : Regular A ∞ x) (r : V 4) (i j k : Fin 4) :
    nab A x r i j k = -nab A x r i k j := by
  have d : pd i (fun y => F A y j k) x = pd i (fun y => -F A y k j) x := by
    rw [show (fun y => F A y j k) = fun y => -F A y k j from funext fun _ => F_antisymm ..]
  have : ContDiffAt ℝ ∞ (F A) x := cd_F ha.cd
  tangent_deriv (disch := cov_cd) at d
  tensor_linear unfolding [nab, nablaF] [F_antisymm A x, d]

def dR (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (w : V 4 → ℝ)
    (v : V 4 → V 4) (p : V 4) (s t u : Slot) :=
  ∑ i, ∑ j, ∑ k, (arg z v s p i * arg z v t p j * arg z v u p k) •
    nab A (z p) (rho T A z w p) i j k

@[expose] public def covAd (A : Conn) (z : V 4 → V 4) (s : Dir) (f : V 4 → Mat 6 6) (p : V 4) :=
  tang s f p + pot A z s p * f p - f p * pot A z s p

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma dR_flip (s t u : Slot) :
    dR T A z w v p s t u = -dR T A z w v p s u t := by
  tensor_linear unfolding [dR] [nab_flip h.reg (rho T A z w p)]

lemma dR_cyc [YMAPI] (s t u : Slot) :
    dR T A z w v p s t u + dR T A z w v p t u s + dR T A z w v p u s t = 0 := by
  tensor_linear unfolding [dR] [nab_cyc h.reg (rho T A z w p)]

lemma current (s : Slot) :
    evalOne (ym A (z p)) (arg z v s p) = w p ^ 2 •
      (dR T A z w v p .l .n s + dR T A z w v p .n .l s +
        ∑ i, dR T A z w v p (.e i) (.e i) s) := by
  dsimp [dR, arg]
  tensor_linear unfolding [evalOne] [nab_div h.reg.good (rho T A z w p) => [1], h.inverse]

lemma cdF : ContDiffAt ℝ ∞ (F A) (z p) := cd_F h.reg.cd

lemma cdR (s t : Slot) : ContDiffAt ℝ ∞ (R A z v s t) p := by
  have := h.cd_arg
  have := h.cdF
  have := h.here.cdZ
  unfold R field evalTwo
  cov_cd

lemma dR_compute (s : Dir) (t u : Slot) :
    dR T A z w v p (asDir s) t u =
      covAd A z s (R A z v t u) p -
      field A (z p) (conn T A z w s (arg z v t) p) (arg z v u p) -
      field A (z p) (arg z v t p) (conn T A z w s (arg z v u) p) := by
  have := h.cdF
  have := h.here.cdZ
  have := h.cd_arg
  unfold covAd R field evalTwo dR
  tangent_deriv (along := tang) (disch := cov_cd)
  simp_rw [fderiv_apply_eq_sum_pd, tangent_arg]
  tensor_linear unfolding [pot, evalOne, nab, delta, nablaF, conn, native, shiftConn, bil]

lemma flux (s : Slot) : ∑ i, sp p i • R A z v s (.e i) p = 0 := by
  dsimp [R, arg]
  tensor_linear unfolding [field, evalTwo] [da_tangent z h.hp]

variable [GeometryAPI] (hk : K A (z p) = 0)
include hk

public lemma currentL :
    evalOne (ym A (z p)) (pd 0 z p) = -(w p ^ 2 •
      (covAd A z time (R A z v .l .n) p +
        ∑ i, covAd A z (ang i) (R A z v .l (.e i)) p)) := by
  refine (h.current .l).trans ?_
  have e (i) : dR T A z w v p (.e i) .l (.e i) =
      covAd A z (ang i) (R A z v .l (.e i)) p + sp p i • R A z v .l (.e i) p := by
    refine (h.dR_compute (ang i) ..).trans ?_
    rw [h.par hk, h.dE hk]
    dsimp [R, arg]
    tensor_linear unfolding [field, evalTwo] [F_antisymm A (z p)]
  have l := h.dR_compute time .l .n
  rw [h.par hk, h.parN hk, asDir] at l
  tensor_linear unfolding [field, evalTwo]
    [l, h.dR_flip .l .n .l, h.dR_flip .n .l .l, fun i => h.dR_flip (.e i) (.e i) .l, e, h.flux .l]

public lemma currentE [YMAPI] (i : Fin 3) :
    evalOne (ym A (z p)) (da i z p) = w p ^ 2 •
      ((2 : ℝ) • covAd A z time (R A z v .n (.e i)) p +
        covAd A z (ang i) (R A z v .l .n) p +
        (∑ j, covAd A z (ang j) (R A z v (.e j) (.e i)) p) -
        (2 : ℝ) • ∑ j, σ p i j • R A z v .l (.e j) p) := by
  have d (j) : dR T A z w v p (.e j) (.e j) (.e i) =
      covAd A z (ang j) (R A z v (.e j) (.e i)) p -
      sp p j • R A z v (.e i) (.e j) p +
      σ p j j • R A z v .l (.e i) p -
      σ p j i • R A z v .l (.e j) p := by
    refine (h.dR_compute (ang j) ..).trans ?_
    rw [h.dE hk, h.dE hk]
    dsimp [R, arg]
    tensor_linear unfolding [field, evalTwo] [F_antisymm A (z p)]
  have e : dR T A z w v p (.e i) .l .n =
      covAd A z (ang i) (R A z v .l .n) p -
      ∑ j, σ p i j • R A z v .l (.e j) p := by
    refine (h.dR_compute (ang i) ..).trans ?_
    rw [h.par hk, h.dN hk]
    dsimp [R, arg]
    tensor_linear unfolding [field, evalTwo]
  refine (h.current (.e i)).trans ?_
  have l := h.dR_compute time .n (.e i)
  rw [h.parN hk, h.parE hk, asDir] at l
  tensor_linear unfolding [field, evalTwo] [l, h.dR_cyc .n .l (.e i),
    h.dR_flip .l (.e i) .n, h.dR_flip (.e i) .n .l, d, e, h.flux (.e i), h.sh.stf.tr, h.sh.stf.sy]

end Trace

/-- Transport equations for the remaining two curvature slots, `f` and `k`. -/
structure Law (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (σ : News)
    (f : V 4 → Mat 6 6) (k : Fin 3 → V 4 → Mat 6 6) (p : V 4) : Prop where
  cdf : ContDiffAt ℝ ∞ f p
  cdk : ∀ i, ContDiffAt ℝ ∞ (k i) p
  l : covAd A z time f p +
      ∑ i, covAd A z (ang i) (goalLE T σ i) p = 0
  e : ∀ i, (2 : ℝ) • covAd A z time (k i) p +
      covAd A z (ang i) f p +
      (∑ j, covAd A z (ang j) (goalEE T σ j i) p) -
      (2 : ℝ) • ∑ j, σ p i j • goalLE T σ j p = 0

variable {f f' : V 4 → Mat 6 6} {k k' : Fin 3 → V 4 → Mat 6 6}

lemma ad_congr (hp : p ∈ cyl) (hf : ContDiffAt ℝ ∞ f p) (hf' : ContDiffAt ℝ ∞ f' p)
    (he : f =ᶠ[𝓝[cyl] p] f') (s : Dir) :
    covAd A z s f p = covAd A z s f' p := by
  unfold covAd
  rw [tang_congr hp he (by cov_cd) (by cov_cd), he.self_of_nhdsWithin hp]

lemma Law.copy (l : Law T A z σ f k p) (hp : p ∈ cyl)
    (hf' : ContDiffAt ℝ ∞ f' p) (hk' : ∀ i, ContDiffAt ℝ ∞ (k' i) p)
    (ef : f' =ᶠ[𝓝[cyl] p] f) (ek : ∀ i, k' i =ᶠ[𝓝[cyl] p] k i) :
    Law T A z σ f' k' p := by
  refine ⟨hf', hk', ?_, fun i => ?_⟩
  · rw [ad_congr hp hf' l.cdf ef, l.l]
  · rw [ad_congr hp hf' l.cdf ef, ad_congr hp (hk' i) (l.cdk i) (ek i), l.e]

def leVec (T : SkyFrame) (σ : News) (i : Fin 3) (p : V 4) :=
  (∑ j, radA σ p i j • T.E j p) + radB σ p i • T.L p

def eeVec (T : SkyFrame) (σ : News) (i j : Fin 3) (p : V 4) :=
  radB σ p i • T.E j p - radB σ p j • T.E i p + mag σ p i j • T.L p

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma cd_leVec (i) : ContDiffAt ℝ ∞ (leVec T σ i) p := by
  cases h.sm
  have := h.sh.radA_shear.cd
  have := h.sh.cd_B
  unfold leVec
  cov_cd

lemma cd_eeVec (i j) : ContDiffAt ℝ ∞ (eeVec T σ i j) p := by
  cases h.sm
  have := h.sh.cd_mag
  have := h.sh.cd_B
  unfold eeVec
  cov_cd

lemma ad_le (s : Dir) (i : Fin 3) :
    covAd A z s (R A z v .l (.e i)) p = covAd A z s (goalLE T σ i) p :=
  ad_congr h.hp (h.cdR _ _) (cd_wedge h.sm.cdξ (h.cd_leVec i)) (h.near.mono fun _ h => le h i) s

lemma ad_ee (s : Dir) (i j : Fin 3) :
    covAd A z s (R A z v (.e i) (.e j)) p = covAd A z s (goalEE T σ i j) p :=
  ad_congr h.hp (h.cdR _ _) (cd_wedge h.sm.cdξ (h.cd_eeVec i j)) (h.near.mono fun _ h => ee h i j) s

lemma law_iff [GeometryAPI] [YMAPI] (hk : K A (z p) = 0) :
    Law T A z σ (R A z v .l .n) (fun i => R A z v .n (.e i)) p ↔
    evalOne (ym A (z p)) (pd 0 z p) = 0 ∧
    ∀ i, evalOne (ym A (z p)) (da i z p) = 0 := by
  simp_rw [h.currentL hk, h.currentE hk, neg_eq_zero, smul_eq_zero_iff_right (pow_ne_zero 2 h.pos.ne'),
    h.ad_le, h.ad_ee, h.le]
  exact ⟨fun l => ⟨l.l, l.e⟩, fun l => ⟨h.cdR _ _, fun _ => h.cdR _ _, l.1, l.2⟩⟩

/-! ## Verifying the transport equations -/

lemma ad_wedge {f : V 4 → V 6} (hf : ContDiffAt ℝ ∞ f p) (s : Dir) :
    covAd A z s (fun y => wedge (T.ξ y) (f y)) p =
      wedge (cov A z s T.ξ p) (f p) + wedge (T.ξ p) (cov A z s f p) := by
  have := h.sm.cdξ
  unfold covAd wedge dyad Matrix.vecMulVec
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear unfolding [cov] [pot_skew h.reg.good s, transpose_tau]

end Trace

def lnVec (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (p : V 4) :=
  (∑ i, radB σ p i • T.E i p) + c p • T.L p

def neVec (T : SkyFrame) (σ : News) (c : V 4 → ℝ) (b : V 4 → V 3)
    (i : Fin 3) (p : V 4) :=
  (∑ j, ((c p * q p i j - mag σ p i j) / 2) • T.E j p) + b p i • T.L p

variable {c : V 4 → ℝ} {b : V 4 → V 3}

namespace Trace

variable (h : Trace T A z w v σ p)
include h

lemma d_leVec (i : Fin 3) :
    cov A z (ang i) (leVec T σ i) p =
      (∑ j, (da i (radA σ) p i j • T.E j p +
        radA σ p i j • cov A z (ang i) (T.E j) p)) +
      da i (radB σ) p i • T.L p := by
  cases h.sm
  have := h.sh.radA_shear.cd
  have := h.sh.cd_B
  have r := h.r.eL i
  unfold leVec
  unfold cov at *
  simp only [tang_ang] at *
  sky_deriv
  tensor_linear [r]

lemma d_eeVec (i j : Fin 3) :
    cov A z (ang i) (eeVec T σ i j) p =
      da i (radB σ) p i • T.E j p + radB σ p i • cov A z (ang i) (T.E j) p -
      da i (radB σ) p j • T.E i p - radB σ p j • cov A z (ang i) (T.E i) p +
      da i (mag σ) p i j • T.L p := by
  cases h.sm
  have := h.sh.cd_B
  have := h.sh.cd_mag
  have r := h.r.eL i
  unfold eeVec
  unfold cov at *
  simp only [tang_ang] at *
  sky_deriv
  tensor_linear [r]

lemma d_lnVec (hc : ContDiffAt ℝ ∞ c p) (s : Dir) :
    cov A z s (lnVec T σ c) p =
      (∑ i, (tang s (radB σ) p i • T.E i p + radB σ p i • cov A z s (T.E i) p)) +
      tang s c p • T.L p := by
  have r : cov A z s T.L p = 0 := by
    cases s with
    | time => exact h.r.lL
    | ang i => exact h.r.eL i
  cases h.sm
  have := h.sh.cd_B
  unfold lnVec cov
  tangent_deriv (along := tang) (disch := cov_cd)
  tensor_linear unfolding [cov] [r]

variable (ha : AspectsAt σ c b p)
include ha

lemma cd_lnVec : ContDiffAt ℝ ∞ (lnVec T σ c) p := by
  cases h.sm
  have := h.sh.cd_B
  have := ha.cdC
  unfold lnVec
  cov_cd

lemma cd_neVec (i) : ContDiffAt ℝ ∞ (neVec T σ c b i) p := by
  cases h.sm
  have := h.sh.cd_mag
  have := ha.cdC
  have := ha.cdB
  unfold neVec
  cov_cd

lemma d_neVec (i) :
    cov A z time (neVec T σ c b i) p =
      (∑ j, ((pd 0 c p * q p i j - pd 0 (mag σ) p i j) / 2) • T.E j p) +
      pd 0 b p i • T.L p := by
  cases h.sm
  have := h.sh.cd_mag
  have := ha.cdC
  have := ha.cdB
  have r := h.r.lL
  have s := h.r.lE
  unfold neVec
  unfold cov at *
  simp only [tang_time] at *
  sky_deriv
  rw [pd0_q]
  tensor_linear [r, s]

lemma vecLawL :
    cov A z time (lnVec T σ c) p +
      (∑ i, cov A z (ang i) (leVec T σ i) p) =
    (-(∑ i, ∑ j, radA σ p i j * screenP σ p i j)) • T.ξ p := by
  simp only [h.d_lnVec ha.cdC, h.d_leVec, h.r.lE, h.r.eE, tang_time, ha.c_eq, h.sh.pd_B]
  have a := h.sh.radA_shear.stf
  tensor_linear unfolding [divT, cDot] [a.tr, a.pr, a.sy, a.tan]

lemma vecLawE (i : Fin 3) :
    (2 : ℝ) • cov A z time (neVec T σ c b i) p +
      cov A z (ang i) (lnVec T σ c) p +
      (∑ j, cov A z (ang j) (eeVec T σ j i) p) -
      (2 : ℝ) • (∑ j, σ p i j • leVec T σ j p) =
    (∑ j, (-radB σ p j * screenP σ p i j - radB σ p j * screenP σ p j i +
      radB σ p i * screenP σ p j j)) • T.ξ p := by
  simp only [h.d_neVec ha, h.d_lnVec ha.cdC, h.d_eeVec, h.r.eE, tang_ang, ha.c_eq, ha.b_eq]
  tensor_linear unfolding [cDot, bDot, divT, leVec]
    [h.sh.pd_mag, q_trace h.hp, basis_pr h.b, q_symm p, h.sh.B_pr,
     h.sh.B_tan, h.b.tangent, h.sh.stf.tr, h.sh.stf.sy,
     h.sh.stf.comp h.sh.radA_shear.stf, h.sh.radA_shear.stf.sy]

lemma goalLaw :
    Law T A z σ (goalLV T σ c) (fun i p => goalVA T σ c b p i) p := by
  have eLE : ∀ i, goalLE T σ i = fun y => wedge (T.ξ y) (leVec T σ i y) := fun _ => rfl
  have eEE : ∀ i j, goalEE T σ i j = fun y => wedge (T.ξ y) (eeVec T σ i j y) := fun _ _ => rfl
  change Law T A z σ (fun y => wedge (T.ξ y) (lnVec T σ c y))
    (fun i y => wedge (T.ξ y) (neVec T σ c b i y)) p
  refine ⟨cd_wedge h.sm.cdξ (h.cd_lnVec ha), fun i => cd_wedge h.sm.cdξ (h.cd_neVec ha i), ?_, ?_⟩
  · simp only [eLE, h.ad_wedge (h.cd_lnVec ha), fun i => h.ad_wedge (h.cd_leVec i),
      h.r.lξ, h.r.eξ]
    tensor_linear unfolding [wedge, dyad, lnVec, leVec] [h.vecLawL ha, h.sh.radA_shear.stf.sy]
  · intro i
    simp only [eLE, eEE, h.ad_wedge (h.cd_lnVec ha), h.ad_wedge (h.cd_neVec ha i),
      fun i j => h.ad_wedge (h.cd_eeVec i j), h.r.lξ, h.r.eξ]
    tensor_linear unfolding [wedge, dyad, lnVec, neVec, eeVec]
      [h.vecLawE ha i, basis_pr h.b, mag_sy σ p]

end Trace

/-- Local version for just the LV slot. Used also with a formal mass
aspect chosen to satisfy the mass-loss ODE germwise at one point only. -/
public lemma lv_difference [GeometryAPI] [YMAPI]
    (hp : p ∈ cyl) (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y)
    (hk : K A (z p) = 0) (hy : ym A (z p) = 0)
    (hc : ContDiffAt ℝ ∞ c p) (he : pd 0 c p = cDot σ p) :
    let j := actualLV A z v - goalLV T σ c
    pd 0 j p + alongL A z p * j p - j p * alongL A z p = 0 := by
  have h : Trace T A z w v σ p := ⟨hp,ht⟩
  let u : V 4 → V 3 := fun x => (x 0 - p 0) • bDot σ c p
  have hg := h.goalLaw (c := c) (b := u) (by
    refine ⟨hc, by unfold u; cov_cd, by simp [u], he, ?_⟩
    unfold u
    rw [pd_smul_const (c := fun x => x 0 - p 0) (by cov_cd),
      pd_sub_const, pd_proj, ite_eq_left rfl, one_smul])
  have hr := (h.law_iff hk).mpr (by simp [hy,evalOne])
  have e : covAd A z time (actualLV A z v) p = covAd A z time (goalLV T σ c) p :=
    add_right_cancel (hr.l.trans hg.l.symm)
  simp only [covAd,tang_time] at e
  dsimp only
  rw [pd_sub (show DifferentiableAt ℝ (actualLV A z v) p from hr.cdf.differentiableAt (by decide))
    (hg.cdf.differentiableAt (by decide)), Pi.sub_apply, mul_sub, sub_mul]
  rw [sub_add_sub_comm, sub_sub_sub_comm]
  exact sub_eq_zero.mpr e

lemma reduced_on (h : Trace T A z w v σ p)
    {H : V 4 → Mat 6 6} (hd : DifferentiableAt ℝ H (z p))
    (hz : ∀ᶠ y in 𝓝[cyl] p, H (z y) = 0) (s : Dir) :
    evalOne (reduced A H (z p)) (tang s z p) =
      evalOne (ym A (z p)) (tang s z p) := by
  have dz := h.here.cdZ.differentiableAt (by decide)
  have e := tang_congr h.hp (f := fun y => H (z y)) hz (hd.comp p dz)
    (differentiableAt_const _) s
  rw [tang, fderiv_fun_comp p hd dz, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum_pd,
      tang, fderiv_const_apply] at e
  change (∑ i, tang s z p i • pd i H (z p)) = 0 at e
  have e₀ : H (z p) = 0 := hz.self_of_nhdsWithin h.hp
  tensor_linear unfolding [evalOne, reduced, adD] [e₀, e]

lemma mixed_reduced [GeometryAPI] [YMAPI]
    {H : V 4 → Mat 6 6}
    (hp : p ∈ cyl)
    (ht : ∀ᶠ y in 𝓝[cyl] p, ConfigAt T A z w v σ y ∧
      AspectsAt σ c b y ∧ MixedAt T A z v σ c b y)
    (hd : DifferentiableAt ℝ H (z p))
    (hz : ∀ᶠ y in 𝓝[cyl] p, H (z y) = 0) :
    evalOne (reduced A H (z p)) (pd 0 z p) = 0 ∧
    ∀ i, evalOne (reduced A H (z p)) (da i z p) = 0 := by
  have h : Trace T A z w v σ p := ⟨hp, ht.mono fun _ h => h.1⟩
  obtain ⟨_, ha, hm⟩ := ht.self_of_nhdsWithin hp
  obtain ⟨l, e⟩ := (h.law_iff (h.normal hm).k).mp
    ((h.goalLaw ha).copy hp (h.cdR _ _) (fun _ => h.cdR _ _)
      (ht.mono fun _ h => h.2.2.lv) (fun i => ht.mono fun _ h => congrFun h.2.2.va i))
  exact ⟨(reduced_on h hd hz time).trans l,
    fun i => (reduced_on h hd hz (ang i)).trans (e i)⟩

/-! ## Transport uniqueness -/

variable {s : Set ℝ} {P : V 4 → Mat 6 6}

lemma parallel_step (ha : Good (A (z p)))
    (hf : DifferentiableAt ℝ f p) (hf' : DifferentiableAt ℝ f' p)
    (he : covAd A z time f p = covAd A z time f' p)
    (dp : DifferentiableAt ℝ P p)
    (hp : pd 0 P p = P p * pot A z time p) :
    HasTan p (Pi.single 0 1) (fun y => P y * (f y - f' y) * adj (P y)) 0 := by
  have hs : tau * (pot A z time p)ᵀ = -(pot A z time p * tau) := by
    calc
      _ = tau * ((pot A z time p)ᵀ * tau) * tau := by
        tensor_linear [tau_mul_tau]
      _ = _ := by tensor_linear [tau_mul_tau, pot_skew ha time]
  simp only [covAd, tang_time] at he
  unfold adj
  tangent_deriv (disch := assumption)
  tensor_linear unfolding [pd] [he, hp, hs]

lemma parallel_unique (hu : IsUpperSet s) (ht : EarlyTransport A z s P)
    (hf : EarlyZero f) (hf' : EarlyZero f')
    (h : ∀ p ∈ cyl, p 0 ∈ s →
      Good (A (z p)) ∧ ContDiffAt ℝ ∞ f p ∧ ContDiffAt ℝ ∞ f' p ∧
        covAd A z time f p = covAd A z time f' p) :
    ∀ p ∈ cyl, p 0 ∈ s → f p = f' p := by
  intro p hp hx
  let c := fun y => P y * (f y - f' y) * adj (P y)
  have hlim : Tendsto (fun t => c (tx t (sp p))) atTop (𝓝 0) := by
    obtain ⟨_, l⟩ := ht.limit _ hp
    have := (l.matrix_mul ((hf _ hp).sub (hf' _ hp))).matrix_mul
      (((tendsto_const_nhds (x := tau)).matrix_mul l.matrix_transpose).matrix_mul
        (tendsto_const_nhds (x := tau)))
    rw [sub_self, mul_zero, zero_mul] at this
    exact this
  have hc : c p = 0 := by
    rw [← tx_sp p]
    refine eq_limit_atTop hlim fun t ht' => ?_
    have hy : tx t (sp p) ∈ cyl := tx_mem_cyl.mpr hp
    obtain ⟨a, d, d', e⟩ := h _ hy (hu ht' hx)
    obtain ⟨-, dp, hp⟩ := ht.good _ hy (hu ht' hx)
    have dstep := parallel_step a (d.differentiableAt (by decide))
      (d'.differentiableAt (by decide)) e dp hp
    rw [← dstep.eq]
    exact hasDerivAt_tx_left dstep.diff
  have inv := isOrtho_iff_adj.mp (ht.good p hp hx).1
  rw [← sub_eq_zero, ← one_mul (f p - f' p), ← mul_one (1 * _), ← inv]
  unfold c at hc
  tensor_linear [hc]

lemma early_pi {l : Fin 3 → V 4 → Mat 6 6}
    (h : EarlyZero (fun p i => l i p)) (i : Fin 3) :
    EarlyZero (l i) :=
  fun n hn => tendsto_pi_nhds.mp (h n hn) i

structure Solution (T : SkyFrame) (A : Conn) (z : V 4 → V 4) (σ : News)
    (s : Set ℝ) (f : V 4 → Mat 6 6) (k : Fin 3 → V 4 → Mat 6 6) : Prop where
  ef : EarlyZero f
  ek : EarlyZero (fun p i => k i p)
  law : ∀ p ∈ cyl, p 0 ∈ s → Law T A z σ f k p

lemma Solution.unique (h : Solution T A z σ s f k)
    (h' : Solution T A z σ s f' k')
    (hs : IsOpen s) (hu : IsUpperSet s) (ht : EarlyTransport A z s P)
    (good : ∀ p ∈ cyl, p 0 ∈ s → Good (A (z p))) :
    ∀ p ∈ cyl, p 0 ∈ s → f p = f' p ∧ ∀ i, k i p = k' i p := by
  have e : ∀ p ∈ cyl, p 0 ∈ s → f p = f' p := by
    refine parallel_unique hu ht h.ef h'.ef fun p hp hx => ?_
    have l := h.law p hp hx
    have l' := h'.law p hp hx
    exact ⟨good p hp hx, l.cdf, l'.cdf, add_right_cancel (l.l.trans l'.l.symm)⟩
  refine fun _ hy hy' => ⟨e _ hy hy', fun i =>
    parallel_unique hu ht (early_pi h.ek i) (early_pi h'.ek i) ?_ _ hy hy'⟩
  intro p hp hx
  have l := h.law p hp hx
  have l' := h'.law p hp hx
  refine ⟨good p hp hx, l.cdk i, l'.cdk i, ?_⟩
  tensor_linear [l.e i, l'.e i,
    ad_congr (A := A) (z := z) hp l.cdf l'.cdf (above hs hp hx e).ev (ang i)]

variable {B : Conn}

lemma Law.transfer (l : Law T B z σ f k p)
    (ha : ConfigAt T A z w v σ p) (hb : ConfigAt T B z w v σ p) :
    Law T A z σ f k p := by
  have e (s : Dir) : pot A z s p = pot B z s p := by
    obtain ⟨el, ee⟩ := rows_unique ha.basis ha.rows hb.rows
    cases s with
    | time => exact el
    | ang i => exact congrFun ee i
  refine ⟨l.cdf, l.cdk, ?_, fun i => ?_⟩
  · unfold covAd
    simp_rw [e]
    exact l.l
  · unfold covAd
    simp_rw [e]
    exact l.e i

lemma solution_trace (hs : IsOpen s) (h : SolutionTrace T A z w v σ s)
    (hp : p ∈ cyl) (hx : p 0 ∈ s) :
    Trace T A z w v σ p :=
  above hs hp hx fun _ hy hy' => (h.good _ hy hy').1

lemma actual [GeometryAPI] [YMAPI] (hs : IsOpen s)
    (h : SolutionTrace T A z w v σ s) :
    Solution T A z σ s (R A z v .l .n) (fun i => R A z v .n (.e i)) := by
  refine ⟨h.earlyLV, h.earlyVA, fun _ hp hx => ?_⟩
  obtain ⟨_, hk, hy⟩ := h.good _ hp hx
  rw [(solution_trace hs h hp hx).law_iff hk, hy]
  constructor <;> tensor_linear unfolding [evalOne]

lemma actual_unique [GeometryAPI] [YMAPI]
    (hs : IsOpen s) (hu : IsUpperSet s) (h : SolutionTrace T A z w v σ s)
    (ht : EarlyTransport A z s P) (h' : Solution T A z σ s f k) :
    ∀ p ∈ cyl, p 0 ∈ s →
      R A z v .l .n p = f p ∧ ∀ i, R A z v .n (.e i) p = k i p := by
  exact (actual hs h).unique h' hs hu ht fun _ hp hx => (h.good _ hp hx).1.regular.good

lemma mixed_reference [GeometryAPI] [YMAPI]
    (hs : IsOpen s) (hu : IsUpperSet s)
    (ht : SolutionTrace T A z w v σ s)
    (hp : EarlyTransport A z s P)
    (ha : ∀ p ∈ cyl, p 0 ∈ s → AspectsAt σ c b p)
    (he : EarlyZero (goalLV T σ c) ∧ EarlyZero (goalVA T σ c b)) :
    ∀ p ∈ cyl, p 0 ∈ s → MixedAt T A z v σ c b p := by
  have goal : Solution T A z σ s (goalLV T σ c) (fun i y => goalVA T σ c b y i) :=
    ⟨he.1, he.2, fun _ hy hy' => (solution_trace hs ht hy hy').goalLaw (ha _ hy hy')⟩
  intro p hy hy'
  obtain ⟨el, ee⟩ := actual_unique hs hu ht hp goal p hy hy'
  exact ⟨el, funext ee⟩

lemma trace_curvature [GeometryAPI] [YMAPI]
    (hs : IsOpen s) (hu : IsUpperSet s)
    (ha : SolutionTrace T A z w v σ s)
    (hb : SolutionTrace T B z w v σ s)
    (hp : EarlyTransport A z s P) :
    ∀ p ∈ cyl, p 0 ∈ s → F A (z p) = F B (z p) := by
  have h := actual hs hb
  have h' : Solution T A z σ s (R B z v .l .n) (fun i => R B z v .n (.e i)) :=
    ⟨h.ef, h.ek, fun _ hy hy' =>
      (h.law _ hy hy').transfer (ha.good _ hy hy').1 (hb.good _ hy hy').1⟩
  intro p hy hy'
  have a := solution_trace hs ha hy hy'
  have r := solution_trace hs hb hy hy'
  obtain ⟨el, ee⟩ := actual_unique hs hu ha hp h' p hy hy'
  apply a.ext_R
  apply pairs
  · intro s t e; rw [R_flip, e, ← R_flip]
  · intro; rw [R_self, R_self]
  · intro; rw [a.le, r.le]
  · exact el
  · exact ee
  · intro i j; rw [a.ee, r.ee]

/-! ## Limit of assigned curvature -/

lemma limit_wedge (hξ : EarlyLimit (fun p => (p 0)⁻¹ • T.ξ p))
    (hl : EarlyLimit T.L)
    (he : ∀ i, EarlyLimit (T.E i))
    {a : Fin 3 → V 4 → ℝ} {c : V 4 → ℝ}
    (ha : ∀ i, EarlyZero (fun p => p 0 * a i p))
    (hc : EarlyZero (fun p => p 0 * c p)) :
    EarlyZero (fun p => wedge (T.ξ p)
      ((∑ i, a i p • T.E i p) + c p • T.L p)) := by
  intro n hn
  obtain ⟨_, l⟩ := hl n hn
  obtain ⟨x, X⟩ := hξ n hn
  choose _ h using fun i => he i n hn
  have y := (tendsto_finsetSum Finset.univ fun i _ => (ha i n hn).smul (h i)).add
    ((hc n hn).smul l)
  simp only [zero_smul, Finset.sum_const_zero, add_zero] at y
  have d := (X.matrix_vecMulVec ((tendsto_const_nhds (x := tau)).matrix_mulVec y)).sub
    (y.matrix_vecMulVec ((tendsto_const_nhds (x := tau)).matrix_mulVec X))
  have dz : Matrix.vecMulVec x (tau *ᵥ 0) - Matrix.vecMulVec 0 (tau *ᵥ x) = 0 := by
    tensor_linear
  rw [dz] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with u hu
  simp only [tx_zero]
  tensor_linear unfolding [wedge, dyad] [inv_mul_cancel₀ hu.ne']

lemma early_goal (hd : CoeffDecay σ c b)
    (hξ : EarlyLimit (fun p => (p 0)⁻¹ • T.ξ p))
    (hl : EarlyLimit T.L)
    (he : ∀ i, EarlyLimit (T.E i)) :
    EarlyZero (goalLV T σ c) ∧ EarlyZero (goalVA T σ c b) := by
  constructor
  · exact limit_wedge hξ hl he (a := fun i p => radB σ p i)
      (fun i n hn => tendsto_pi_nhds.mp (hd.radB n hn) i) hd.earlyC
  · have h (i j) : EarlyZero (fun p => p 0 * ((c p * q p i j - mag σ p i j) / 2)) := by
      intro n hn
      have l := (((hd.earlyC n hn).mul (tendsto_const_nhds (x := q (tx 0 n) i j))).sub
        ((hd.mag n hn).matrix_elem i j)).div_const 2
      simp only [zero_mul, Matrix.zero_apply, sub_zero, zero_div] at l
      apply l.congr
      intro u
      have e : q (tx 0 n) = q (tx u n) := by simp [q]
      tensor_linear [e]
    intro n hn
    rw [tendsto_pi_nhds]
    exact fun i => limit_wedge hξ hl he (a := fun j p => (c p * q p i j - mag σ p i j) / 2) (h i)
      (c := fun p => b p i) (fun n hn => tendsto_pi_nhds.mp (hd.earlyB n hn) i) n hn

/-! ## Assembly -/

public theorem table_provider [GeometryAPI] [YMAPI] : GAPI where
  lastSlot_valid := lastSlot_valid
  lastSlot_unique hs := lastSlot_unique hs
  spacetime_expand := spacetime_expand
  adapted_screen := adapted_screen
  basis_expand := basis_expand
  cd_map := cd_map
  frame_map := frame_map
  eq_frame_map := eq_frame_map
  map_intertwines := map_intertwines
  map_unique := map_unique
  canonical_config := canonical_config
  mark_of_config hp ht := mark_of_config ⟨hp, ht⟩
  shear_unique := shear_unique
  config_congr := config_congr
  angular_pd0 hp hs := Shear.time_here ⟨hp, hs⟩
  bDot_tangent hp hs := Shear.bDot_tangent ⟨hp, hs⟩
  rows_iff ht := rows_iff ht
  shift_skew := shift_skew
  shift_ann := shift_ann
  shift_tangent T hp hs := shift_tangent T ⟨hp, hs⟩
  goal_skew := goal_skew
  goal_tangent T c hp hs := goal_tangent T c ⟨hp, hs⟩
  mixed_normal hp ht _ := mixed_normal ⟨hp, ht⟩
  mixed_reduced := mixed_reduced
  silent_of_zero hp ht := silent_of_zero ⟨hp, ht⟩
  pd_zero_of_silent := pd_zero_of_silent
  early_goal := early_goal
  mixed_reference := mixed_reference
  trace_curvature := trace_curvature

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.NP.G.Proof.table_provider

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.G.Proof
