module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wall.BoundaryFGExpansion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.WallBoundaryFGRead
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectWallSweepDiracAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanBridgeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorRing.Gen

/-!
# Reading PEC wall spin as boundary stress

Provider for `ReaderAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
namespace ADS.Sweep.Reader
open scoped VacuumCollapse.Extensions.Matrix PolyFamily TensorRing.Gen VRing

open Set Filter Topology Matrix
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

open CEFE Parity
local notation "I4" => Fin 4

/-! ## Spin ⇄ electric

In an orthonormal frame, take electric components E by contracting the
diagonal curvature block on slots 1 and 3 with the spatial normal N.
These determine the parity part (with auxiliary suppressed). Indeed,
for a parity spin, curvature applied to N
is zero on tangential pairs and recoverable on pairs with N from E by
raising an index and skew. The diagonal encoding (mixed duality) then
recovers the original spin. We write this as an explicit polynomial
identity. `Parity.read` uses the same final skew-and-dual step as in
the *odd* probe on tangential pairs; here we supply complementary data.
-/

def sign (i : I4) : ℝ := if i = 0 then -1 else 1

def down (a : LorAlg) (i j : I4) := sign i * a.mat i j

/-- Orthonormal components. -/
def tensor (z : Spin) : T4 4 := fun i j k l =>
  down ((diagonal (tail z)).get k l) i j

def E (N : V 4) (z : Spin) : Mat 4 4 :=
  of fun j l => sum4 fun i => sum4 fun k => tensor z i j k l * N i * N k

def lift (n : V 3) (B : Mat 4 4) : Spin :=
  let N := normal4 n
  read n (two fun k l j => -sign j * (N k * B j l - N l * B j k))

lemma lift_E (n : V 3) (hn : dot n n = 1) (z : Spin) (h : z 0 = 0) :
    lift n (E (normal4 n) z) = z - oddSpin n z := by
  vring_mod [hn, h]

def lowerL : LorAlg →ₗ[ℝ] Mat 4 4 :=
  IsLinearMap.mk' (fun a => of (down a)) (by poly_fam)

lemma lower_eq (a : LorAlg) : eta 4 * a.mat = lowerL a := by
  ext i j
  change _ = sign i * a.mat i j
  simp [eta, sign]

lemma skew (a : LorAlg) : (lowerL a)ᵀ = - lowerL a := by
  change (of (down a))ᵀ = -of (down a)
  vring

variable (z : Spin)

lemma skew₁ (i j k l) : tensor z i j k l = -tensor z j i k l :=
  congrArg (· j i) (skew _)

lemma skew₂ (i j k l) : tensor z i j k l = -tensor z i j l k := by
  change lowerL ((diagonal (tail z)).get k l) i j = _
  rw [Two.get_flip, map_neg]; rfl

lemma kernel (N v) : bil (E N z) N v = 0 ∧ bil (E N z) v N = 0 := by
  simp only [E, bil, mulVec, dotProduct, of_apply, sum4_eq]
  constructor
  · tensor_ring! [skew₁ z]
  · tensor_ring! [skew₂ z]

/-- Prepend the normal. -/
def basis (N : V 4) (L : Mat 4 3) : Mat 4 4 := of fun i => Fin.cons (N i) (L i)

def pad (T : Mat 3 3) : Mat 4 4 :=
  of (Fin.cons 0 (fun i => Fin.cons 0 (T i)))

lemma col_zero (N L) : (basis N L).col 0 = N := rfl

lemma col_succ (N L) (i) : (basis N L).col i.succ = L.col i := by
  funext j
  simp [col, basis]

lemma inflated (N L) : pull (E N z) (basis N L) = pad (pull (E N z) L) := by
  ext i j
  rw [pull_apply]
  cases i using Fin.cases
  · rw [col_zero, (kernel ..).1]; rfl
  rename_i i
  rw [pad, of_apply, Fin.cons_succ, col_succ]
  cases j using Fin.cases
  · rw [col_zero, (kernel ..).2]; rfl
  rw [col_succ, Fin.cons_succ, pull_apply]

lemma nonsing (N : V 4) (L : Mat 4 3) (h : (pull (eta 4) L).det ≠ 0)
    (unit : bil (eta 4) N N = 1) (orth : ∀ i, bil (eta 4) N (L.col i) = 0) :
    (basis N L).det ≠ 0 := by
  have e : (pull (eta 4) (basis N L)).det ≠ 0 := by
    rw [Wall.Collar.det_of_gauss]
    · have a : (pull (eta 4) (basis N L)).submatrix Fin.succ Fin.succ = pull (eta 4) L := by
        ext; rw [submatrix_apply, pull_apply, col_succ, col_succ, pull_apply]
      rwa [a]
    intro i
    rw [pull_apply, col_zero]
    cases i using Fin.cases
    · simpa only [col_zero, ite_eq_left] using unit
    · rw [col_succ, orth, ite_eq_right (Fin.succ_ne_zero _)]
  intro t
  rw [det_pull, t] at e
  simp at e

poly_compile [sign, down, tensor, E, lift, basis, pad]

/-! ## Fixed reader

All coefficients here are independent of fields other than the
prescribed knob, shadow and wall-parametrization legs. -/

def leg (p : Port) := legsMat (legs p.2.1.A) * p.2.2
def n (p : Port) := p.2.1.normal
def N (p : Port) := normal4 (n p)
def B (p : Port) := basis (N p) (leg p)
def clock (p : Port) := -(pull (eta 4) (leg p) 0 0)
def amp (p : Port) := (-2/3) * Real.sqrt (clock p) * p.1

poly_compile [leg, n, N, B, clock]

def book : Reader where
  send p := LinearMap.toContinuousLinearMap <| IsLinearMap.mk'
    (fun z => amp p • pull (E (N p) z) (leg p)) (by poly_fam)
  recv p := LinearMap.toContinuousLinearMap <| IsLinearMap.mk'
    (fun T => lift (n p) (pull (pad ((amp p)⁻¹ • T)) (B p)⁻¹)) (by poly_fam)

lemma send_eq (p) :
    book.send p z = amp p • pull (E (N p) z) (leg p) := rfl

lemma recv_eq (p T) :
    book.recv p T = lift (n p) (pull (pad ((amp p)⁻¹ • T)) (B p)⁻¹) := rfl

lemma smooth_clock : ContDiff ℝ ∞ clock := by poly_fam
lemma cont_amp : Continuous amp :=
  (continuous_const.mul smooth_clock.continuous.sqrt).mul continuous_fst

lemma global : Continuous book.send := by
  apply continuous_clm_apply.mpr
  intro z
  simp only [send_eq]
  refine cont_amp.smul ?_
  poly_fam

def region : Set Port := {p | clock p ≠ 0} ∩ {p | amp p ≠ 0} ∩ {p | (B p).det ≠ 0}

lemma opened : IsOpen region :=
  ((isOpen_ne_fun smooth_clock.continuous continuous_const).inter
    (isOpen_ne_fun cont_amp continuous_const)).inter
    (isOpen_ne_fun (by poly_fam) continuous_const)

lemma cd_amp {p} (h : p ∈ region) : ContDiffAt ℝ ∞ amp p :=
  (contDiffAt_const.mul (smooth_clock.contDiffAt.sqrt h.1.1)).mul contDiffAt_fst

lemma smooth_send : ContDiffOn ℝ ∞ book.send region := by
  apply contDiffOn_clm_apply.mpr
  intro z
  simp only [send_eq]
  intro p h
  apply ContDiffAt.contDiffWithinAt
  refine (cd_amp h).smul ?_
  poly_fam

lemma smooth_recv : ContDiffOn ℝ ∞ book.recv region := by
  apply contDiffOn_clm_apply.mpr
  intro T
  simp only [recv_eq]
  intro p h
  apply ContDiffAt.contDiffWithinAt
  poly_fam [amp]
  · exact h.2
  · exact cd_amp h
  · exact h.1.2

lemma correct {p} (h : p ∈ region) (unit : dot (n p) (n p) = 1)
    (psi : z 0 = 0) (odd : oddSpin (n p) z = 0)
    {τ} (eq : book.send p z = τ) :
    book.Correct p z τ := by
  have inv (w : Spin) (zero : w 0 = 0) (parity : oddSpin (n p) w = 0) :
      book.recv p (book.send p w) = w := by
    rw [recv_eq, send_eq, inv_smul_smul₀ h.1.2, ← inflated, ← pull_mul]
    change lift _ (pull _ (B p * (B p)⁻¹)) = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.2), pull_one, N, lift_E _ unit _ zero, parity, sub_zero]
  have m := opened.mem_nhds h
  subst τ
  exact ⟨rfl, inv z psi odd, smooth_send.contDiffAt m, smooth_recv.contDiffAt m, inv⟩

/-! ## Matching curvature variables -/

private lemma get_smul (c : ℝ) (r : Two LorAlg) (i j : I4) :
    (c • r).get i j = c • r.get i j := by
  have h : (c • r).get = fun i j => c • r.get i j := by vring
  exact congrFun (congrFun h i) j

lemma raw_tensor (P : Problem) (w : V 4 → State) (x : V 4) :
    (P.raw w x).d = P.c • pull4 (tensor (w x).spin) (P.cof w x) := by
  funext i j k l
  let z := (w x).spin
  let m := P.cof w x
  rw [Raw.d, lower_eq]
  change pull (lowerL ((P.c • pull₂ m (diagonal (tail z))).get k l)) m i j =
    P.c • pull4 (tensor z) m i j k l
  have t : tensor z = fun i j k l => lowerL ((diagonal (tail z)).get k l) i j := rfl
  simp only [get_smul, pull₂_get, sum4_eq, map_sum, map_smul, pull, mul_apply, transpose_apply,
    Matrix.sum_apply, Matrix.smul_apply, t, pull4, eval4, col]
  tensor_ring!

open Wall Cartan

namespace Setting

variable {P : Problem} {w : V 4 → State} {d : Drum} {W : Wall (flat 4)}
  {k : ℕ∞ω} {U : Set (V 4)} {D : Set cyl} {f : cyl → V 4}
  (s : Setting P d w W k U D f) {x : V 4} {q : cyl}

include s

lemma fields (hx : x ∈ U) : BoundaryLaw.Fields 2 W.h.mat W.Ω x :=
  ⟨(Mfd.isMetricAt_flat_iff.mp (s.wall.isMetricAt hx)).of_le s.wall.low,
    (cdAt_iff_contDiffAt (flat 4) line).mp ((s.wall.cdNear.cdAt hx).of_le s.wall.low)⟩

section
variable [FGAPI] [BridgeAPI] [ConformalAPI]

lemma inside (hx : x ∈ interior U) :
    (P.raw w x).d = W.rWeyl x := by
  have m := interior_subset hx
  have pos := s.wall.pos hx
  let c := cap (P.raw w)
  have same : c.physical =ᶠ[𝓝 x] W.g.mat := by
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    have a : W.h.mat y = c.g y := s.metric y (interior_subset hy)
    have b : W.Ω y = c.Ω y := s.omega y (interior_subset hy)
    rw [Cap.physical, ← a, ← b, inv_pow, compactMat_eq (s.wall.pos hy),
      inv_smul_smul₀ (pow_ne_zero _ (s.wall.pos hy).ne')]
  have om : W.Ω x = c.Ω x := s.omega x m
  obtain ⟨d, ric⟩ := recover_vac (s.cd x m)
    ((show ∀ᶠ y in 𝓝 x, y ∈ U from mem_interior_iff_mem_nhds.mp hx).mono fun y hy => (s.full y hy).1)
    (show c.Ω x ≠ 0 from om ▸ pos.ne')
  rw [mul_one] at ric
  have phys : BoundaryLaw.Phys W.h.mat W.Ω c.physical x := by
    have metric := Mfd.isMetricAt_flat_iff.mp (s.wall.einstein.toRegular.isMetricAt hx)
    refine ⟨s.fields m, pos.ne', ?_, (metric.of_le s.wall.low).congr same, ric⟩
    filter_upwards [isOpen_interior.mem_nhds hx, same] with y hy eq
    rw [eq, compactMat_eq (s.wall.pos hy)]
  have weyl : Coord.weyl c.physical x = defect 1 c.physical x := by
    funext i j k l
    simp only [Coord.weyl, phys.schouten_phys, Pi.sub_apply, kulkarni, Matrix.smul_apply, defect]
    tensor_ring!
  apply smul_right_injective _ pos.ne'
  change W.Ω x • c.d x = W.Ω x • W.rWeyl x
  rw [d, ← om, smul_smul, ← sq, ← s.wall.weyl_eq s.high m, Mfd.weyl_flat, phys.weyl_eq, weyl]

lemma bridge (hx : x ∈ U) : (P.raw w x).d = W.rWeyl x := by
  have c : ContinuousAt W.rWeyl x := by
    have h := (s.wall.regular_rWeyl (r := 0) s.high (le_trans (by decide) s.high)
      hx ((flat 4).mem x)).continuousAt
    change ContinuousAt (fun y => pull4 (W.rWeyl y) (jac (flat 4) (flat 4) id y)) x at h
    convert! h using 1
    funext y
    rw [jac_id, pull4_one]
  exact tendsto_nhds_unique_of_frequently_eq (cd_rawd (s.cd x hx)).continuousAt c
    ((mem_closure_iff_frequently.mp (s.wall.closure hx)).mono fun _ => s.inside)

end

lemma axis (hx : x ∈ W.face U) :
    P.cof w x *ᵥ W.normal x = (P.raw w x).I.n ∧
    bil (eta 4) ((P.raw w x).I.n) ((P.raw w x).I.n) = 1 := by
  let c := cap (P.raw w)
  have zero : (P.raw w x).I.Ω = 0 := (s.omega x hx.1).symm.trans hx.2
  have cd := s.cd x hx.1
  have e := (s.full x hx.1).1
  refine ⟨?_, by rw [← mdot_eq_bil]; exact e.normal_sq_at_zero zero⟩
  have jc := s.wall.jac_congr hx.1
    ((s.wall.cdNear.cdAt hx.1).of_le (le_trans (by decide) s.high))
    (show CdAt (flat 4) line 1 c.Ω x from (cdAt_iff_contDiffAt (flat 4) line).mpr
      ((cd_rawIΩ cd).of_le (by decide)))
    (by filter_upwards [self_mem_nhdsWithin] with y hy using s.omega y hy)
  have u : fderiv ℝ W.Ω x = fderiv ℝ c.Ω x := by
    apply ContinuousLinearMap.ext
    intro v
    rw [← mderiv_flat, ← mderiv_flat (g := c.Ω), ← jac_mulVec_line v 0, jc, jac_mulVec_line]
  have m : W.h.mat x = c.g x := s.metric x hx.1
  have n : W.normal x = Coord.gradUp c.g c.Ω x := by
    rw [Wall.normal, Mfd.gradUp, Coord.gradUp, Mfd.inChart_center, m]
    change (c.g x)⁻¹ *ᵥ (fun j => pd j W.Ω x) = _
    unfold pd; rw [u]; rfl
  rw [n]; exact e.normal_at_zero (cd.differentiableAt (by decide)) zero

local notation "J" => jac cyl (flat 4) f

lemma cd_f (hq : q ∈ D) : CdAt cyl (flat 4) 1 f q :=
  (s.param.cdAt hq).of_le (le_trans (by decide) s.high)

lemma tang (hq : q ∈ D) : d.tang (f q) * J q = J q := by
  have e : d.retract ∘ f =ᶠ[𝓝 q] f :=
    (s.param.isOpen.eventually_mem hq).mono fun _ hy => Drum.retract_eq (s.maps hy)
  have m := s.maps hq
  have t := jac_comp (M := cyl) (N := flat 4) q
    (cdAt_flat_iff.mpr (Drum.contDiffAt_retract m)) (s.cd_f hq)
  rw [jac_congr e] at t
  rw [← Drum.jacmat_retract m]
  exact t.symm

lemma orth (hq : q ∈ D) (v : V 3) :
    bil (W.h.mat (f q)) (W.normal (f q)) (J q *ᵥ v) = 0 := by
  have e : W.Ω ∘ f =ᶠ[𝓝 q] fun _ => 0 :=
    (s.param.isOpen.eventually_mem hq).mono fun _ hy => (s.param.maps hy).2
  have hx := (s.param.maps hq).1
  have m := s.wall.isMetricAt hx
  have co := (s.wall.cdNear.cdAt hx).of_le (le_trans (by decide : (1 : ℕ∞ω) ≤ 16) s.high)
  rw [bil_comm m.isSymm, normal_pair m.det_ne, ← jac_mulVec_line _ 0, mulVec_mulVec,
    ← jac_comp q co (s.cd_f hq), jac_congr e, jac_const, zero_mulVec]; rfl

variable [FGAPI] [BridgeAPI] [ConformalAPI]

lemma bare (hx : x ∈ U) :
    W.stress0 x = ((-2/3) * P.c) •
      pull (E (P.cof w x *ᵥ W.normal x) (w x).spin) (P.cof w x) := by
  apply bil_ext
  intro u v
  rw [eval_stress0, ← s.bridge hx, raw_tensor, eval_scaled, eval4_pull4,
    smul_bil, bil_pull, ← mul_assoc]
  congr 1
  simp only [E, bil, eval4, mulVec, dotProduct, of_apply, sum4_eq]
  tensor_ring!

lemma agrees (hq : q ∈ D)
    (A : Mat 3 3) (ha : A.det ≠ 0)
    {a : ℝ} (pos : 0 < a) (time : pull (cylMetric q) A 0 0 = -(a^2)) :
    book.Correct (P.c, P.shadow (f q), J q * A) (w (f q)).spin
      (a • pull (W.stressIn f q) A) := by
  have hx := s.param.maps hq
  have m := s.maps hq
  have sol := s.sol q hq
  have law := sol.valid.wallLaw m
  obtain ⟨tractor, tan, odd⟩ := (traceGap_iff law.time).mp (sol.bc m)
  let p : Port := (P.c, P.shadow (f q), J q * A)
  let C := P.cof w (f q)
  have leg' : leg p = C * J q * A := by
    have e := congrArg (fun z => legsMat (legs z)) tan.symm
    simp only [legs_pull, legsMat_pull] at e
    have t := congrArg (· * J q) e
    simp only [Matrix.mul_assoc, s.tang hq] at t
    rw [leg]
    change legsMat (legs (P.shadow (f q)).A) * (J q * A) = _
    rw [← Matrix.mul_assoc, t]; rfl
  have sh := law.law.adap
  have tr : N p = (P.raw w (f q)).I.n := (normal4_tail sh).trans (congrArg Tcr.n tractor.symm)
  obtain ⟨dir, unit⟩ := s.axis hx
  rw [← tr] at dir unit
  have met : W.h.mat (f q) = pull (eta 4) C := s.metric _ hx.1
  let b := W.scale f q
  have bp := s.param.scale_pos hq
  have g : pull (eta 4) (leg p) = b^2 • pull (cylMetric q) A := by
    rw [leg', pull_mul, pull_mul, ← met]
    change pull (W.h.first cyl f q) A = _; rw [s.param.first_eq hq, smul_pull]
  have clk : clock p = (b * a)^2 := by rw [clock, g, Matrix.smul_apply, time]; ring
  have vol : amp p = a * b * ((-2/3) * P.c) := by
    rw [amp, clk, Real.sqrt_sq (mul_pos bp pos).le, show p.1 = P.c from rfl]; ring
  have detB : (B p).det ≠ 0 := by
    refine nonsing _ _ ?_ unit fun i => ?_
    · rw [g, det_smul, det_pull]
      exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ bp.ne'))
        (mul_ne_zero (pow_ne_zero _ ha) (isMetricAt_cylMetric 0 q).det_ne)
    · have o := s.orth hq (A.col i)
      rw [met, bil_pull, dir] at o
      rw [leg']; rw [mulVec_mulVec] at o; exact o
  have hp : p ∈ region := by
    refine ⟨⟨show clock p ≠ 0 from clk.symm ▸ pow_ne_zero _ (mul_pos bp pos).ne', ?_⟩, detB⟩
    change amp p ≠ 0
    exact vol.symm ▸ mul_ne_zero (mul_pos pos bp).ne' (mul_ne_zero (by norm_num) s.knob)
  refine correct _ hp sh.unit (s.full _ hx.1).2 odd ?_
  rw [send_eq, vol, leg', pull_mul, pull_mul, stressIn, Mfd.pullback, s.bare hx.1, dir,
    smul_pull, smul_pull, smul_pull]
  simp only [smul_smul, mul_assoc]; rfl

end Setting

variable [FGAPI] [BridgeAPI] [ConformalAPI]

lemma valid : book.Valid where
  continuous_send := global
  port h _ hq := by
    have e := h.agrees hq 1 (by simp) zero_lt_one (by simp [pull_one, cylMetric_zero_zero])
    rw [pull_one, one_smul, Matrix.mul_one] at e; exact e
  screenPort {P d w W k U D f} h {S} s {x} hx hq := by
    have j := jac_comp (M := flat 3) x (h.cd_f hq)
      ((s.cd.cdAt (s.isOpen.mem_nhds hx)).of_le (by decide))
    rw [Problem.screenPort, show jacmat (f ∘ S.e) x = _ from j]
    refine h.agrees hq _ (s.det x hx) (s.positive x hx) ?_
    simp [s.conformal x hx, eta]

theorem mkReaderAPI : ReaderAPI :=
  ⟨Classical.epsilon_spec (show ∃ r : Reader, r.Valid from ⟨book, valid⟩)⟩

end ADS.Sweep.Reader
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Sweep.Reader.mkReaderAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
