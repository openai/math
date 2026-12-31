module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Tools
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref.Shoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PathEst
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordVariation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.DN.GeomAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Sky
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.RInfinityArrival

/-!
# Normalizing Scri

Given a DN band including Scri, round on one cut, remake double null
coordinates to achieve `Opt.Normal`. The Hessian of y vanishes on Scri,
giving isometric transport between cuts there. This takes the place
of the uniformization step in [V], Q4.2, and also gives us an
isotopy of angular labels used later.

The result is `regauge` at the end of the file.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref

set_option autoImplicit false
open scoped Accelerate
open ContinuousLinearMap renaming
  map_zero → clm_zero, map_smul → clm_smul
open SmoothStep

open Set Filter Topology

@[expose] public section

/-- Matching on physical metrics (new to old); also track y on the horizon. -/
structure GaugeAt (h g : X 4 → Mat 4) (F : X 4 → X 4) (x : X 4) : Prop where
  reg : CAt 4000 F x
  agree : Opt.phys g x = pullMetric F (Opt.phys h) x
  edge : ret x = -1 → ret (F x) = -1 ∧ uncY (F x) = uncY x

/-- Record the gauge change near the joining cut.
Includes a path of angular maps unwinding the change in angular labels there.
See `Passage`. -/
structure GaugeChange (h g : X 4 → Mat 4) extends AnglePath where
  F : X 4 → X 4
  acts {n} : len n = 1 → ∀ᶠ x in 𝓝 (cut n), GaugeAt h g F x
  beta_zero {n} : len n = 1 → F (cut (beta (0, n))) = cut n

end

open Opt Shoot Coord Ode
open scoped PathEst

namespace Gauge
open scoped EO Est Price

/-! ## Geometry on Scri -/

/-- DN band up through Scri. -/
structure Band where
  k : ℕ
  two : 2 ≤ k
  g : X 4 → Mat 4
  d : ℝ
  width : d ∈ Ioo 0 1
  dn : DNOn k g (band d)

variable {s t : ℝ} {n : X 3} {x : X 4}

lemma preserve (s t : ℝ) (f : ℝ → ℝ)
    (h : ∀ r ∈ uIcc s t, HasDerivAt f 0 r) : f t = f s := by
  have := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr => (h r hr).hasDerivWithinAt) (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
  simpa [sub_eq_zero] using this

open StableAttractors renaming ne_zero_of_mem_shell → ne0

lemma dang (hn : len n = 1) {v} (hv : n ⬝ᵥ v = 0) :
    fderiv ℝ ang n v = v := by rw [fderiv_ang_of_mem hn, tanPart_of_dot hv]

namespace Band
variable (B : Band)

def a := -1-B.d
abbrev I := Icc B.a (-1+B.d)
lemma neg (ht : t ∈ B.I) : t < 0 := by price [ht.2, B.width]
lemma mid : -1 ∈ B.I := by unfold I a; price [B.width]
lemma low : B.a ∈ B.I := left_mem_Icc.mpr (B.mid.1.trans B.mid.2)

lemma region : DN.Region (band B.d) := by
  refine ⟨?_, fun p hp => ⟨B.neg hp.1, hp.2.1⟩⟩
  rw [band, interior_prod_eq, closure_prod_eq, interior_Icc, interior_Icc,
    closure_Ioo (by price [B.width]), closure_Ioo (by price [B.width])]

def N' (x) := N x (B.g x)

structure Scri (x) : Prop where
  u : ret x ∈ B.I
  y : uncY x = 0

variable {B}

namespace Scri
variable (e : B.Scri x)
include e

lemma neg : ret x < 0 := B.neg e.u

lemma mem : x ∈ base (band B.d) := ⟨e.u, show uncY x ∈ Icc 0 _ by price [B.width, e.y]⟩
lemma form : Form x (B.g x) := (B.dn x e.mem).form
lemma met : MetricAt B.k B.g x := (B.dn x e.mem).metric

lemma met1 : MetricAt 1 B.g x := e.met.lower (by have := B.two; enat_omega)

lemma regN : CAt B.k B.N' x := Conf.c_grad e.met (contDiffAt_uncY e.neg)

/-- Hessian y vanishes across Scri. Thus dy, N are parallel at these points. -/
lemma hess_zero : hess B.g uncY x = 0 := by
  rw [DN.hess_uncY B.region B.two B.dn e.mem, e.y, neg_zero, zero_smul]

omit e in
lemma parallel {q : ℝ → X 4} (eq : B.Scri (q t)) {v}
    (h : HasDerivWithinAt q v univ t) :
    CoAt B.g (q t) v (fun s => Opt.dy (q s)) 0 univ t := by
  have d := Conf.co_cov B.g (contDiffAt_uncY eq.neg) h
  rw [eq.hess_zero, Mat.tp_zero, Mat.zero_mv] at d
  exact d

end Scri

lemma scri (ht : t ∈ B.I) (hn : len n = 1) : B.Scri (projectBasic t 0 n) :=
  ⟨by rw [ret_projectBasic (B.neg ht) hn]; exact ht, uncY_projectBasic (B.neg ht) hn⟩

/-! ## Flow of angles -/

def sky (B : Band) : Sky := ⟨B.g, id, fun _ => 1⟩

lemma sky_ok (B : Band) : B.sky.OK B.k B.I B.I where
  high := by have := B.two; enat_omega
  interval := ordConnected_Icc
  larger := ordConnected_Icc
  sub := subset_rfl
  neg := fun _ ht => B.neg ht
  clock := fun _ _ => contDiffAt_id
  rate := fun _ _ => contDiffAt_const
  deriv := fun _ _ => hasDerivAt_id _
  here := fun _ ht _ hn =>
    have e := scri ht hn
    ⟨e.met, e.form, e.hess_zero⟩
  extra := fun _ ht i => (i ht).elim

lemma turn_rank (hs : s ∈ B.I) (ht : t ∈ B.I) (hn : len n = 1) :
    AngleRank (B.sky.turn s t) n := by
  intro v hv ev
  have h0 := ne0 hn
  have e : (fun z => B.sky.turn t s (B.sky.turn s t z)) =ᶠ[𝓝 n] ang :=
    (eventually_ne_nhds h0).mono fun _ hz => B.sky_ok.inverse hs ht hz
  have r := B.sky_ok.reg hs ht h0
  have i := B.sky_ok.reg ht hs (ne0 (B.sky_ok.unit hs ht h0))
  have := B.two
  have d := variation_eq e v
  rw [dang hn hv, ev, clm_zero] at d
  exact d.symm

/-! ## Transport of section geometry -/

/-- Round cross-section metric at Scri cut u=t. -/
def AtCut (B : Band) (t : ℝ) : Prop :=
  ∀ x, ret x = t → uncY x = 0 → Round x (B.g x)

/-- Round in transported angles. -/
lemma turn_round (hs : s ∈ B.I) (ht : t ∈ B.I) (round : B.AtCut s)
    (hn : len n = 1) {v w} (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0) :
    sect (projectBasic t 0 (B.sky.turn s t n)) (B.g (projectBasic t 0 (B.sky.turn s t n)))
      (fderiv ℝ (B.sky.turn s t) n v) (fderiv ℝ (B.sky.turn s t) n w) = v ⬝ᵥ w := by
  have h := ne0 hn
  refine (B.sky_ok.pair_sect hs ht h v w).symm.trans ?_
  rw [B.sky_ok.preserve hs ht hs h, B.sky_ok.pair_sect hs hs h, Sky.cut, Sky.turn_self,
    dang hn hv, dang hn hw, ang_of_mem hn]
  have u := ret_projectBasic (B.neg hs) (y := 0) hn
  exact round _ u (scri hs hn).y v w (by rw [dir_projectBasic (B.neg hs) hn, hv])
    (by rw [dir_projectBasic (B.neg hs) hn, hw])

section
variable (hN : ∀ x, B.Scri x → B.N' x = U x)
include hN

lemma turn_fixed (hs : s ∈ B.I) (ht : t ∈ B.I) (hn : n ≠ 0) :
    B.sky.turn s t n = ang n := by
  refine (B.sky_ok.spin_flows hs ht (ang_mem hn)).flow_of_sol
    (z := fun _ => ang n) (fun r hr => ?_) rfl
  have e := scri (B.sky_ok.interval.uIcc_subset hs ht hr) (ang_mem hn)
  have d : N (B.sky.point r (ang n)) (B.sky.g _) = U _ := hN _ e
  rw [Sky.spin, ang_of_mem (ang_mem hn), Sky.V, d, clm_smul, dir_U
    (show ret (B.sky.point _ _) < 0 from e.neg), smul_zero]
  exact (hasDerivAt_const _ _).hasDerivWithinAt

/-- In normalized speed (`N = U`), propagation becomes literal. -/
lemma propagate (h : B.AtCut (-1)) (e : B.Scri x) : Round x (B.g x) := by
  intro v w hv hw
  have hn := len_dir e.neg
  have t := turn_round B.mid e.u h hn hv hw
  have f : B.sky.turn (-1) (ret x) =ᶠ[𝓝 (dir x)] ang :=
    (eventually_ne_nhds (ne0 hn)).mono fun _ hz => turn_fixed hN B.mid e.u hz
  rw [f.self_of_nhds, f.fderiv_eq, dang hn hv, dang hn hw, ang_of_mem hn,
    ← e.y, projectBasic_self e.neg] at t
  exact t

end

/-! ## Short affine lines on Scri -/

/-- Safe extension of N that automatically stays in `x₀=0`. -/
def vec (B : Band) (_ : ℝ) (x : X 4) := X.cons 0 (X.tail (B.N' x))

lemma vec_eq (e : B.Scri x) : B.vec t x = B.N' x := by
  have h := dy_dot e.neg (N x (B.g x))
  rw [e.y, e.form.null, mul_zero, zero_mul, add_zero] at h
  rw [vec, h, N', X.cons_tail]

lemma vec_zero (h : Flows B.vec 0 t x) : flow B.vec 0 t x 0 = x 0 := by
  have := preserve 0 t (fun r => flow B.vec 0 r x 0) fun r hr => by
    have d := hasDerivAt_pi.mp (h.mono hr).hasDerivAt 0
    rwa [vec, X.cons_zero] at d
  simpa using this

/-- Affine Scri Hamilton path, with endpoint on Scri. -/
def Affine (B : Band) (t : ℝ) (x : X 4) : Prop :=
  ∃ q : ℝ → X 4, q 0 = x ∧ B.Scri (q t) ∧ ∀ r ∈ uIcc 0 t,
    HamAt B.g q (fun s => Opt.dy (q s)) 1 univ r

lemma I_ev (B : Band) : B.I ∈ 𝓝 (-1 : ℝ) :=
  Icc_mem_nhds (by unfold a; price [B.width]) (by price [B.width])

/-- Affinely-parametrized trajectories for the Hamiltonian, from
points of Scri near its cut at `u = -1`, with momentum dy. -/
lemma affine (e : B.Scri x) (u : ret x = -1) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), x), B.Scri p.2 → B.Affine p.1 p.2 := by
  have c : CAt 1 (Function.uncurry B.vec) (0, x) := by
    have := B.two
    unfold Function.uncurry vec; est [e.regN]
  have f := (regular_of_contDiffAt c (by decide)).flows
  have ev : ∀ᶠ p in 𝓝 ((0 : ℝ), x), ∀ r ∈ uIcc 0 p.1,
      Flows B.vec 0 r p.2 ∧ ret (flow B.vec 0 r p.2) ∈ B.I := by
    refine eventually_all_uIcc continuousAt_const continuousAt_fst fun r hr => ?_
    obtain rfl : r = 0 := by simpa using hr
    have m : ∀ᶠ y in 𝓝 (flow B.vec 0 0 x), ret y ∈ B.I :=
      continuous_ret.continuousAt (by rw [flow_self, u]; exact B.I_ev)
    have k := near (fun p => ((0 : ℝ), p.2, p.1.2)) (((0 : ℝ), x), (0 : ℝ))
    exact k.eventually (f.eventually.and (f.continuousAt.eventually m))
  filter_upwards [ev]
  rintro ⟨t, z⟩ h (ez : B.Scri z)
  let q s := flow B.vec 0 s z
  have ok {s} (hs : s ∈ uIcc 0 t) : Flows B.vec 0 s z ∧ B.Scri (q s) := by
    obtain ⟨fs, ms⟩ := h s hs
    dsimp only at fs
    refine ⟨fs, ms, ?_⟩
    have z0 := (ret_mul ez.neg).symm
    rw [ez.y, mul_zero] at z0
    unfold uncY q
    rw [vec_zero fs, z0, zero_div]
  refine ⟨q, flow_self, (ok right_mem_uIcc).2, fun s hs => ?_⟩
  obtain ⟨fs, es⟩ := ok hs
  have d : HasDerivWithinAt q ((1 : ℝ) • B.N' (q s)) univ s := by
    rw [one_smul, ← vec_eq (t := s) es]; exact fs.hasDerivAt.hasDerivWithinAt
  exact ⟨d, es.parallel d⟩

end Band

/-! ## Edge data

Take angles α transported to the horizon along Scri.
On the horizon, map new y to old y by a slight `warp`,
keeping α fixed. Choose the warp's second-order coefficient
at Scri using the section trace there; support the change
away from the join y=1.
-/

/-- Compute trace on plane by subtracting normal-normal. -/
lemma trace3 (A : Mat 3) {v w : X 3} (hn : n ⬝ᵥ n = 1)
    (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0)
    (vv : v ⬝ᵥ v = 1) (ww : w ⬝ᵥ w = 1) (vw : v ⬝ᵥ w = 0) :
    A.tr - A.bil n n = A.bil v v + A.bil w w := by
  let S : Mat 3 := ![v, w, n]
  have h : S.mm S.tp = Mat.one 3 := by
    have wv := (dotProduct_comm w v).trans vw
    have vn := (dotProduct_comm v n).trans hv
    have wn := (dotProduct_comm w n).trans hw
    funext i j
    change S i ⬝ᵥ S j = if i = j then 1 else 0
    fin_cases i <;> fin_cases j <;> simp [S, hv, hw, vv, ww, vw, wv, vn, wn, hn]
  have ht : S.tp.mm S = Mat.one 3 :=
    Mat.toMatrix_injective (mul_eq_one_comm.mp (congrArg Mat.toMatrix h))
  have e : (S.mm (A.mm S.tp)).tr = ((A.mm S.tp).mm S).tr :=
    Matrix.trace_mul_comm S.toMatrix (A.mm S.tp).toMatrix
  rw [Mat.mm_assoc, ht, Mat.mm_one] at e
  rw [← e, Mat.tr, Fin.sum_univ_three, Mat.bil_eq_dot, Mat.bil_eq_dot, Mat.bil_eq_dot]
  exact add_sub_cancel_right _ _

/-- Setup for regauging. -/
structure Stage extends Band where
  high : 60000 ≤ k
  round : toBand.AtCut toBand.a

namespace Stage
variable (S : Stage)

/-- Round labels → current angle labels at horizon corner. -/
def α := S.sky.turn S.a (-1)
/-- Inverse of α (on the sphere). -/
def undo := S.sky.turn (-1) S.a

@[local est] lemma α_reg (hn : n ≠ 0) : CAt 60000 S.α n :=
  (S.sky_ok.reg S.low S.mid hn).lower (by have := S.high; enat_omega)

@[local est] lemma undo_reg (hn : n ≠ 0) : CAt 60000 S.undo n :=
  (S.sky_ok.reg S.mid S.low hn).lower (by have := S.high; enat_omega)

lemma α_unit (hn : n ≠ 0) : len (S.α n) = 1 := S.sky_ok.unit S.low S.mid hn
lemma undo_unit (hn : n ≠ 0) : len (S.undo n) = 1 := S.sky_ok.unit S.mid S.low hn

lemma undo_α (hn : len n = 1) : S.undo (S.α n) = n :=
  (S.sky_ok.inverse S.low S.mid (ne0 hn)).trans (ang_of_mem hn)
lemma α_undo (hn : len n = 1) : S.α (S.undo n) = n :=
  (S.sky_ok.inverse S.mid S.low (ne0 hn)).trans (ang_of_mem hn)

/-- Parametrization of horizon Scri cut, by round labels. -/
def pin (n) := projectBasic (-1) 0 (S.α n)

lemma pin_scr (hn : n ≠ 0) : S.Scri (S.pin n) := Band.scri S.mid (S.α_unit hn)

@[local est] lemma pin_reg (hn : n ≠ 0) : CAt 60000 S.pin n := by unfold pin; est

/-- Pull back section derivative (along L, i.e. minus derivative in y)
to the round labels; extended here to an ambient form. -/
def formL (n) :=
  (fderiv ℝ S.g (S.pin n) (L (S.pin n))).pull (jac S.pin n)

lemma dpin (hn : n ≠ 0) (v) :
    fderiv ℝ S.pin n v = A (S.pin n) (fderiv ℝ S.α n v) := by
  unfold pin
  rw [fderiv_projectBasic (by est) (by est) (by est) (by price) (S.α_unit hn) rfl]
  simp

lemma formL_bil (hn : n ≠ 0) (v w) :
    (S.formL n).bil v w =
      dSect S.g (S.pin n) (fderiv ℝ S.α n v) (fderiv ℝ S.α n w) := by
  rw [formL, Mat.pull_bil, jac_mv, jac_mv, S.dpin hn, S.dpin hn]; rfl

/-- Requested coefficient at new angle n. The warp adds twice this to
`tr χ`, so this choice makes the result equal to -1. See `corner_spec`. -/
def coef (n) :=
  -(1 + ((S.formL n).tr - (S.formL n).bil n n)/2)/2

@[local est] lemma coef_reg (hn : n ≠ 0) : CAt 59999 S.coef n := by
  have := S.high
  have e := S.pin_scr hn
  have h : CAt 59999 S.formL n := by
    unfold formL; est [e.met.reg]
    exact e.neg
  unfold coef; est

/-- Cap the quadratic correction to join smoothly to identity,
ensuring monotonicity. A sufficiently narrow scaled bump works. -/
structure Cap where
  b : ℝ → ℝ
  reg {k} (t : ℝ) : CAt k b t
  zero : b =ᶠ[𝓝 0] fun t => t^2
  high {z} : 1/2 ≤ z → b z = 0
  safe {n : X 3} : len n = 1 → ∀ t, 0 < 1 + S.coef n * deriv b t

lemma has_cap : Nonempty S.Cap := by
  let b (t : ℝ) := t^2 * (1 - step (1/2) 1 (t^2))
  have bz {t} (ht : 1 ≤ |t|) : b t = 0 := by
    have : 1 ≤ t^2 := (one_le_sq_iff_one_le_abs t).mpr ht
    unfold b; rw [step_one (show (1 : ℝ)/2 < 1 by price) this, sub_self, mul_zero]
  have bc (k) (t) : CAt k b t := by unfold b; est
  have cp : HasCompactSupport b := .intro (K := Icc (-1) 1) isCompact_Icc
    fun t ht => bz (le_of_not_gt fun h => ht (abs_le.mp h.le))
  have cr := cp.deriv.isCompact_range
    ((contDiff_iff_contDiffAt.mpr (bc 1)).continuous_deriv le_rfl)

  -- Choose cap width w so even the largest angular coefficients are safe.
  have ev : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ y ∈ shell 3 ×ˢ range (deriv b),
      0 < 1 + S.coef y.1 * (w * y.2) := by
    refine eventually_all_compact ((isCompact_shell _).prod cr) fun y hy => ?_
    have c := near (fun z => 1 + S.coef z.2.1 * (z.1 * z.2.2)) (0, y)
      (by est; exact ne0 hy.1)
    exact c.eventually (lt_mem_nhds (by simp))
  obtain ⟨w, hw, h2, safe⟩ := ((frequently_gt_nhds (0 : ℝ)).and_eventually
    ((eventually_lt_nhds (show (0 : ℝ) < 1/2 by price)).and ev)).exists

  refine ⟨⟨fun t => w^2 * b (w⁻¹*t), fun t => by est, ?_, ?_, ?_⟩⟩
  · filter_upwards [(near (fun t => (w⁻¹*t)^2) 0).eventually
      (gt_mem_nhds (show (w⁻¹*0)^2 < 1/2 by simp))] with t ht
    dsimp only [b]
    rw [step_zero (by price) (le_of_lt (show (w⁻¹*t)^2 < 1/2 from ht)),
      sub_zero, mul_one, ← mul_pow, mul_inv_cancel_left₀ hw.ne']
  · intro t ht
    rw [bz (((one_le_inv_mul₀ hw).mpr (h2.le.trans ht)).trans (le_abs_self _)), mul_zero]
  · intro n hn t
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul,
      ← mul_assoc (w^2), pow_two, mul_inv_cancel_right₀ hw.ne']
    exact safe (n, _) ⟨hn, mem_range_self (w⁻¹*t)⟩

def cap : S.Cap := Classical.choice S.has_cap

attribute [local est] Cap.reg

def db := deriv S.cap.b

@[local est] lemma db_reg {k : ℕ∞} (t) : CAt k S.db t :=
  (S.cap.reg _).derivWithin le_rfl

@[local est] lemma b_moves (t v) : Moves S.cap.b t v (S.cap.b t) (v * S.db t) :=
  Moves.of_has (S.cap.reg t).diff1.hasDerivAt.hasFDerivAt

lemma b0 : S.cap.b 0 = 0 := S.cap.zero.self_of_nhds.trans (by simp)
lemma db0 : S.db 0 = 0 := by simp [db, S.cap.zero.deriv_eq]

/-- y reparametrization, for label n. -/
def warp (n) (t) := t + S.coef n * S.cap.b t
def warp' (n) (t) := 1 + S.coef n * S.db t

lemma warp_deriv (n) (t) : HasDerivAt (S.warp n) (S.warp' n t) t := by
  unfold warp warp' db
  exact (hasDerivAt_id' t).fun_add ((S.cap.reg t).diff1.hasDerivAt.const_mul (S.coef n))

lemma warp'_pos (hn : len n = 1) (t) : 0 < S.warp' n t := S.cap.safe hn t

lemma warp_mono (hn : len n = 1) : StrictMono (S.warp n) :=
  strictMono_of_deriv_pos (fun t => by rw [(S.warp_deriv n t).deriv]; exact S.warp'_pos hn t)

lemma warp0 (n) : S.warp n 0 = 0 := by rw [warp, S.b0, mul_zero, add_zero]
lemma warp_high (n) (ht : 1/2 ≤ t) : S.warp n t = t := by rw [warp, S.cap.high ht, mul_zero, add_zero]
lemma warp'0 (n) : S.warp' n 0 = 1 := by rw [warp', S.db0, mul_zero, add_zero]

/-- Seed immersion of horizon. -/
def H (x) := projectBasic (-1) (S.warp (dir x) (uncY x)) (S.α (dir x))

/-- Quadratic coefficient in old angle labels. -/
def E (x) := S.coef (S.undo (dir x))

/-- Momentum lifting dy through H, obtained by differentiating
`target y = y + E(target) * cap.b y`. -/
def P (x) :=
  (S.warp' (dir x) (uncY x))⁻¹ • (Opt.dy (S.H x) - S.cap.b (uncY x) • gradCov S.E (S.H x))

/-- Seed y range: ensure join (y=1) has room on both sides. -/
def top := 1 + S.d/2

lemma above : 1 < S.top := by unfold top; price [S.width]
lemma pos : 0 < S.top := zero_lt_one.trans S.above

section
variable (hx : ret x < 0)
include hx

omit S in
lemma ndir : dir x ≠ 0 := ne0 (len_dir hx)

lemma speed_pos : 0 < S.warp' (dir x) (uncY x) := S.warp'_pos (len_dir hx) _

@[local est] lemma H_reg : CAt 59999 S.H x := by unfold H warp; est <;> exact ndir hx

lemma H_u : ret (S.H x) = -1 :=
  ret_projectBasic (by price) (S.α_unit (ndir hx))
lemma H_neg : ret (S.H x) < 0 := by rw [S.H_u hx]; price
lemma H_y : uncY (S.H x) = S.warp (dir x) (uncY x) :=
  uncY_projectBasic (by price) (S.α_unit (ndir hx))
lemma H_dir : dir (S.H x) = S.α (dir x) :=
  dir_projectBasic (by price) (S.α_unit (ndir hx))

@[local est] lemma E_reg : CAt 59999 S.E x := by
  have nz : dir x ≠ 0 := ndir hx
  have nh : S.undo (dir x) ≠ 0 := ne0 (S.undo_unit nz)
  unfold E; est

lemma EH : S.E (S.H x) = S.coef (dir x) := by rw [E, S.H_dir hx, S.undo_α (len_dir hx)]

lemma P_reg : CAt 59998 S.P x := by
  have nz : dir x ≠ 0 := ndir hx
  have hn : ret (S.H x) < 0 := S.H_neg hx
  unfold P warp'; est
  exact (S.speed_pos hx).ne'

lemma P_lift (v) : S.P x ⬝ᵥ fderiv ℝ S.H x v = Opt.dy x ⬝ᵥ v := by
  have e : (fun z => uncY (S.H z)) =ᶠ[𝓝 x]
      fun z => uncY z + S.E (S.H z) * S.cap.b (uncY z) :=
    (ev_ret_neg hx).mono fun z hz => by dsimp only; rw [S.H_y hz, S.EH hz]; rfl
  have hn : ret (S.H x) < 0 := S.H_neg hx
  have d := variation_eq e v
  rw [P, smul_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    inv_mul_eq_iff_eq_mul₀ (S.speed_pos hx).ne', warp', d, gradCov_dot, S.EH hx]
  ring

omit hx in
lemma P_scr (hy : uncY x = 0) : S.P x = Opt.dy (S.H x) := by
  rw [P, hy, S.warp'0, S.b0, zero_smul, sub_zero, inv_one, one_smul]

lemma dH_u (v) : Opt.du (S.H x) ⬝ᵥ fderiv ℝ S.H x v = 0 := by
  have e : (fun z => ret (S.H z)) =ᶠ[𝓝 x] fun _ => -1 :=
    (ev_ret_neg hx).mono fun _ hz => S.H_u hz
  have hn : ret (S.H x) < 0 := S.H_neg hx
  exact variation_eq e v

lemma dH_dir (v) :
    fderiv ℝ dir (S.H x) (fderiv ℝ S.H x v) =
      fderiv ℝ S.α (dir x) (fderiv ℝ dir x v) := by
  have e : (fun z => dir (S.H z)) =ᶠ[𝓝 x] fun z => S.α (dir z) :=
    (ev_ret_neg hx).mono fun _ hz => S.H_dir hz
  have hn : ret (S.H x) < 0 := S.H_neg hx
  have nz : dir x ≠ 0 := ndir hx
  exact variation_eq e v

lemma H_rank {v} (hv : Opt.du x ⬝ᵥ v = 0) (hz : fderiv ℝ S.H x v = 0) : v = 0 := by
  apply vector_ext hx
  · rw [← S.P_lift hx, hz, dotProduct_zero, dotProduct_zero]
  · rw [hv, dotProduct_zero]
  · rw [clm_zero]
    apply Band.turn_rank S.low S.mid (len_dir hx) _ (tangent_dir hx v)
    exact (S.dH_dir hx v).symm.trans (by rw [hz, clm_zero])

omit hx S in
/-- On the horizon, metric descends to angular variations. -/
lemma transverse_bil {g : Mat 4} (f : Form x g) {v w}
    (hv : Opt.du x ⬝ᵥ v = 0) (hw : Opt.du x ⬝ᵥ w = 0) :
    g.bil v w = sect x g (fderiv ℝ dir x v) (fderiv ℝ dir x w) := by
  have local_eq {a b} (ha : Opt.du x ⬝ᵥ a = 0) (hb : Opt.du x ⬝ᵥ b = 0) :
      g.bil a b = g.bil (A x (fderiv ℝ dir x a)) b := by
    conv => lhs; rw [← decomp f.ret_neg a]
    rw [ha, zero_smul, add_zero, Mat.bil_add_left, Mat.bil_smul_left,
      f.L_bil, hb, mul_zero, smul_zero, zero_add]
  rw [local_eq hv hw, f.lorentz.symm.bil, local_eq hw (du_A f.ret_neg (tangent_dir f.ret_neg v)),
    f.lorentz.symm.bil]
  rfl

lemma H_bil (f : Form (S.H x) (S.g (S.H x))) (v w) :
    (S.g (S.H x)).bil (fderiv ℝ S.H x v) (fderiv ℝ S.H x w) =
      sect (S.H x) (S.g (S.H x))
        (fderiv ℝ S.α (dir x) (fderiv ℝ dir x v))
        (fderiv ℝ S.α (dir x) (fderiv ℝ dir x w)) := by
  rw [transverse_bil f (S.dH_u hx v) (S.dH_u hx w), S.dH_dir hx, S.dH_dir hx]

lemma H_range (hy : uncY x ∈ Icc 0 S.top) :
    uncY (S.H x) ∈ Ico 0 (1+S.d) := by
  rw [S.H_y hx]
  have m := (S.warp_mono (len_dir hx)).monotone
  have hi : S.warp _ S.top = S.top := S.warp_high (dir x) (by price [S.above])
  exact ⟨(S.warp0 _).symm.trans_le (m hy.1),
    ((m hy.2).trans_eq hi).trans_lt (by unfold top; price [S.width])⟩

lemma H_dn (hy : uncY x ∈ Icc 0 S.top) :
    DNAt S.k S.g (S.H x) :=
  S.dn _ ⟨show ret (S.H x) ∈ S.I by rw [S.H_u hx]; exact S.mid,
    Ico_subset_Icc_self (S.H_range hx hy)⟩

lemma H_scr (hy : uncY x = 0) : S.Scri (S.H x) :=
  ⟨by rw [S.H_u hx]; exact S.mid, by rw [S.H_y hx, hy, S.warp0]⟩

end

/-! ## Remaking the double-null gauge -/

/-- Use `Shoot` with initial H and old conformal metric. -/
def seed : Seed where
  k := 59000
  two := by decide
  fin := by decide
  lo := 0
  hi := S.top
  lt := S.pos
  g := S.g
  H := S.H
  P := S.P
  data := by
    intro z hu hy
    have hz : ret z < 0 := by price
    have d := S.H_dn hz hy
    refine ⟨(S.H_reg hz).lower (by decide), (S.P_reg hz).lower (by decide),
      d.metric.lower (by have := S.high; enat_omega),
      S.P_lift hz, fun v => ?_, S.H_rank hz⟩
    rw [S.H_bil hz d.form, dir_K hz, clm_zero, sect, A_zero, Mat.bil_zero_left]

/-- At y=0 momentum is old dy, so needs no adjustment. -/
lemma p0 (hx : ret x < 0) (hy : uncY x = 0) : S.seed.p x = Opt.dy (S.H x) := by
  change adjust (S.g (S.H x)) (S.P x) _ = _
  rw [S.P_scr hy, adjust_self (S.H_scr hx hy).form.dy_null]

lemma init0 (hx : ret x < 0) (hy : uncY x = 0) :
    S.seed.first.init x = (S.H (edge x), Opt.dy (S.H (edge x))) := by
  change (S.H (edge x), S.seed.p (edge x)) = _
  rw [S.p0 (by rw [edge_ret hx]; price) ((edge_y hx).trans hy)]

/-- Map from new to old coordinates. -/
def F := S.seed.F
def z (x) := uncY (S.F x)
/-- Ratio of target y (`z`) to source y, extended to Scri.
Use it to adapt the conformal metric. -/
def R (x) := slopeAt S.z (setY 0 x) (K x) (uncY x)

def g' (x) := (S.R x)⁻¹ ^ 2 • pullMetric S.F S.g x

variable {S}

lemma F_edge (e : S.seed.Edge x) : S.F x = S.H x := e.agree

lemma F_reg (r : S.seed.Ready x) : CAt 59000 S.F x := r.reg

lemma z_reg (r : S.seed.Ready x) (hn : ret (S.F x) < 0) :
    CAt 59000 S.z x := by unfold z; est [F_reg r]

/-- At y=0. We have a solution to compare to the shot of incoming
geodesics: namely a trajectory on old Scri with the correct affine
parametrization and momentum dy (only need to record endpoint
on old Scri). -/
structure ScrPath (S : Stage) (x) : Prop where
  ready : S.seed.Ready x
  y : uncY x = 0
  path : S.Affine (ret x + 1) (S.H (edge x))

namespace ScrPath
variable (c : S.ScrPath x)
include c

lemma neg : ret x < 0 := c.ready.neg

/-- Hence F maps Scri to Scri with U going to old N. -/
lemma target :
    S.Scri (S.F x) ∧ fderiv ℝ S.F x (U x) = S.N' (S.F x) := by
  obtain ⟨q, hq, m, d⟩ := c.path
  obtain ⟨_, hi, pos, speed⟩ := c.ready.pivot_spec c.y
  have o : S.seed.first.out x = (q (ret x+1), Opt.dy (q (ret x+1))) :=
    hi.shoot.route.flows.flow_of_sol (z := fun r => (q r, Opt.dy (q r)))
      (fun r hr => (hamAt_iff.mp (d r hr)).mono (subset_univ _))
      (by rw [hq, S.init0 c.neg c.y])
  have p : S.seed.first.pos x = q (ret x+1) := congrArg Prod.fst o
  unfold F
  rw [speed, pos, p, o]
  exact ⟨m, rfl⟩

lemma z0 : S.z x = 0 := c.target.1.y

lemma normal : N x (pullMetric S.F S.g x) = U x :=
  (c.ready.pivot_spec c.y).1

/-- Therefore dy is preserved (pair these velocities with variations). -/
lemma dz (v) : fderiv ℝ S.z x v = Opt.dy x ⬝ᵥ v := by
  have hn : ret (S.F x) < 0 := c.target.1.neg
  have m := variation (fun x => uncY (S.F x)) x v (by est [F_reg c.ready])
  have hy : S.seed.strip x := by
    change uncY x ∈ Icc 0 S.top
    rw [c.y]; exact left_mem_Icc.mpr S.pos.le
  have f : Form x (pullMetric S.F S.g x) := c.ready.form hy c.target.1.form.lorentz
  rw [← f.N_bil, c.normal, pull_bil, c.target.2, Band.N', c.target.1.form.N_bil]
  exact m.velocity

lemma R_one : S.R x = 1 := by
  rw [R, c.y, slopeAt_zero, setY_eq c.neg c.y, c.dz, dy_K c.neg]

end ScrPath

lemma scrPath_ev (e : S.seed.Edge x) (hy : uncY x = 0) :
    ∀ᶠ w in 𝓝 x, uncY w = 0 → S.ScrPath w := by
  have hx : ret x < 0 := e.neg
  have he : ret (edge x) < 0 := by rw [e.fixed]; exact hx
  have t := near (fun w => (ret w + 1, S.H (edge w))) x (by est [S.H_reg he])
  rw [e.fixed, e.u, neg_add_cancel] at t
  filter_upwards [e.ready.ev, t.eventually (Band.affine (S.H_scr hx hy) (S.H_u hx))]
    with w r h hw
  exact ⟨r, hw, h (S.H_scr (by rw [edge_ret r.neg]; price) ((edge_y r.neg).trans hw))⟩

/-- Points seeing a good gauge change. Some target bounds,
and should also see a good change at the footpoint at y=0.
No restriction on y of the given point; crucially we have these
properties in ambient neighborhoods. -/
structure Raw (S : Stage) (x) : Prop where
  ready : S.seed.Ready x
  start : S.ScrPath (setY 0 x)
  time : ret (S.F x) ∈ S.I
  high : uncY (S.F x) < 1 + S.d

lemma raw_ev (e : S.seed.Edge x) : ∀ᶠ w in 𝓝 x, S.Raw w := by
  have hx : ret x < 0 := e.neg
  have ez : S.seed.Edge (setY 0 x) := e.pivot_edge
  have f := (F_reg e.ready).continuousAt.tendsto
  rw [F_edge e] at f
  have t : ∀ᶠ w in 𝓝 (S.H x), ret w ∈ S.I :=
    continuous_ret.continuousAt (by rw [S.H_u hx]; exact S.I_ev)
  have h := (near uncY (S.H x) (by est; exact S.H_neg hx)).eventually
    (gt_mem_nhds (S.H_range hx e.y).2)
  filter_upwards [e.ready.ev, (near (setY 0) x).eventually (scrPath_ev ez (setY_y hx)),
    f.eventually t, f.eventually h] with w r rz u y
  exact ⟨r, rz (setY_y r.neg), u, y⟩

namespace Raw
variable (p : S.Raw x)
include p

lemma path (hy : uncY x = 0) : S.ScrPath x := setY_eq p.ready.neg hy ▸ p.start

lemma secant : setY 0 x + uncY x • K x = x := by
  rw [setY, projectBasic, smul_dir, K, L, smul_neg, ← neg_smul, ← X.cons_smul,
    ← X.cons_add, mul_zero, zero_add, neg_mul_neg, mul_comm, ret_mul p.ready.neg,
    smul_zero, add_zero, X.cons_tail]

/-- Ratio regular by division. -/
lemma R_reg : CAt 58999 S.R x := by
  have hx := p.ready.neg
  exact contDiffAt_slopeAt (setY_C hx _) (K_C hx) (uncY_C hx)
    (z_reg p.start.ready p.start.target.1.neg) (by
      rw [p.secant]; exact z_reg p.ready (S.neg p.time))

lemma ratio : uncY x * S.R x = uncY (S.F x) := by
  rw [R, ← smul_eq_mul, smul_slopeAt, p.secant, p.start.z0, sub_zero]
  rfl

end Raw

lemma edge_R_pos (e : S.seed.Edge x) : 0 < S.R x := by
  have p := (raw_ev e).self_of_nhds
  rcases e.y.1.eq_or_lt with h | h
  · rw [(p.path h.symm).R_one]; exact zero_lt_one
  · apply pos_of_mul_pos_right _ h.le
    rw [p.ratio, F_edge e, S.H_y e.neg]
    exact (S.warp0 _).symm.trans_lt (S.warp_mono (len_dir e.neg) h)

/-- Raw in a neighborhood, positive ratio, y in range. Now we can
verify DN equations of the new metric. -/
structure Good (S : Stage) (x) : Prop extends S.Raw x where
  germ : ∀ᶠ w in 𝓝 x, S.Raw w
  pos : 0 < S.R x
  strip : S.seed.strip x

lemma edge_near (e : S.seed.Edge x) :
    ∀ᶠ w in 𝓝 x, S.seed.strip w → S.Good w := by
  filter_upwards [eventually_eventually_nhds.mpr (raw_ev e),
    (raw_ev e).self_of_nhds.R_reg.continuousAt.eventually (lt_mem_nhds (edge_R_pos e))]
    with w h p y
  exact ⟨h.self_of_nhds, h, p, y⟩

lemma edge_good (e : S.seed.Edge x) : S.Good x := (edge_near e).self_of_nhds e.y

lemma Raw.phys_eq (p : S.Raw x) :
    Opt.phys S.g' x = pullMetric S.F (Opt.phys S.g) x := by
  unfold Opt.phys g' pullMetric
  rw [Mat.smul_pull, smul_smul, ← mul_pow, ← mul_inv, p.ratio]

namespace Good
variable (p : S.Good x)
include p

lemma target : DNAt S.k S.g (S.F x) :=
  S.dn _ ⟨p.time, show uncY _ ∈ Icc _ _ from
    ⟨p.ratio ▸ mul_nonneg p.strip.1 p.pos.le, p.high.le⟩⟩

lemma det : (jac S.F x).det ≠ 0 := p.ready.det

lemma target_metric : MetricAt 58999 S.g (S.F x) :=
  p.target.metric.lower (by have := S.high; enat_omega)

lemma pull : MetricAt 58999 (pullMetric S.F S.g) x :=
  p.target_metric.pull (F_reg p.ready) p.det

lemma factor_pos : 0 < (S.R x)⁻¹ ^ 2 := pow_pos (inv_pos.mpr p.pos) _

lemma dn : DNAt 50000 S.g' x := by
  have c : CAt 3 S.F x := (F_reg p.ready).lower (by decide)
  have h : MetricAt 2 S.g (S.F x) := p.target_metric.lower (by decide)
  constructor
  · exact (p.pull.conformal (f := fun y => (S.R y)⁻¹ ^ 2)
      (by est [p.R_reg]; exact p.pos.ne') p.factor_pos.ne').lower (by decide)
  · exact (p.ready.form p.strip p.target.form.lorentz).smul p.factor_pos
  · intro hy
    have v : 0 < uncY (S.F x) := p.ratio ▸ mul_pos hy p.pos
    apply vac_congr (p.germ.mono fun _ e => e.phys_eq)
    refine vac_pull ?_ c p.det (p.target.vac v)
    exact phys_metric p.target.form.ret_neg v h
  · intro hy
    unfold g'
    rw [weyl_conformal (by decide) (p.pull.lower (by decide)) (p.R_reg.lower (by decide)) p.pos.ne',
      weyl_pull h c p.det, p.target.weyl_zero (p.path hy).target.1.y, Arr4.zero_pull, smul_zero]

lemma speed (hy : uncY x = 0) : N x (S.g' x) = U x := by
  rw [g', (p.path hy).R_one, inv_one, one_pow, one_smul, (p.path hy).normal]

end Good

/-! ## Corner normalization -/

/-- On the edge, formula for new section metric in terms of old. -/
lemma sect_edge (e : S.seed.Edge x) {v w}
    (hv : dir x ⬝ᵥ v = 0) (hw : dir x ⬝ᵥ w = 0) :
    S.R x^2 * sect x (S.g' x) v w =
      sect (S.H x) (S.g (S.H x))
        (fderiv ℝ S.α (dir x) v) (fderiv ℝ S.α (dir x) w) := by
  have hx : ret x < 0 := e.neg
  have d {V} (hV : dir x ⬝ᵥ V = 0) :
      fderiv ℝ S.F x (A x V) = fderiv ℝ S.H x (A x V) :=
    e.agree_d (du_A hx hV)
  rw [sect, g', Mat.smul_bil, smul_eq_mul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ (edge_R_pos e).ne', one_pow, one_mul, pull_bil, F_edge e,
    d hv, d hw, S.H_bil hx (S.H_dn hx e.y).form, dir_A hx hv, dir_A hx hw]

variable (S) (hn : len n = 1)
include hn

lemma on_edge (ht : t ∈ Icc 0 S.top) : S.seed.Edge (byY n t) :=
  ⟨byY_u hn, by unfold Seed.strip; rw [byY_y hn]; exact ht⟩

lemma corner : S.seed.Edge (byY n 0) := S.on_edge hn (left_mem_Icc.mpr S.pos.le)

lemma H_point : S.H (byY n t) = byY (S.α n) (S.warp n t) := by
  rw [H, byY_dir hn, byY_y hn]; rfl

lemma R_point (ht : t ∈ Icc 0 S.top) (hb : S.cap.b t = t^2) :
    S.R (byY n t) = 1 + S.coef n * t := by
  have e := S.on_edge hn ht
  have p := edge_good e
  by_cases h : t = 0
  · rw [(p.path ((byY_y hn).trans h)).R_one, h, mul_zero, add_zero]
  · have d := p.ratio
    rw [byY_y hn, F_edge e, S.H_point hn, byY_y (S.α_unit (ne0 hn)), warp, hb] at d
    exact mul_left_cancel₀ h (d.trans (by ring))

variable {v w : X 3} (hv : n ⬝ᵥ v = 0) (hw : n ⬝ᵥ w = 0)
include hv hw

/-- Near corner this becomes a differentiable identity in y. -/
lemma sheets :
    (fun t => (1 + S.coef n * t)^2 * sheet S.g' n v w t) =ᶠ[𝓝[≥] (0 : ℝ)]
      sheet S.g (S.α n) (fderiv ℝ S.α n v) (fderiv ℝ S.α n w) ∘ S.warp n := by
  filter_upwards [S.cap.zero.filter_mono nhdsWithin_le_nhds, Icc_mem_nhdsGE S.pos] with t hb ht
  rw [← S.R_point hn ht hb, sheet, sect_edge (S.on_edge hn ht) (by rw [byY_dir hn, hv])
    (by rw [byY_dir hn, hw]), byY_dir hn, S.H_point hn]
  rfl

lemma sheet0 : sheet S.g' n v w 0 = v ⬝ᵥ w := by
  have d := (S.sheets hn hv hw).self_of_nhdsWithin (mem_Ici.mpr le_rfl)
  dsimp only [Function.comp_apply] at d
  rw [mul_zero, add_zero, one_pow, one_mul, S.warp0] at d
  exact d.trans (Band.turn_round S.low S.mid S.round hn hv hw)

/-- Derivative identity at corner. Compare negative y derivatives
using the sheet relation; warp has derivative one here. -/
lemma d_corner :
    dSect S.g' (byY n 0) v w =
      (S.formL n).bil v w + 2 * S.coef n * (v ⬝ᵥ w) := by
  have dg : CAt 1 S.g (byY (S.α n) (S.warp n 0)) := by
    rw [S.warp0]; exact (S.pin_scr (ne0 hn)).met1.reg
  have dg' : CAt 1 S.g' (byY n 0) :=
    (edge_good (S.corner hn)).dn.metric.reg.lower (by decide)
  have sq : HasDerivAt (fun t => (1 + S.coef n * t)^2) (2 * S.coef n) 0 := by
    apply hasDerivWithinAt_univ.mp; est; simp
  have d1 := sq.fun_mul (dsheet hn dg' v w)
  have d2 := (dsheet (S.α_unit (ne0 hn)) dg (fderiv ℝ S.α n v) (fderiv ℝ S.α n w)).comp 0
    (S.warp_deriv n 0)
  have d := (uniqueDiffWithinAt_Ici _).eq_deriv _ d1.hasDerivWithinAt
    (d2.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (S.sheets hn hv hw) (mem_Ici.mpr le_rfl))
  rw [S.sheet0 hn hv hw, mul_zero, add_zero, one_pow, one_mul, S.warp0, S.warp'0, mul_one,
    show byY (S.α n) 0 = S.pin n from rfl, ← S.formL_bil (ne0 hn)] at d
  price only [d]

omit hn hv hw

lemma corner_spec (hu : ret x = -1) (hy : uncY x = 0) :
    Round x (S.g' x) ∧
      ∀ v w, IsPair x (S.g' x) v w → chiTrace S.g' x v w = -1 := by
  have hx : ret x < 0 := by price
  have hn := len_dir hx
  have e : byY (dir x) 0 = x := by rw [byY, ← hu, ← hy, projectBasic_self hx]
  have r : Round x (S.g' x) := by
    intro a b ha hb
    have h := S.sheet0 hn ha hb
    rwa [sheet, e] at h
  refine ⟨r, fun a b h => ?_⟩
  have ha := h.tan₁
  have hb := h.tan₂
  have aa := (r a a ha ha).symm.trans h.norm₁
  have bb := (r b b hb hb).symm.trans h.norm₂
  have ab := (r a b ha hb).symm.trans h.orth
  rw [← e, chiTrace, S.d_corner hn ha ha, S.d_corner hn hb hb,
    aa, bb, coef, trace3 _ (dot_dir hx) ha hb aa bb ab]
  ring

/-! ## Isotopy at the join -/

def target (s : ℝ) := (1-s)*S.a + s*(-1)

lemma target_mem (hs : s ∈ Icc 0 1) : S.target s ∈ S.I :=
  convex_Icc (𝕜 := ℝ) _ _ S.low S.mid (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel _ _)

include hn

lemma edge_cut : S.seed.Edge (cut n) :=
  S.on_edge hn ⟨zero_le_one, S.above.le⟩

/-- Maps joining cut to joining cut via α. -/
lemma F_cut : S.F (cut n) = cut (S.α n) := by
  rw [F_edge (S.edge_cut hn), show cut n = byY n 1 from rfl,
    S.H_point hn, S.warp_high _ (by price)]
  rfl

lemma gauges : ∀ᶠ w in 𝓝 (cut n), GaugeAt S.g S.g' S.F w := by
  have e := S.edge_cut hn
  have y : uncY (cut n) = 1 := byY_y hn
  have t : Icc (1/2) S.top ∈ 𝓝 (uncY (cut n)) := by
    rw [y]; exact Icc_mem_nhds (by price) S.above
  filter_upwards [raw_ev e, (near uncY (cut n) (by est; exact e.neg)) t] with w p hw
  change uncY w ∈ Icc _ _ at hw
  refine ⟨(F_reg p.ready).lower (by decide), p.phys_eq, fun hu => ?_⟩
  have m : S.seed.Edge w := ⟨hu, by change uncY w ∈ Icc 0 S.top; price⟩
  rw [F_edge m]
  exact ⟨S.H_u m.neg, by rw [S.H_y m.neg, S.warp_high _ hw.1]⟩

omit hn

/-- The beta-path uses intermediate cuts, from inverse of α to identity. -/
def changeGauge : GaugeChange S.g S.g' where
  F := S.F
  acts := S.gauges
  beta p := S.sky.turn (-1) (S.target p.1) p.2
  beta_reg := by
    intro s n hs hn
    have c := S.sky_ok.joint S.mid (S.target_mem hs) (ne0 hn)
    have tc : CAt 4000 S.target s := by unfold target; est
    exact (c.lower (by have := S.high; enat_omega)).comp (s, n)
      (f := fun z => (S.target z.1, z.2)) ((tc.comp (s, n) contDiffAt_fst).prodMk contDiffAt_snd)
  beta_unit := by
    intro s n hs hn
    change len (S.sky.turn (-1) (S.target s) n) = 1
    exact S.sky_ok.unit S.mid (S.target_mem hs) (ne0 hn)
  beta_rank := by
    intro s n hs hn
    change AngleRank (S.sky.turn (-1) (S.target s)) n
    exact Band.turn_rank S.mid (S.target_mem hs) hn
  beta_zero := by
    intro z hz
    have t : S.target 0 = S.a := by simp [target]
    rw [t]
    change S.F (cut (S.undo z)) = _
    rw [S.F_cut (S.undo_unit (ne0 hz)), S.α_undo hz]
  beta_one := by
    intro z hz
    have t : S.target 1 = -1 := by simp [target]
    rw [t, Sky.turn_self, ang_of_mem hz]

/-! ## The normalized band -/

/-- Compactness around the edge. -/
lemma good_band :
    ∃ r ∈ Ioo 0 1, ∀ x ∈ base (band r), S.Good x := by
  let P (u y : ℝ) := ∀ z, ret z = u → uncY z = y → S.seed.strip z → S.Good z
  have h (y) (hy : y ∈ Icc 0 S.top) : ∀ᶠ q in 𝓝 (-1, y), P q.1 q.2 :=
    planar_guard (by price) fun z hu hz => edge_near
      (S := S) ⟨hu, show uncY z ∈ Icc _ _ by rw [hz]; exact hy⟩
  obtain ⟨δ, hδ, ok⟩ := Metric.eventually_nhds_iff.mp
    (eventually_all_compact (p := P) isCompact_Icc h)
  obtain ⟨r, hr, hr'⟩ := exists_between (show 0 < min δ (S.d/2) by price [S.width])
  refine ⟨r, by price [S.width], fun x hx => ?_⟩
  obtain ⟨hu : ret x ∈ Icc _ _, hy : uncY x ∈ Icc _ _⟩ := hx
  have hv : uncY x ∈ Icc 0 S.top := by unfold top; price
  exact ok (y := ret x) (by rw [Real.dist_eq]; price) _ hv x rfl rfl hv

/-- The new band: the remaining roundness conclusion follows
by applying propagation to it. -/
lemma normalized :
    ∃ r ∈ Ioo 0 1, DNOn 50000 S.g' (band r) ∧
      ∀ x ∈ base (band r), uncY x = 0 → Normal S.g' x := by
  obtain ⟨r, hr, h⟩ := S.good_band
  let B : Band := ⟨50000, by decide, S.g', r, hr, fun x hx => (h x hx).dn⟩
  have atcut : B.AtCut (-1) := fun _ hu hy => (S.corner_spec hu hy).1
  refine ⟨r, hr, B.dn, fun x hx hy => ⟨?_, (h x hx).speed hy, fun hu => (S.corner_spec hu hy).2⟩⟩
  exact Band.propagate (B := B) (fun z e => (h z e.mem).speed e.y) atcut ⟨hx.1, hy⟩

end Stage

end Gauge

/-- Normalize an optical collar which begins with round Scri section,
preserving the joining cut as recorded by `GaugeChange`. -/
public theorem regauge {d : ℝ} (hd : d ∈ Ioo 0 1) {h : X 4 → Mat 4}
    (dn : Opt.DNOn 60000 h (Opt.band d))
    (round : ∀ x ∈ base {(-1-d, 0)}, Opt.Round x (h x)) :
    ∃ r ∈ Ioo 0 1, ∃ g,
      Opt.DNOn 50000 g (Opt.band r) ∧
      (∀ x ∈ base (Opt.band r), uncY x = 0 → Opt.Normal g x) ∧
      Nonempty (GaugeChange h g) := by
  let S : Gauge.Stage :=
    ⟨⟨60000, by decide, h, d, hd, dn⟩, le_rfl,
      fun x hu hy => round x (show (ret x, uncY x) = _ from Prod.ext hu hy)⟩
  obtain ⟨r, hr, n, c⟩ := S.normalized
  exact ⟨r, hr, S.g', n, c, ⟨S.changeGauge⟩⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Ref
