module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ray.RayHamilton
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.ToolChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound

/-!
# Markers along the leg

Use a logarithmic time parametrization between exit and seam.
At fixed parameter we label points by (shifted) retarded time and
angle, encoded as Cartesian `y` like `Ray.Hamilton`. In these
coordinates the relevant root of the null Hamiltonian tends to
zero through the required order, despite the long propagation time.
This gives propagation of stamps or cuts.

We explicitly normalize the null quadratic. To see smallness of
its constant term, it matters how close `dt - dr` is to null
(`Drift.sharp`). Conormal estimates suffice; expressed in the
propagation chart they give ordinary jet estimates.

Cf. SB ADe2–3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.MarkerProof

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

sb_fix_matrix

noncomputable section

section

open Set Filter Ultra Past Align Exit
open Past.LR (t)
open Launch (bh)
open Layer (grade)
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open SmoothBranching.Extensions Ultra.Extensions
open scoped RealArith Ultra.Auction

open Ray Ray.Hamilton

/-! ## Frame calculation -/

def tang (θ v : V 3) := v - (θ ⬝ᵥ v) • θ

lemma orth {θ : V 3} (hθ : rad θ = 1) (v : V 3) :
    tang θ v ⬝ᵥ θ = 0 := by
  rw [tang, sub_dotProduct, smul_dotProduct, ← rad_sq, hθ, one_pow, smul_eq_mul, mul_one,
    dotProduct_comm v, sub_self]

def dt : V 4 := tx 1 0

lemma dot_dt (v : V 4) : v ⬝ᵥ dt = v 0 := by rw [dt, tx_single_zero, dotProduct_single_one]

lemma dot_tx (v : V 4) (a : ℝ) (p : V 3) : v ⬝ᵥ tx a p = v 0 * a + sp v ⬝ᵥ p := by
  rw [dotProduct, Fin.sum_univ_succ]
  rfl

lemma dot_ext {a b : V 4} (h : ∀ v, v ⬝ᵥ a = v ⬝ᵥ b) : a = b :=
  funext fun i => by simpa only [single_one_dotProduct] using h (Pi.single i 1)

/-- Spatial label covector. Here `a` is transverse compression. -/
def dy (θ : V 3) (a : ℝ) (p : V 3) : V 4 :=
  (θ ⬝ᵥ p) • tx 1 (-θ) + a • tx 0 (tang θ p)

/-- Differential of the ray chart. Here `d` is the time scale. -/
def frame (θ : V 3) (a d : ℝ) (v : V 4) : V 4 :=
  tx (d * v 0) (a⁻¹ • tang θ (sp v) + (d * v 0 - θ ⬝ᵥ sp v) • θ)

lemma frame_dual {θ : V 3} {a : ℝ} (hθ : rad θ = 1) (ha : a ≠ 0) (d : ℝ) (v : V 4) (p : V 3) :
    frame θ a d v ⬝ᵥ dy θ a p = v ⬝ᵥ tx 0 p := by
  have h : tang θ (sp v) ⬝ᵥ tang θ p =
      sp v ⬝ᵥ p - (θ ⬝ᵥ sp v) * (θ ⬝ᵥ p) := by
    rw [tang.eq_def θ p, dotProduct_sub, dotProduct_smul, orth hθ, smul_zero, sub_zero, tang,
      sub_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dy, dotProduct_add, dotProduct_smul, dot_tx, frame, tx_zero, sp_tx,
    dotProduct_neg, add_dotProduct, smul_dotProduct, smul_eq_mul, mul_zero, zero_add]
  rw [orth hθ, ← rad_sq, hθ, h, dotProduct_comm θ (tang θ p), orth hθ, mul_zero, mul_zero,
    add_zero, mul_inv_cancel_left₀ ha]
  ring

structure Frame (J : Mat 4 4) (μ : ℝ) (θ : V 3) (a d : ℝ) : Prop where
  mul (v : V 4) : J *ᵥ v = μ • frame θ a d v
  μ_pos : 0 < μ
  radial : rad θ = 1
  compressed : 0 < a
  monotone : 0 < d

namespace Frame

variable {J : Mat 4 4} {μ : ℝ} {θ : V 3} {a d : ℝ} (h : Frame J μ θ a d)
include h

lemma time : Jᵀ *ᵥ (μ⁻¹ • (d⁻¹ • dt)) = dt := by
  apply dot_ext
  intro v
  rw [dot_transpose_mulVec, h.mul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
    dot_dt, dot_dt, frame, tx_zero, inv_smul_smul₀ h.μ_pos.ne', smul_eq_mul,
    inv_mul_cancel_left₀ h.monotone.ne']

lemma space (p : V 3) : Jᵀ *ᵥ (μ⁻¹ • dy θ a p) = tx 0 p := by
  apply dot_ext
  intro v
  rw [dot_transpose_mulVec, h.mul, dotProduct_smul, smul_dotProduct, inv_smul_smul₀ h.μ_pos.ne',
    frame_dual h.radial h.compressed.ne']

lemma det : J.det ≠ 0 := by
  rw [← Matrix.det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  intro v
  refine ⟨v 0 • μ⁻¹ • d⁻¹ • dt + μ⁻¹ • dy θ a (sp v), ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, h.time, h.space, dt, ← tx_smul, ← tx_add, mul_one,
    add_zero, smul_zero, zero_add, tx_sp]

lemma temporal {G : Mat 4 4} (hg : Sliced G) : ((Cone.ofSlice G).pull J).temporal dt := by
  rw [← h.time, Cone.pull_temporal _ h.det]
  rw [dt, tx_single_zero]
  exact (hg.temporal.smul (inv_pos.mpr h.monotone)).smul (inv_pos.mpr h.μ_pos)

lemma quad (G F : Mat 4 4) {c : ℝ} (he : G = c • F) (hc : 0 < c) (p : V 3) :
    ∃ L : ℝ, 0 < L ∧
      1 * bil (pull G J)⁻¹ dt dt = L * (d⁻¹ * bil F⁻¹ dt dt) ∧
      bil (pull G J)⁻¹ dt (tx 0 p) = L * bil F⁻¹ dt (dy θ a p) ∧
      bil (pull G J)⁻¹ (tx 0 p) (tx 0 p) = 1 * L * (d * bil F⁻¹ (dy θ a p) (dy θ a p)) := by
  refine ⟨μ⁻¹ ^ 2 * c⁻¹ * d⁻¹, mul_pos (mul_pos (pow_pos (inv_pos.mpr h.μ_pos) _) (inv_pos.mpr hc))
    (inv_pos.mpr h.monotone), ?_, ?_, ?_⟩
  · conv_lhs => rw [← h.time]
    rw [bil_inv_pull _ h.det, he, mat_inv_real_smul]
    simp only [smul_bil, bil_smul_left, bil_smul_right]
    ring
  · conv_lhs => rw [← h.time, ← h.space]
    rw [bil_inv_pull _ h.det, he, mat_inv_real_smul]
    simp only [smul_bil, bil_smul_left, bil_smul_right]
    ring
  · rw [← h.space, bil_inv_pull _ h.det, he, mat_inv_real_smul, one_mul, mul_assoc _ d⁻¹,
      inv_mul_cancel_left₀ h.monotone.ne']
    simp only [smul_bil, bil_smul_left, bil_smul_right]
    ring

end Frame

/-! ## Chart -/

structure Plan where
  b : Band
  R : ℝ

variable [Request] [Design]

namespace Plan

variable [Moment] (P : Plan)

def lo := start P.b P.R
def hi := 2 * r0 / m + P.b.shift

def len := Real.log P.hi - Real.log P.lo

def time := spanTime P.lo P.hi

def d (t : ℝ) := P.time t * P.len
def a (t : ℝ) (y : V 3) := rad y / (P.time t - rad y)

def out (t : ℝ) (y : V 3) := outPt (P.time t) (rad y) (dir y)

def map (x : V 4) := rise P.b (P.out (x 0) (sp x))

def chart (s : Segment) : Chart where
  W := s.wall
  K := s.K
  Φ := P.map
  α := tag ∘ seam (2 * P.R) 1
  β := seam (2 * r0) m

lemma cd_time {k : ℕ∞ω} : ContDiff ℝ k P.time := by unfold time spanTime; fun_prop

lemma cd_map {x : V 4} {k : ℕ∞ω} (hx : sp x ≠ 0) : ContDiffAt ℝ k P.map x := by
  have ht : ContDiffAt ℝ k (fun z : V 4 => P.time (z 0)) x :=
    P.cd_time.contDiffAt.comp x (by fun_prop)
  exact (cd_rise P.b).contDiffAt.comp x (ht.tx ((ht.sub
    ((contDiffAt_rad hx).comp x contDiff_sp.contDiffAt)).smul
      ((contDiffAt_dir hx).comp x contDiff_sp.contDiffAt)))

lemma map_deriv {f : ℝ → V 4} {t : ℝ} {v : V 4}
    (hf : HasDerivAt f v t) (hx : sp (f t) ≠ 0) :
    HasDerivAt (P.map ∘ f)
      (m • frame (dir (sp (f t))) (P.a (f t 0) (sp (f t))) (P.d (f t 0)) v) t := by
  have ht : HasDerivAt (fun x => P.time (f x 0)) (P.d (f t 0) * v 0) t :=
    (spanTime_deriv ..).comp t (hasDerivAt_pi.mp hf 0)
  have hr := (differentiableAt_rad hx).hasFDerivAt.comp_hasDerivAt t hf.sp
  have hθ := (differentiableAt_dir hx).hasFDerivAt.comp_hasDerivAt t hf.sp
  rw [fderiv_rad hx] at hr
  rw [fderiv_dir hx] at hθ
  rw [frame, a, inv_div, div_eq_mul_inv, ← smul_smul (P.time (f t 0) - _)]
  exact ((ht.tx ((ht.sub hr).smul hθ)).add_const (tx (-P.b.shift) 0)).const_smul m

lemma jac_apply {x : V 4} (hx : sp x ≠ 0) (v : V 4) :
    jac (flat 4) (flat 4) P.map x *ᵥ v =
      m • frame (dir (sp x)) (P.a (x 0) (sp x)) (P.d (x 0)) v := by
  let f := fun t : ℝ => x + t • v
  have hf : HasDerivAt f v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have h0 : f 0 = x := by rw [show f 0 = x + (0 : ℝ) • v from rfl, zero_smul, add_zero]
  rw [jac_mulVec, ← h0]
  have hy : sp (f 0) ≠ 0 := h0.symm ▸ hx
  exact (((P.cd_map hy).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hf).unique
    (P.map_deriv hf hy)

lemma jac_frame {t : ℝ} {y : V 3} (h : 0 < P.len) (hy : 0 < rad y) (hr : rad y < P.time t) :
    Frame (jac (flat 4) (flat 4) P.map (tx t y)) m (dir y) (P.a t y) (P.d t) := by
  have hx : y ≠ 0 := rad_eq_zero.not.mp hy.ne'
  refine ⟨fun v => ?_, m_pos, rad_dir hx, div_pos hy (sub_pos.mpr hr), mul_pos (hy.trans hr) h⟩
  rw [jac_apply _ (by rwa [sp_tx]), sp_tx, tx_zero]

/-! ### Normalized coefficients -/

def ang (x : Param) := dir x.2.1
def point (x : Param) := P.out x.1 x.2.1
def jacTime (x : Param) := P.d x.1
def compression (x : Param) := P.a x.1 x.2.1
def label (x : Param) := dy (ang x) (P.compression x) x.2.2

variable (s : Segment)

def A (x : Param) := (inCore P.b s.g (P.point x))⁻¹
def a₁ (x : Param) := (P.jacTime x)⁻¹ * bil (P.A s x) dt dt
def d₁ (x : Param) := bil (P.A s x) dt (P.label x)
def c₁ (x : Param) := P.jacTime x * bil (P.A s x) (P.label x) (P.label x)

structure Center (x : Param) : Prop where
  len : 0 < P.len
  rad_pos : 0 < rad x.2.1
  lt : rad x.2.1 < P.time x.1
  interior : r (rise P.b (P.point x)) < π / 2

variable {P} {x : Param}

lemma map_tx : P.map (tx x.1 x.2.1) = rise P.b (P.point x) := by rw [map, sp_tx, tx_zero, point]

lemma Center.ne (h : P.Center x) : x.2.1 ≠ 0 := rad_eq_zero.not.mp h.rad_pos.ne'

lemma Center.cd (h : P.Center x) {k : ℕ∞ω} :
    ContDiffAt ℝ k P.map (tx x.1 x.2.1) :=
  P.cd_map (by rw [sp_tx]; exact h.ne)

lemma Center.continuous (h : P.Center x) : ContinuousAt (rise P.b ∘ P.point) x := by
  unfold Function.comp
  simp only [← map_tx]
  exact ContinuousAt.comp (f := fun z : Param => tx z.1 z.2.1)
    (h.cd (k := 0)).continuousAt (continuousAt_fst.tx continuousAt_snd.fst)

lemma Center.eventually (h : P.Center x) : ∀ᶠ y in 𝓝 x, P.Center y := by
  have hr : ContinuousAt (fun x : Param => rad x.2.1) x :=
    continuous_rad.continuousAt.comp continuousAt_snd.fst
  have ht := (P.cd_time (k := 0)).continuous.continuousAt.comp
    (show ContinuousAt Prod.fst x from continuousAt_fst)
  filter_upwards [hr.eventually (lt_mem_nhds h.rad_pos), hr.eventually_lt ht h.lt,
    ((continuous_rad.comp continuous_sp).continuousAt.comp h.continuous).eventually
      (gt_mem_nhds h.interior)] with y hr hlt hb
  exact ⟨h.len, hr, hlt, hb⟩

lemma Center.factor_pos (h : P.Center x) : 0 < Canvas.factor 1 (rise P.b (P.point x)) :=
  Canvas.factor_pos zero_lt_one (by rw [one_mul]; exact h.interior)

lemma Center.frame (h : P.Center x) :
    Frame (jac (flat 4) (flat 4) P.map (tx x.1 x.2.1)) m (ang x) (P.compression x) (P.jacTime x) :=
  P.jac_frame h.len h.rad_pos h.lt

lemma Center.temporal (h : P.Center x) (hs : Sliced (s.g (rise P.b (P.point x)))) :
    (P.chart s).temporal (tx x.1 x.2.1) :=
  h.frame.temporal (G := s.g (P.map (tx x.1 x.2.1))) (by rwa [map_tx])

lemma Center.pos (h : P.Center x) :
    0 < s.wall.Ω (P.map (tx x.1 x.2.1)) := by
  rw [map_tx]
  exact div_pos h.factor_pos zero_lt_one

lemma Center.quad (h : P.Center x) :
    ∃ L : ℝ, 0 < L ∧
      1 * ((P.chart s).quad x).a = L * P.a₁ s x ∧
      ((P.chart s).quad x).d = L * P.d₁ s x ∧
      ((P.chart s).quad x).c = 1 * L * P.c₁ s x := by
  refine h.frame.quad (s.g (P.map (tx x.1 x.2.1))) (inCore P.b s.g (P.point x))
    ?_ (pow_pos h.factor_pos 2) x.2.2
  rw [map_tx]
  exact (Canvas.coat_phys zero_lt_one (by rw [one_mul]; exact h.interior)).symm

/-! ### Cancellation for the last coefficient

The null-null part is an exact contraction of `sway`; for
null-tangential slots here only the cancellation for Minkowski
is needed. -/

def ρ (x : Param) := ang x ⬝ᵥ x.2.2

def ν (x : Param) := tx 1 (-ang x)
def σ (x : Param) := tx 0 (tang (ang x) x.2.2)

lemma d₁_eq (P : Plan) (s : Segment) (x : Param) :
    P.d₁ s x = -ρ x + bil (P.A s x - eta 4) dt (P.label x) := by
  have e : bil (eta 4) dt (P.label x) = -ρ x := by
    rw [dt, bil_eta, tx_zero, sp_tx, zero_dotProduct, add_zero, one_mul, label, dy,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, tx_zero, tx_zero, smul_zero, add_zero,
      smul_eq_mul, mul_one, ρ]
  rw [d₁, sub_bil, e, add_sub_cancel]

lemma Center.null (h : P.Center x) : nullForm (P.point x) = ν x := by
  rw [nullForm, point, out, ang_outPt h.lt (rad_dir h.ne), ν, ang]

lemma Center.bil_null (h : P.Center x) :
    bil (P.A s x) (ν x) (ν x) =
      -(sway (inCore P.b s.g) (P.point x) ⬝ᵥ ang x) := by
  rw [sway, h.null, A, bil, dotProduct_comm (ν x)]
  generalize (inCore P.b s.g (P.point x))⁻¹ *ᵥ ν x = v
  rw [ν, dot_tx, mul_one, dotProduct_neg, sub_dotProduct, smul_dotProduct]
  rw [point, out, ang_outPt h.lt (rad_dir h.ne), ang, ← rad_sq,
    rad_dir h.ne, one_pow, smul_eq_mul, mul_one, neg_sub]
  rfl

lemma Center.c₁_eq (h : P.Center x) :
    P.c₁ s x = P.jacTime x *
      ((ρ x) ^ 2 * (-(sway (inCore P.b s.g) (P.point x) ⬝ᵥ ang x)) +
       P.compression x * (ρ x * (
        bil (P.A s x - eta 4) (ν x) (σ x) + bil (P.A s x - eta 4) (σ x) (ν x))) +
       (P.compression x) ^ 2 * bil (P.A s x) (σ x) (σ x)) := by
  have hθ : rad (ang x) = 1 := rad_dir h.ne
  have e : bil (eta 4) (ν x) (σ x) = 0 := by
    rw [ν, σ, bil_eta, tx_zero, tx_zero, sp_tx, sp_tx, neg_dotProduct,
      dotProduct_comm, orth hθ]; ring
  have e' : bil (eta 4) (σ x) (ν x) = 0 := by
    rw [σ, ν, bil_eta, tx_zero, tx_zero, sp_tx, sp_tx, dotProduct_neg,
      orth hθ]; ring
  rw [sub_bil, e, sub_bil, e', ← h.bil_null, c₁,
    show P.label x = ρ x • ν x + P.compression x • σ x from rfl]
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right]
  congr 1
  ring

end Plan

/-! ## Tiny Hamiltonian -/

section
variable [Scene]

structure Setup (P : Hy Plan) (x : Hy Param) : Prop where
  center : Ev (P.Center x)
  limited : ‖x‖ ≲ 1
  radial : rad x.2.1 ≐ 1
  lo : Medium P.lo
  hi : Medium P.hi
  time : Medium (P.time x.1)
  long : Ev (1 ≤ P.len)

variable {P : Hy Plan} {x : Hy Param}

namespace Setup
open scoped Ultra.JPrice

variable (h : Setup P x)
include h

omit h in
structure Inputs (x : Hy Param) : Prop where
  ang : AllJetAt .base 1 Plan.ang x
  ρ : AllJetAt .base 1 Plan.ρ x
  σ : AllJetAt .base 1 Plan.σ x
  ν : AllJetAt .base 1 Plan.ν x
  rad : AllJetAt .base 1 (fun y : Param => rad y.2.1) x

lemma inputs : Inputs x := by
  have hr := h.center.mono Plan.Center.rad_pos
  have hj : AllJetAt .base 1 Plan.ang x := by
    unfold Plan.ang
    ajprice [hr, h.radial, h.limited]
  refine ⟨hj, ?_, ?_, ?_, ?_⟩
  · unfold Plan.ρ; ajprice [hj, h.limited]
  · unfold Plan.σ tang; ajprice [hj, h.limited]
  · unfold Plan.ν; ajprice [hj]
  · ajprice [hr, h.radial, h.limited]

lemma coords : Ev (t (P.point x) = P.time x.1 ∧ ret (P.point x) = rad x.2.1) :=
  h.center.mono fun hc => ⟨t_outPt .., ret_outPt hc.lt.le (rad_dir hc.ne)⟩

lemma good : LR.Good (P.point x) :=
  good_of_ret (by aprice [h.coords, h.center.mono Plan.Center.rad_pos])

variable [Sparse]

lemma jt : AllJetAt bh (P.time x.1) (fun z => P.time z.1) x := by
  intro k
  exact spanTime_jet h.lo (s := fun _ => P.hi) h.hi (.const (by aprice []))
    (ξ := Prod.fst) (by ajprice [h.limited])

lemma length : P.len ≐[bh] 1 := by
  have hl := h.long
  unfold Plan.len at *
  aprice [hl, h.lo.log.2, h.hi.log.2]

lemma jacTime : AllJetAt bh (P.time x.1) P.jacTime x := by
  unfold Plan.jacTime Plan.d
  ajprice [h.jt, h.length]

lemma compression : AllJetAt bh (P.time x.1)⁻¹ P.compression x := by
  unfold Plan.compression Plan.a
  ajprice [h.jt, h.inputs.rad, h.radial, h.time.brief]

lemma label : AllJetAt bh 1 P.label x := by
  change AllJetAt bh 1 (fun z => Plan.ρ z • Plan.ν z + P.compression z • Plan.σ z) x
  ajprice [h.compression, h.inputs.ρ, h.inputs.ν, h.inputs.σ, h.time.brief]

variable {k : ℕ}

lemma comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Hy ℝ} {f : Hy (V 4 → E)}
    (hf : CJ bh k a f (P.point x)) : JetAt bh k a (f ∘ P.point) x := by
  refine hf.outgoing h.good (s := fun z : Param => P.time z.1)
    (u := fun z => rad z.2.1) (θ := Plan.ang) (.of_forall rfl)
    ((h.jt k).mono
      (Budget.of_bound _ (Bound.of_ev_eq (h.coords.mono fun e => by rw [e.1]))))
    (by ajprice [h.inputs.rad, h.radial, h.coords])
    ((h.inputs.ang k).mono_budget (Budget.base_le _))
    (h.center.mono Plan.Center.lt) ?_
  exact h.center.mono fun hc => hc.eventually.mono fun _ hy => rad_dir hy.ne

omit h in
structure Background (P : Hy Plan) (s : Hy Segment) (x : Hy Param) (k : ℕ) : Prop where
  flat : JetAt bh k (m * P.time x.1 + (P.time x.1)⁻¹) (fun z => P.A s z - eta 4) x
  sharp : JetAt bh k (m + (P.time x.1)⁻¹ ^ 2)
    (sway (inCore P.b s.g) ∘ P.point) x

variable {s : Hy Segment} (bg : Background P s x k)
include bg

lemma matrix : JetAt bh k 1 (P.A s) x := by
  have hf : JetAt bh k 1 (fun z => (P.A s z - eta 4) + eta 4) x := by
    ajprice [bg.flat, h.time.brief]
  simpa only [sub_add_cancel] using hf

lemma coeffA : JetAt bh k (P.time x.1)⁻¹ (P.a₁ s) x := by
  have he : Ev (P.jacTime x = P.time x.1 * P.len) := .of_forall rfl
  unfold Plan.a₁
  ajprice [he, h.time.brief, h.length, h.jacTime, h.matrix bg]

lemma coeffC : JetAt bh k (m * P.time x.1 + (P.time x.1)⁻¹) (P.c₁ s) x := by
  have he := h.center.mono fun hc => hc.eventually.mono fun _ hy => hy.c₁_eq s
  refine JetAt.congr ?_ he
  ajprice [h.jacTime, h.inputs.ρ, bg.sharp, h.inputs.ang, h.compression, h.inputs.ν,
    h.inputs.σ, bg.flat, h.matrix bg, h.time.brief]

lemma coeffD : JetAt bh k (m * P.time x.1 + (P.time x.1)⁻¹) (fun z => P.d₁ s z + Plan.ρ z) x := by
  simp only [Plan.d₁_eq, neg_add_cancel_comm]
  ajprice [bg.flat, h.label]

lemma tiny [Hamilton.API]
    (r₀ : ℝ) (hr : 0 < r₀) (he : Near (𝓝 r₀) (Plan.ρ x)) :
    Tiny (P.chart s) k x := by
  have hsmall : m * P.time x.1 + (P.time x.1)⁻¹ ≺[bh] 1 := by aprice [h.time.brief]
  obtain ⟨hc, hb⟩ := h.coeffC bg
  refine Hamilton.API.tiny (fun _ => 1) (P.a₁ s) (P.d₁ s) (P.c₁ s)
    (h.center.mono fun h => h.eventually.mono fun _ hy => ⟨zero_lt_one, hy.quad s⟩)
    (by ajprice []) ?_ ?_ ⟨-r₀, neg_neg_of_pos hr, ?_⟩ hc
    (near_zero_iff.mpr (by aprice [hb, hsmall]))
  · obtain ⟨ha, hb⟩ := h.coeffA bg
    exact ⟨ha, by aprice [hb, h.time.brief]⟩
  · have hd : JetAt .base k 1 (fun z => P.d₁ s z + Plan.ρ z) x :=
      ⟨(h.coeffD bg).cd, by aprice [(h.coeffD bg).bound, hsmall]⟩
    simpa only [add_sub_cancel_right] using hd.sub (h.inputs.ρ k)
  · have hd : Near (𝓝 0) (P.d₁ s x + Plan.ρ x) :=
      near_zero_iff.mpr (by aprice [(h.coeffD bg).val, hsmall])
    simpa only [add_sub_cancel_right, zero_sub] using hd.sub he

end Setup

end

/-! ## Geometric range -/

section
omit [Request] [Design]

def labels (b : Band) : Set cyl :=
  {z | b.early + 1 < z.1 ∧ z.1 < b.hi z.2.1}

lemma z_rad (z : cyl) : rad z.2.1 = 1 := sph.rad_incl z.2

lemma labels_open {b : Band} (hb : b.Ok) : IsOpen (labels b) := by
  have ht : Continuous (fun z : cyl => z.1) := continuous_fst
  have hx : Continuous (fun z : cyl => z.2.1) := continuous_subtype_val.comp continuous_snd
  have hh : Continuous (fun z : cyl => b.hi z.2.1) :=
    continuous_iff_continuousAt.mpr fun z =>
      ContinuousAt.comp (f := fun z : cyl => z.2.1)
        ((hb.cd _ (sph.incl_ne_zero z.2)).continuousAt) hx.continuousAt
  exact (isOpen_lt continuous_const ht).inter (isOpen_lt ht hh)

variable {b : Band} {z : cyl}

lemma label_lo (hz : z ∈ labels b) : 1 < z.1 + b.shift := by
  unfold Band.shift; rarith [hz.1]

lemma label_pos (hz : z ∈ labels b) : 0 < z.1 + b.shift :=
  zero_lt_one.trans (label_lo hz)

lemma rad_y (hz : z ∈ labels b) : rad (y b.shift z) = z.1 + b.shift := by
  rw [y, rad_smul, abs_of_pos (label_pos hz), z_rad, mul_one]

lemma dir_y (hz : z ∈ labels b) : dir (y b.shift z) = z.2.1 := by
  rw [y, dir_smul (label_pos hz), dir_eq (z_rad z)]

end

namespace Plan

section
variable [Moment]

structure Good (P : Plan) : Prop where
  band : P.b.Ok
  lo : 0 < P.lo
  hi : P.lo ≤ P.hi
  len : 0 < P.len
  lt (z : cyl) (hz : z ∈ labels P.b) : z.1 + P.b.shift < P.lo
  size : P.hi ≤ 5 * r0 / m
  clear : 5 * r0 < π / 2

structure Route (P : Plan) (s : Segment) : Prop where
  track (p : V 4) (hp : Here P.b P.R p) (hu : 1 ≤ ret p)
      (ht : t (rise P.b p) ≤ 2 * r0) (hr : r (rise P.b p) < π / 2) :
    rise P.b p ∈ s.K ∧ Sliced (s.g (rise P.b p))

/-- Point of phase space. -/
def mark (P : Plan) (z : cyl) (ξ : ℝ) (p : V 3) : Param := (ξ, y P.b.shift z, p)

namespace Good

variable {P : Plan} (hg : Good P) {z : cyl} (hz : z ∈ labels P.b)
  {ξ : ℝ}

include hg

lemma times (hξ : ξ ∈ Icc 0 1) : P.time ξ ∈ Icc P.lo P.hi :=
  spanTime_mem hg.lo hg.hi hξ

include hz

omit hg in
lemma point (ξ : ℝ) (p : V 3) :
    P.point (P.mark z ξ p) = outPt (P.time ξ) (z.1 + P.b.shift) z.2.1 := by
  unfold Plan.point mark out
  rw [dir_y hz, rad_y hz]

lemma where_is (hξ : ξ ∈ Icc 0 1) (p : V 3) :
    Here P.b P.R (P.point (P.mark z ξ p)) ∧
      1 ≤ ret (P.point (P.mark z ξ p)) ∧
      t (rise P.b (P.point (P.mark z ξ p))) ≤ 2 * r0 := by
  rw [point hz]
  have ht := hg.times hξ
  have hr := (hg.lt z hz).trans_le ht.1
  refine ⟨⟨?_, ?_, .inr ?_⟩, ?_, ?_⟩
  · rw [t_outPt]; exact ht.1
  · rw [t_outPt]; exact ht.2.trans hg.size
  · rw [ret_outPt hr.le (z_rad _), ang_outPt hr (z_rad _)]
    rarith [hz.2, hg.band.pos]
  · rw [ret_outPt hr.le (z_rad _)]; exact (label_lo hz).le
  · rw [t_rise, t_outPt, ← le_div_iff₀' m_pos, sub_le_iff_le_add]
    exact ht.2

lemma center (hξ : ξ ∈ Icc 0 1) (p : V 3) : P.Center (P.mark z ξ p) := by
  refine ⟨hg.len, ?_, ?_, ?_⟩
  · exact (rad_y hz).symm ▸ label_pos hz
  · change rad (y _ _) < _
    rw [rad_y hz]
    exact (hg.lt z hz).trans_le (hg.times hξ).1
  · obtain ⟨hh, hr, _⟩ := hg.where_is hz hξ p
    rw [r_rise]
    exact lt_of_le_of_lt ((le_div_iff₀' m_pos).mp
      ((sub_pos.mp (zero_lt_one.trans_le hr)).le.trans hh.hi)) hg.clear

lemma bottom :
    P.b.unshifted (P.point (P.mark z 0 0)) = seam (2 * P.R) 1 z := by
  rw [point hz, time, spanTime_zero hg.lo, Plan.lo, Trek.start]
  apply LR.t_sp_ext
  · rw [seam, LR.t_tx]
    exact (P.b.time_unshifted _).trans (add_sub_cancel_right ..)
  · rw [Band.sp_unshifted, sp_outPt, add_sub_add_right_eq_sub, seam, sp_tx, one_mul]

lemma finish :
    seam (2 * r0) m z = P.map (tx 1 (y P.b.shift z)) := by
  refine Eq.trans ?_ (map_tx (x := P.mark z 1 0)).symm
  rw [point hz, rise_outPt,
    time, spanTime_one (hg.lo.trans_le hg.hi), Plan.hi,
    add_sub_cancel_right, add_sub_cancel_right, mul_div_cancel₀ _ m_pos.ne']
  rfl

lemma on_bottom : seam (2 * P.R) 1 z ∈ Canvas.ball m ∧
    P.b.zone (4 * P.b.gap) (seam (2 * P.R) 1 z) := by
  rw [← hg.bottom hz]
  constructor
  · have hr := (hg.center hz (left_mem_Icc.mpr zero_le_one) 0).interior
    rw [rise, tag, r_smul m_pos] at hr
    exact hr.le
  · rcases (hg.where_is hz (left_mem_Icc.mpr zero_le_one) 0).1.zone with h | h
    · exact .inl h
    · right
      rw [Band.test, Band.ret_unshifted, Band.sp_unshifted, sub_le_iff_le_add]
      exact h.trans (add_le_add (add_le_add le_rfl (by rarith [hg.band.pos])) le_rfl)

lemma span {s : Segment} (hs : P.Route s) (k : ℕ) :
    (P.chart s).Span k P.b.shift z ∧ (P.chart s).temporal (tx 1 (y P.b.shift z)) ∧
      0 < s.wall.Ω (seam (2 * r0) m z) := by
  have hroute (t : ℝ) (ht : t ∈ Icc 0 1) := by
    have ha := hg.where_is hz ht 0
    exact hs.track _ ha.1 ha.2.1 ha.2.2 (hg.center hz ht 0).interior
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨⟨?_, hg.finish hz, (hg.center hz h0 0).temporal s (hroute 0 h0).2,
      ?_, ?_, ?_, ?_⟩,
    (hg.center hz h1 0).temporal s (hroute 1 h1).2, ?_⟩
  · exact (congrArg tag (hg.bottom hz).symm).trans (map_tx (x := P.mark z 0 0)).symm
  · intro t ht
    exact show P.map (tx (P.mark z t 0).1 (P.mark z t 0).2.1) ∈ s.K from
      map_tx.symm ▸ (hroute t ht).1
  · exact fun _ ht => (hg.center hz ⟨ht.1, ht.2.le⟩ 0).pos s
  · exact fun _ ht => (hg.center hz ht 0).cd
  · exact fun _ ht => (hg.center hz ht 0).frame.det
  · rw [hg.finish hz]
    exact (hg.center hz h1 0).pos s

end Good

end
end Plan

variable [Scene]

structure Sized (P : Hy Plan) : Prop where
  good : Ev P.Good
  lo : Medium P.lo
  hi : Medium P.hi
  long : Ev (1 ≤ P.len)

lemma sized [Sparse] {b : Band} {R : Hy ℝ} (hb : b.Ok) (hr : GoodR R) :
    Sized ⟨b, R⟩ := by
  have hl := medium_start b hr
  have ht : Ev (r0 / m ≤ 2 * r0 / m + b.shift ∧ 2 * r0 / m + b.shift ≤ 5 * r0 / m) := by
    simp only [mul_div_assoc]
    have h : Ev (- (r0 / m) ≤ b.shift ∧ b.shift ≤ r0 / m) := by aprice [scales]
    filter_upwards [h] with i hi
    constructor <;> rarith [hi.1, hi.2]
  have hh : Medium (2 * r0 / m + b.shift) := by aprice [scales, ht]
  obtain ⟨C, hc⟩ := hb.bdd
  have he : Ev (0 < start b R ∧ C + b.shift < start b R ∧
      start b R ≤ 2 * r0 / m + b.shift ∧
      Real.exp 1 * start b R ≤ 2 * r0 / m + b.shift) := by
    aprice [ht, hl, m_start b hr, scales.1]
  have h : Ev (1 ≤ (Plan.mk b R).len) := by
    filter_upwards [he] with i hi
    rw [Plan.len, le_sub_iff_add_le]
    have he := Real.log_le_log (mul_pos (Real.exp_pos _) hi.1) hi.2.2.2
    rwa [Real.log_mul (Real.exp_pos _).ne' hi.1.ne', Real.log_exp] at he
  refine ⟨?_, hl, hh, h⟩
  filter_upwards [ht, he, h, core_clear] with i ht he hl h
  exact ⟨hb, he.1, he.2.2.1, zero_lt_one.trans_le hl,
    fun z hz => lt_trans (add_lt_add_left (hz.2.trans_le (abs_le.mp (hc _)).2) _) he.2.1,
    ht.2, by rarith [h, r0_pos]⟩

lemma Sized.setup {P : Hy Plan} (hs : Sized P)
    {x : Hy Param} {x₀ : Param} (hx : Near (𝓝 x₀) x) (hr : 0 < rad x₀.2.1)
    (ht : Ev (x.1 ∈ Icc 0 1)) (hc : Ev (P.Center x)) :
    Setup P x := by
  refine ⟨hc, ?_, ?_, hs.lo, hs.hi, ?_, hs.long⟩
  · obtain ⟨_, _, h⟩ := hx.bounded
    aprice [h]
  · have hn := hx.snd.fst.map_nhds continuous_rad.continuousAt
    obtain ⟨_, _, h⟩ := hn.bounded
    have he := (Near.const _).ev_lt hn (half_lt_self hr)
    aprice [h, he, hr]
  · have he : Ev (P.lo ≤ P.time x.1 ∧ P.time x.1 ≤ P.hi) :=
      (hs.good.and ht).mono fun h => h.1.times h.2
    aprice [hs.lo, hs.hi, he, (show Ev (0 < m) from .of_forall m_pos)]

omit [Request] [Design] [Scene] in
lemma near_ρ {x : Hy Param} {x₀ : Param} (hx : Near (𝓝 x₀) x) (hr : 0 < rad x₀.2.1) :
    Near (𝓝 (Plan.ρ x₀)) (Plan.ρ x) := by
  have h := (contDiffAt_dir (k := 1) (rad_pos_iff.mp hr)).continuousAt
  have ha : ContinuousAt Plan.ang x₀ :=
    ContinuousAt.comp (f := fun x : Param => x.2.1) h continuousAt_snd.fst
  exact hx.map_nhds (ha.dotProduct continuousAt_snd.snd)

/-! ## Passing through -/

variable [Arenas]

abbrev plan (b : Band) (c : Cabin) : Plan := ⟨b, c.R⟩

structure Input (k : ℕ) (u : Use) (b : Band) (c : Hy Cabin) (s : Hy Segment) : Prop where
  low : 2 ≤ k
  band : b.Ok
  sized : Sized (plan b c)
  route : Ev ((plan b c).Route s)
  around : Ev (∃ j, s.wall.Around j s.K)
  drift {p : Hy (V 4)} (hp : Ev (Here b c.R p ∧ 1 ≤ ret p)) :
    Drift u b s.g (k + 2) p

namespace Input

variable {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin} {s : Hy Segment}
  (hi : Input k u b c s)

include hi

lemma spans {z₀ : cyl} (hz₀ : z₀ ∈ labels b) {z : Hy cyl} (hz : Near (𝓝 z₀) z) :
    Ev (((plan b c).chart s).Span k b.shift z ∧
      ((plan b c).chart s).temporal (tx 1 (y b.shift z)) ∧
      0 < s.wall.Ω (seam (2 * r0) m z)) := by
  filter_upwards [hi.sized.good, hi.route, hz.open (labels_open hi.band) hz₀] with i hg hr hz
  exact hg.span hz hr k

lemma through : Through ((plan b c).chart s) b.shift (labels b) :=
  fun _ hz₀ _ hz => (hi.spans hz₀ hz).mono And.right

lemma bottom (y : Hy Rep) {z₀ : cyl} (hz₀ : z₀ ∈ labels b)
    {z : Hy cyl} (hz : Near (𝓝 z₀) z) :
    Ev (seam (2 * c.R) 1 z ∈ (c.port b y).S) := by
  filter_upwards [hi.sized.good, hz.open (labels_open hi.band) hz₀] with i hg hz
  obtain ⟨hm, h⟩ := hg.on_bottom hz
  exact ⟨hm, tx_zero .., h⟩

variable [Sparse]

lemma background {x : Hy Param} (h : Setup (plan b c) x)
    (hp : Ev (Here b c.R ((plan b c).point x) ∧ 1 ≤ ret ((plan b c).point x))) :
    Setup.Background (plan b c) s x (k + 2) := by
  have hu : ret ((plan b c).point x) ≲ 1 := by aprice [h.coords, h.radial]
  constructor
  · exact (h.comp (hi.drift hp).inverse).mono
      (Budget.of_bound _ (Bound.of_ev_eq (h.coords.mono fun e => by rw [e.1])))
  · exact (h.comp ((hi.drift hp).sharp hu)).mono
      (Budget.of_bound _ (Bound.of_ev_eq (h.coords.mono fun e => by rw [e.1])))

variable [Hamilton.API]

lemma passable : Passable ((plan b c).chart s) k b.shift (labels b) where
  low := hi.low
  around := hi.around
  pos _ := label_pos
  span _ hz₀ _ hz := (hi.spans hz₀ hz).mono And.left
  tiny z₀ hz₀ z hz p₀ hpos p hp ξ hξ := by
    obtain ⟨ξ₀, _, hnear⟩ := isCompact_Icc.exists_near hξ
    let x₀ : Param := (ξ₀, y b.shift z₀, p₀)
    let x : Hy Param := (plan b c).mark z ξ p
    have hx : Near (𝓝 x₀) x := by
      have hc : Continuous (y b.shift) :=
        (continuous_fst.add continuous_const).smul (continuous_subtype_val.comp continuous_snd)
      exact hnear.prodMk ((hz.map_nhds hc.continuousAt).prodMk hp)
    have hr : 0 < rad x₀.2.1 := (rad_y hz₀).symm ▸ label_pos hz₀
    have hl := hz.open (labels_open hi.band) hz₀
    have hs := hi.sized.setup hx hr hξ (by
      filter_upwards [hi.sized.good, hl, hξ] with i hg hz hξ
      exact hg.center hz hξ p)
    refine hs.tiny ?_ (Plan.ρ x₀) ?_ (near_ρ hx hr)
    · apply hi.background hs
      filter_upwards [hi.sized.good, hl, hξ] with i hg hz hξ
      obtain ⟨he, hu, _⟩ := hg.where_is hz hξ p
      exact ⟨he, hu⟩
    · change 0 < dir (y b.shift z₀) ⬝ᵥ p₀
      rwa [dir_y hz₀]

end Input

section
omit [Request] [Design] [Scene] [Arenas]

lemma compact_cap (r C : ℝ) : IsCompact (cap r C) := by
  have h := ((isCompact_Icc (a := -r) (b := r)).prod
    (isCompact_univ (X := sph 2))).prod (isCompact_closedBall (0 : V 3) C)
  convert h using 1
  ext z
  simp only [cap, mem_ofPred_eq, mem_prod, mem_Icc, mem_univ, and_true,
    Metric.mem_closedBall, dist_zero_right, abs_le]

lemma cap_margin {r C : ℝ} {z₀ : Stamp} (hz₀ : z₀ ∈ cap r C) {z : Hy Stamp}
    (hz : Near (𝓝 z₀) z) : Ev (z ∈ cap (r + 1) (C + 1)) := by
  have h : Continuous (fun z : Stamp => |z.1.1|) := continuous_fst.fst.abs
  filter_upwards [(hz.map_nhds h.continuousAt).ev_lt (.const _) (hz₀.1.trans_lt (lt_add_one r)),
    hz.snd.norm.ev_lt (.const _) (hz₀.2.trans_lt (lt_add_one C))] with i hr hc
  exact ⟨hr.le, hc.le⟩

end

variable [Sparse] [Hamilton.API]

lemma Input.markers {k : ℕ} {u : Use} {b : Band} {c : Hy Cabin} {s : Hy Segment}
    (hi : Input k u b c s) (y : Hy Rep) : Markers k b c y s where
  stamps r C hlo hhi := by
    have hlabel : ∀ z₀ ∈ cap r C, z₀.1 ∈ labels b :=
      fun z₀ hz₀ => ⟨hlo.trans_le (abs_le.mp hz₀.1).1, (abs_le.mp hz₀.1).2.trans_lt (hhi _)⟩
    rw [ev_and]
    constructor
    · unfold OnSeam
      refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
      obtain ⟨z₀, hz₀, hn⟩ := (compact_cap r C).exists_near hz
      exact hi.bottom y (hlabel z₀ hz₀) hn.fst
    · unfold Across
      refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
      obtain ⟨z₀, hz₀, hn⟩ := (compact_cap r C).exists_near hz
      obtain ⟨z', hn', he⟩ := hi.passable.stamp hi.through z₀ (hlabel z₀ hz₀) z hn
      filter_upwards [he, cap_margin hz₀ hn'] with i he hr
      obtain ⟨p, q, hp, hh, hq⟩ := he
      exact ⟨p, q, hp, hh, z', hr, hq⟩
  cut f d0 hs hc := by
    obtain ⟨d1, hd, he⟩ := hi.passable.sail hi.through f d0 hs (hc.of_le (by unfold cost; omega))
    refine ⟨d1, hd, Ev.and ?_ he⟩
    unfold OnCut
    refine ev_forall.mpr fun x => ?_
    obtain ⟨x₀, hn⟩ := exists_near_of_compactSpace x
    exact hi.bottom y (z₀ := (f x₀, x₀)) (hs x₀) ((hc.eval_near hn).prodMk hn)

public theorem provide : MarkerAPI where
  track {smooth k u b c y s} hk ht ha hK := by
    have hn : ((k + 2 : ℕ) : ℕ∞ω) ≤ grade smooth (k + 1000) := by
      unfold grade; split
      · exact WithTop.coe_le_coe.mpr le_top
      · exact_mod_cast (by omega : k + 2 ≤ k + 1000)
    refine Input.markers (u := u) ⟨by omega, ht.ready.band_ok,
      sized ht.ready.band_ok ht.ready.radius, ?_, ha.mono (fun h => ⟨_, h⟩),
      fun hp => ht.estimates hp hn⟩ y
    filter_upwards [hK, ht.valid] with i hi hv
    exact ⟨fun p hp hu ht hr =>
      ⟨hi p hp hu ht, (hv p hp (show 1 * r _ ≤ _ from (one_mul _).le.trans hr.le)).sliced⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Trek.MarkerProof.provide

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Trek.MarkerProof
