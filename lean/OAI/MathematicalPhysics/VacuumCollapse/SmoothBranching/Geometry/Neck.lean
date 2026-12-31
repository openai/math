module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.PoleStatic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeAPI
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DecArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc

/-!
# Neck model estimates in tilted slices

Proves `Neck.API`. In expanding slices the cost inequality gives
a radial time test on the shoulders and on the pre side. At tangency,
it gives monotonicities strong enough to identify any two-way trapped
orbit in the stated region.

All the axis calculations can be done using a polar auxiliary
model, agreeing in the cap, which has a round null sphere. In
the smooth-horizon design the same method applies globally to
produce strict or north–south edges.

For the pin center direction we use a curve of equilibria in
the family of models with varying tuning parameter. The
hyperbolic side condition is verified by combining the angular
expansion with the conformal symplectic property.

See Xc, Ac3.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Neck

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix DecArith RealArith

open _root_.Filter _root_.Set Bichar
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Auxiliary model without the angular terms k, F in the
potential (same B). -/
def polar (n : Neck) : Neck := { n with k := fun _ => 0, F := fun _ => 0 }

/-- Lesser assumptions for use also on the auxiliary model. -/
structure Base (n : Neck) (H δ C ε s : ℝ) : Prop where
  size : 1 ≤ H
  capsize : δ ∈ Ioc 0 1
  scale : 10000 * H ≤ C
  tilt : ε ∈ Ioc 0 (0.001 / H^2)
  stage : s ∈ Icc 0 1
  c : n.c ∈ Icc 0.2 0.3
  k_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.k θ
  F_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.F θ
  B_cd (θ : V 3) : rad θ = 1 → ContDiffAt ℝ ∞ n.B θ
  k (θ : V 3) : rad θ = 1 → n.k θ ∈ Icc 0 H
  F (θ : V 3) : rad θ = 1 → 0 ≤ n.F θ
  tang (θ : V 3) : rad θ = 1 → θ ⬝ᵥ n.B θ = 0
  cap (θ : V 3) : rad θ = 1 → rad (θ - north) ≤ δ →
    n.k θ = 0 ∧ n.F θ = 0 ∧ n.B θ = θ 2 • θ - north

variable {n : Neck} {H δ C ε s w : ℝ} {cr : Bool} {J : ℕ}
variable {x θ : V 3} {z : V 4}

lemma Tuned.base (hn : n.Tuned H δ cr J) (hC : 10000 * H ≤ C)
    (hε : ε ∈ Ioc 0 (0.001 / H^2)) (hs : s ∈ Icc 0 1) :
    n.Base H δ C ε s :=
  ⟨hn.size, hn.radius, hC, hε, hs, hn.c, hn.k_cd, hn.F_cd, hn.B_cd,
    hn.k, fun θ hθ => (hn.F θ hθ).1, hn.tang, hn.cap⟩

namespace Base
variable (hb : n.Base H δ C ε s)
include hb

lemma H_pos : 0 < H := zero_lt_one.trans_le hb.size
lemma C_pos : 0 < C := by rarith [hb.size, hb.scale]
lemma c_lo : 1/5 ≤ n.c := by darith [hb.c.1]
lemma c_pos : 0 < n.c := by rarith [hb.c_lo]

lemma polar : n.polar.Base H δ C ε s :=
  ⟨hb.size, hb.capsize, hb.scale, hb.tilt, hb.stage, hb.c,
    fun _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, hb.B_cd,
    fun _ _ => ⟨le_rfl, hb.H_pos.le⟩, fun _ _ => le_rfl, hb.tang,
    fun θ hθ hδ => ⟨rfl, rfl, (hb.cap θ hθ hδ).2.2⟩⟩

lemma root : 0 < Real.sqrt n.c := Real.sqrt_pos.mpr hb.c_pos
lemma root_sq : (Real.sqrt n.c)^2 = n.c := Real.sq_sqrt hb.c_pos.le

lemma root_lb : 1/3 ≤ Real.sqrt n.c :=
  Real.le_sqrt_of_sq_le (by rarith [hb.c_lo])

lemma root_ub : Real.sqrt n.c ≤ 1 :=
  (Real.sqrt_le_iff).mpr ⟨zero_le_one, by darith [hb.c.2]⟩

lemma u_eq : n.u s * Real.sqrt n.c = 1-s := div_mul_cancel₀ _ hb.root.ne'

lemma u_lb : 0 ≤ n.u s := div_nonneg (sub_nonneg.mpr hb.stage.2) hb.root.le

lemma u_ub : n.u s ≤ 3 :=
  (div_le_iff₀ hb.root).mpr (by rarith [hb.stage.1, hb.root_lb])

lemma K_bounds (hθ : rad θ = 1) : n.K s θ ∈ Icc 0 (3*H) := by
  obtain ⟨hl, hu⟩ := hb.k _ hθ
  obtain ⟨hs, hs'⟩ := hb.stage
  rw [K]
  exact ⟨by rarith [hs * hl, hs' * hb.root.le],
    by rarith [hs * hu, hs' * hb.H_pos.le, hs' * hb.root_ub, hs, hb.size]⟩

lemma potential_bound (hθ : rad θ = 1) (hw : |w| ≤ 1) (v : ℝ) :
    (v - n.u s)^2 / 10 - 30*H^2 ≤ n.potential s w v θ := by
  obtain ⟨hl, hu⟩ := hb.K_bounds hθ
  rw [potential]
  rarith [hb.stage.1 * hb.F θ hθ, hb.stage.1 * (abs_le.mp hw).1, hb.stage.2,
    hb.c_lo * sq_nonneg (v - n.u s), sq_nonneg (v - n.u s + 5 * n.K s θ),
    hl * hu, hu * hb.H_pos.le, hb.size, hb.size * hb.size]

lemma tilt_ok (hθ : rad θ = 1) (hw : |w| ≤ 1) (v : ℝ) :
    0 < 1 + ε * n.potential s w v θ := by
  have he : ε * H^2 ≤ 1/1000 := by
    darith [(le_div_iff₀ (sq_pos_of_pos hb.H_pos)).mp hb.tilt.2]
  rarith [he, hb.tilt.1 * hb.potential_bound hθ hw v,
    hb.tilt.1 * sq_nonneg (v - n.u s)]

lemma shoulder (hx : rad x = 0.16 ∨ rad x = 0.18) (hw : |w| ≤ 1) :
    0 < n.potential s w (X C x) (angle x) := by
  have hd : 90*H ≤ |X C x - n.u s| := by
    rcases hx with h|h
    · refine le_trans ?_ (le_abs_self _)
      rw [X, h]; darith [hb.scale, hb.u_ub, hb.size]
    · refine le_trans ?_ (neg_le_abs _)
      rw [X, h]; darith [hb.scale, hb.u_lb, hb.size]
  have hs := pow_le_pow_left₀ (by rarith [hb.size]) hd 2
  rw [sq_abs] at hs
  rarith [hb.potential_bound (rad_angle x) hw (X C x), hs, sq_pos_of_pos hb.H_pos]

lemma pre (hθ : rad θ = 1) {v : ℝ} (hv : n.u s ≤ v) :
    n.c * (v - n.u s)^2 ≤ n.potential s 0 v θ := by
  rw [potential]
  rarith [hb.stage.1 * hb.F θ hθ, (hb.K_bounds hθ).1 * hv]

lemma north_data : n.k north = 0 ∧ n.F north = 0 ∧ n.B north = 0 := by
  obtain ⟨hk, hF, hB⟩ := hb.cap _ rad_north (by simpa using hb.capsize.1.le)
  exact ⟨hk, hF, by simpa [north] using hB⟩

lemma north_K : n.K s north = 2*(1-s)*Real.sqrt n.c := by
  rw [K, hb.north_data.1, mul_zero, zero_add]

lemma north_potential (v w : ℝ) :
    n.potential s w v north = n.c * v^2 - (1-s)^2 + s*w := by
  rw [potential, hb.north_K, hb.north_data.2.1, ← hb.u_eq, ← hb.root_sq]
  -- Rewriting c rewrites sqrt c too.
  rw [Real.sqrt_sq hb.root.le]
  rarith

lemma radius_close : |n.radius C s - 0.17| < 0.001 := by
  rw [radius, sub_sub_cancel_left, abs_neg, abs_of_nonneg (div_nonneg hb.u_lb hb.C_pos.le)]
  exact (div_lt_iff₀ hb.C_pos).mpr (by darith [hb.scale, hb.u_ub, hb.size])

lemma radius_in : n.radius C s ∈ Ioo 0.16 0.18 :=
  have ⟨hl, hu⟩ := abs_lt.mp hb.radius_close
  ⟨by darith [hl], by darith [hu]⟩

lemma radius_pos : 0 < n.radius C s := (by norm_num : (0:ℝ) < 0.16).trans hb.radius_in.1

lemma rad_pin : rad (n.pin C s).1 = n.radius C s := by
  rw [pin, rad_smul, rad_north, abs_of_pos hb.radius_pos, mul_one]

lemma angle_pin : angle (n.pin C s).1 = north :=
  (angle_smul hb.radius_pos _).trans (angle_eq rad_north)

lemma pin_inside (cr : Bool) : (n.pin C s).1 ∈ interior (region δ cr) := by
  have hi := mem_interior_locus (x := (n.pin C s).1) (δ := δ)
    (by rw [hb.rad_pin]; exact hb.radius_close) (by rw [hb.angle_pin]; simpa using hb.capsize.1)
  cases cr
  · exact hi
  · exact interior_mono (fun _ hx => locus_shell hx) hi

lemma smooth (hz : sp z ≠ 0) (w : ℝ) :
    ContDiffAt ℝ ∞ (fun p => n.model C ε s p.1 p.2) (w, z) := by
  have hy : sp (tiltRead C ε z) ≠ 0 := by simpa only [tiltRead, Clock.read_sp]
  let θ := angle (sp (tiltRead C ε z))
  have hθ : rad θ = 1 := rad_angle _
  unfold model
  exact cd_tilt (x := w) (g₀ := n.metric C s)
    (C₀ := fun _ => C) (ε₀ := fun _ => ε) contDiffAt_const contDiffAt_const hz
    (cd_metric (x := w) (n₀ := fun _ => n) (C₀ := fun _ => C) (s₀ := fun _ => s)
      (w₀ := fun x => x) contDiffAt_const hb.c_pos
      contDiffAt_const contDiffAt_const contDiffAt_id hy
      ((hb.k_cd θ hθ).comp (f := Prod.snd) (w, θ) contDiffAt_snd)
      ((hb.F_cd θ hθ).comp (f := Prod.snd) (w, θ) contDiffAt_snd)
      ((hb.B_cd θ hθ).comp (f := Prod.snd) (w, θ) contDiffAt_snd))

end Base

/-! ## Tilted metric and its cones -/

/-- Velocity coordinates: derivatives of X, S=−T and angular mismatch. -/
def Xv (C : ℝ) (x : V 3) (v : V 4) : ℝ := dX C x (sp v)

def Sv (C ε : ℝ) (x : V 3) (v : V 4) : ℝ := v 0 + ε * Xv C x v

def drift (n : Neck) (C ε s : ℝ) (x : V 3) (v : V 4) : V 3 :=
  dθ x (sp v) - (s * Sv C ε x v) • n.B (angle x)

def fuel (n : Neck) (C s w : ℝ) (x : V 3) : ℝ :=
  n.potential s w (X C x) (angle x)

lemma bil_model (n : Neck) (C ε s w : ℝ) (hz : sp z ≠ 0) (v v') :
    bil (n.model C ε s w z) v v' =
      let x := sp z
      2 * n.fuel C s w x * Sv C ε x v * Sv C ε x v' +
        (Sv C ε x v * Xv C x v' + Sv C ε x v' * Xv C x v) +
        n.drift C ε s x v ⬝ᵥ n.drift C ε s x v' := by
  rw [model, bil_tilt C ε hz, bil_metric, tiltRead, Clock.read_sp]
  have he (v : V 4) : -v 0 - ε * dX C (sp z) (sp v) = -Sv C ε (sp z) v := by
    rw [Sv, Xv, neg_add, sub_eq_add_neg]
  simp only [form, tx_zero, sp_tx, he, drift, mul_neg, neg_mul, neg_smul, sub_eq_add_neg,
    Xv, fuel]
  rarith

lemma square_model (n : Neck) (C ε s w : ℝ) (hz : sp z ≠ 0) (v) :
    bil (n.model C ε s w z) v v = 2 * Sv C ε (sp z) v *
      (Xv C (sp z) v + n.fuel C s w (sp z) * Sv C ε (sp z) v)
      + rad (n.drift C ε s (sp z) v)^2 := by
  rw [bil_model _ _ _ _ _ hz, rad_sq]
  dsimp only
  rarith

lemma symm_model (n : Neck) (C ε s w : ℝ) (z : V 4) :
    (n.model C ε s w z).IsSymm := by
  unfold model tilt Clock.back Coord.pullback
  exact (symm _ _ _ _ _).pull _

lemma radial_dθ (hx : x ≠ 0) (r : ℝ) : dθ x (r • angle x) = 0 := by
  rw [dθ, fderiv_angle hx, dotProduct_smul, rad_eq_one.mp (rad_angle _), smul_eq_mul,
    mul_one, sub_self, smul_zero]

lemma radial_square (n : Neck) (hz : sp z ≠ 0) {v : V 4} {r S : ℝ}
    (he : sp v = r • angle (sp z))
    (ht : v 0 - ε * (C * r) = S) :
    bil (n.model C ε s w z) v v =
      2 * S * (-C*r + n.fuel C s w (sp z)*S) +
      rad ((s*S) • n.B (angle (sp z)))^2 := by
  have hx : Xv C (sp z) v = -C*r :=
    by rw [Xv, he, dX, dotProduct_smul, rad_eq_one.mp (rad_angle _), smul_eq_mul, mul_one]
  rw [square_model _ _ _ _ _ hz, drift, Sv, hx, he, radial_dθ hz, zero_sub, rad_neg,
    neg_mul, mul_neg, ← sub_eq_add_neg, ht]

namespace Base
variable (hb : n.Base H δ C ε s)
include hb

lemma negative (hz : sp z ≠ 0) (w : ℝ) :
    ∃ v, bil (n.model C ε s w z) v v < 0 := by
  let b := rad ((s*1) • n.B (angle (sp z)))^2
  let r := (n.fuel C s w (sp z) + b/2 + 1) / C
  refine ⟨tx (1 + ε*(C*r)) (r • angle (sp z)), ?_⟩
  rw [radial_square _ hz (S := 1) (sp_tx ..) (by rw [tx_zero, add_sub_cancel_right]),
    neg_mul, show C*r = _ from mul_div_cancel₀ _ hb.C_pos.ne']
  unfold b
  rarith

variable {v : V 4}

omit hb in
private lemma signs {A B U V : ℝ} (hu : 0 < U) (hv : 0 < V)
    (h : A * B ≤ 0) (ht : 0 ≤ U*A - V*B) :
    0 ≤ A ∧ B ≤ 0 := by
  constructor
  · by_contra! ha
    have hb : 0 ≤ B := by by_contra! hb; rarith [h, ha * hb]
    rarith [ht, hu * ha, hv * hb]
  · by_contra! hb
    have ha : A ≤ 0 := by by_contra! ha; rarith [h, ha * hb]
    rarith [ht, hu * ha, hv * hb]

lemma cost (hw : |w| ≤ 1) (hz : sp z ≠ 0)
    (hq : bil (n.model C ε s w z) v v ≤ 0) (ht : 0 ≤ v 0) :
    0 ≤ Sv C ε (sp z) v ∧
      Xv C (sp z) v + n.fuel C s w (sp z) * Sv C ε (sp z) v ≤ 0 := by
  have hu : 0 < 1 + ε*n.fuel C s w (sp z) := hb.tilt_ok (rad_angle _) hw _
  apply signs hu hb.tilt.1
  · rw [square_model _ _ _ _ _ hz] at hq
    rarith [hq, sq_nonneg (rad (n.drift C ε s (sp z) v))]
  · rw [Sv]; rarith [ht]

lemma sliced (hw : |w| ≤ 1) (hz : sp z ≠ 0) :
    Sliced (n.model C ε s w z) := by
  obtain ⟨_, h⟩ := hb.negative hz w
  refine sliced_of_pos (n.symm_model ..) h fun v ht hv => ?_
  rw [square_model _ _ _ _ _ hz, Sv, ht, zero_add]
  by_cases hx : Xv C (sp z) v = 0
  · rw [drift, Sv, ht, hx]
    simp only [mul_zero, add_zero, zero_smul, sub_zero, zero_add]
    refine sq_pos_of_pos (rad_pos_iff.mpr ?_)
    intro he
    have ho : angle (sp z) ⬝ᵥ sp v = 0 :=
      (mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr hb.C_pos.ne')
    rw [dθ, fderiv_angle hz, ho, zero_smul, sub_zero] at he
    have hu := (smul_eq_zero.mp he).resolve_left (inv_ne_zero (rad_pos_iff.mpr hz).ne')
    exact hv (by rw [← tx_sp v, ht, hu]; simp)
  · have hp : 0 < 1 + ε*n.fuel C s w (sp z) := hb.tilt_ok (rad_angle _) hw _
    exact add_pos_of_pos_of_nonneg
      (by rarith [hb.tilt.1 * hp * sq_pos_of_ne_zero hx]) (sq_nonneg _)

lemma regular (hw : |w| ≤ 1) (z : V 4) (hz : sp z ≠ 0) :
    Regular (n.model C ε s w) z := by
  have hc : ContDiffAt ℝ ∞ (n.model C ε s w) z :=
    (hb.smooth hz w).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hc.of_le (by decide), ?_⟩
  filter_upwards [continuous_sp.continuousAt.eventually (eventually_ne_nhds hz)]
    with _ hz
  exact hb.sliced hw hz

lemma test_velocity (hw : |w| ≤ 1) (hz : sp z ≠ 0)
    (hv : (Cone.ofSlice (n.model C ε s w z)).causal v) (hv₀ : v ≠ 0)
    {r : ℝ} (hr : r < n.fuel C s w (sp z)) :
    Xv C (sp z) v + r * Sv C ε (sp z) v < 0 := by
  have ht := (hb.sliced hw hz).causal_pos hv hv₀
  obtain ⟨hs, hq⟩ := hb.cost hw hz hv.1 ht.le
  rcases hs.eq_or_lt with he|he
  · rw [← he, mul_zero, add_zero]
    rw [Sv] at he
    by_contra! h
    rarith [hb.tilt.1 * h, ht, he]
  · rarith [hr * he, hq]

lemma radial (hw : |w| ≤ 1) (hz : sp z ≠ 0) (hq : 0 < n.fuel C s w (sp z)) :
    RadialAt (n.model C ε s w) z := by
  intro v hv hv₀
  have hi := hb.test_velocity hw hz hv hv₀ hq
  rw [Xv, dX, angle_eq_dir hz, neg_mul, zero_mul, add_zero,
    neg_lt_zero, mul_pos_iff_of_pos_left hb.C_pos] at hi
  rw [grad_dot]
  change 0 < fderiv ℝ (rad ∘ sp) z v
  rw [((differentiableAt_rad hz).hasFDerivAt.comp z
    (spCLM 3).hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, fderiv_rad hz]
  exact hi

omit hb in
lemma shell_ne {z : V 4} (hz : z ∈ shell 0.16 0.18) : sp z ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz.1)

lemma setup (hw : |w| ≤ 1) : Setup (n.model C ε s w) 0.16 0.18 :=
  ⟨by norm_num, by norm_num,
    fun _ hz => hb.regular hw _ (shell_ne hz.2),
    fun _ _ hz h => hb.radial hw (shell_ne hz.2) (hb.shoulder (.inl h) hw),
    fun _ hz h => hb.radial hw (shell_ne hz.2) (hb.shoulder (.inr h) hw)⟩

end Base

/-! ## Finite past -/

/-- Radial time test, −X−rS. -/
def test (C ε r : ℝ) (z : V 4) : ℝ :=
  -(X C (sp z) + r * (z 0 + ε * X C (sp z)))

namespace Base
variable (hb : n.Base H δ C ε s)
include hb

lemma temporal (hw : |w| ≤ 1) (hz : sp z ≠ 0)
    {r : ℝ} (hr : r < n.fuel C s w (sp z)) :
    (Lor.ofSlice (n.model C ε s w)).TemporalAt (test C ε r) z := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr ?_, fun v hv hv₀ => ?_⟩
  · have hc := (cd_X C (k := 1) hz).comp z contDiff_sp.contDiffAt
    exact (hc.add (contDiffAt_const.mul
      ((contDiff_apply ℝ ℝ 0).contDiffAt.add (contDiffAt_const.mul hc)))).neg
  · rw [jac_mulVec]
    change 0 < fderiv ℝ (test C ε r) z v
    have hd := (diff_X C hz).hasFDerivAt.comp z (spCLM 3).hasFDerivAt
    have hD : HasFDerivAt (test C ε r) _ z :=
      (hd.add (((hasFDerivAt_apply 0 z).add (hd.const_mul ε)).const_mul r)).neg
    rw [hD.fderiv]
    change 0 < -(fderiv ℝ (X C) (sp z) (sp v) + r * (v 0 + ε * fderiv ℝ (X C) (sp z) (sp v)))
    rw [neg_pos, fderiv_X C hz]
    exact hb.test_velocity hw hz hv hv₀ hr

lemma finitePast [Lor.PathCalc] :
    (Sheet.sphere (n.radius C s) 1).FinitePast (n.model C ε s 0) 0.16 0.18 := by
  intro y hy
  have hy' : n.u s < X C (sp y) := by
    change rad (sp y) - n.radius C s < 0 at hy
    rw [radius] at hy
    rw [X]
    rarith [hy * hb.C_pos, div_mul_cancel₀ (n.u s) hb.C_pos.ne']
  obtain ⟨a, ha, hay⟩ := exists_between hy'
  let U := {z : V 4 | a < X C (sp z)}
  have hc : Continuous (fun z : V 4 => X C (sp z)) :=
    continuous_const.mul ((continuous_rad.comp continuous_sp).sub continuous_const)
  have hu : IsOpen U := isOpen_lt continuous_const hc
  have hcl : closure U ⊆ {z | a ≤ X C (sp z)} :=
    closure_minimal (fun z hz => show a ≤ _ from le_of_lt hz) (isClosed_le continuous_const hc)
  let L := n.c * (a - n.u s)^2
  have hL : 0 < L := mul_pos hb.c_pos (sq_pos_of_pos (sub_pos.mpr ha))
  have ht (r : ℝ) (hr : r < L) (z : V 4) (hz : z ∈ shell 0.16 0.18) (hz' : z ∈ closure U) :
      (Lor.ofSlice (n.model C ε s 0)).TemporalAt (test C ε r) z := by
    have hzX : a ≤ X C (sp z) := hcl hz'
    exact hb.temporal (by norm_num) (shell_ne hz) (hr.trans_le
      ((mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_right hzX _) _) hb.c_pos.le).trans
      (hb.pre (rad_angle _) (ha.le.trans hzX))))
  obtain ⟨r, hr, hrL⟩ := exists_between hL
  refine ⟨(-test C ε r y - (1+r*ε)*C)/r, fun z h => ?_⟩
  rcases h.reverse.exit_or hu hay with h'|⟨q, hq, h', -⟩
  · have ht' := h'.of_reverse.temporal_le (fun v hv => ht r hrL v hv.1 (subset_closure hv.2))
    have hX : X C (sp z) ≤ C := by
      rw [X, neg_mul, mul_sub]
      darith [hb.C_pos, mul_nonneg hb.C_pos.le (rad_nonneg (sp z))]
    unfold test at ht' ⊢
    exact (div_le_iff₀ hr).mpr (by rarith [ht', hX, hX * hr * hb.tilt.1])
  · have ht' := h'.of_reverse.temporal_le (fun v hv => ht 0 hL v hv.1 hv.2)
    simp only [test, zero_mul, add_zero, neg_le_neg_iff] at ht'
    rw [hu.frontier_eq] at hq
    exact (hq.2 (hay.trans_le ht')).elim

/-! ## The axis signal -/

lemma axis_square (w : ℝ) {r : ℝ} (hr : 0 < r) (hz : sp z = r • north)
    (d : ℝ) :
    let v := tx (1 + ε*(C*d)) (d • north)
    bil (n.model C ε s w z) v v =
      2*(-C*d + (n.c * (-C*(r-0.17))^2 - (1-s)^2 + s*w)) := by
  have hr' : rad (sp z) = r := by rw [hz, rad_smul, rad_north, abs_of_pos hr, mul_one]
  have ha : angle (sp z) = north := by rw [hz, angle_smul hr, angle_eq rad_north]
  have hn := rad_pos_iff.mp (hr'.symm ▸ hr)
  dsimp only
  rw [radial_square _ hn (S := 1) (r := d) (by rw [sp_tx, ha])
    (by rw [tx_zero, add_sub_cancel_right]), fuel, ha, hb.north_potential, X, hr',
    hb.north_data.2.2, smul_zero]
  simp

lemma center_square (t w : ℝ) :
    bil (n.model C ε s w (tx t center)) (tx 1 0) (tx 1 0) = 2*s*w - 2*(1-s)^2 := by
  have hs := hb.axis_square w (r := 0.17) (by norm_num) (sp_tx t center) 0
  dsimp only at hs
  simp only [mul_zero, add_zero, zero_smul, sub_self] at hs
  rw [hs]
  rarith

lemma vertical (hs : s < 1) (t : ℝ) :
    (Lor.ofSlice (n.model C ε s 0)).time (tx t center) (tx 1 0) := by
  change bil _ _ _ < 0 ∧ _
  rw [hb.center_square, tx_zero]
  exact ⟨by rarith [hs * hs], zero_lt_one⟩

lemma sends [Lor.PathCalc] (hs : s < 1) :
    ∃ t, (Lor.ofSlice (n.model C ε s 0)).Chron
      (interior (shell 0.16 0.18)) (tx 0 (n.pin C s).1) (tx t center) := by
  let r := n.radius C s
  let D := n.u s / C
  have hD : 0 < D := div_pos (div_pos (sub_pos.mpr hs) hb.root) hb.C_pos
  have he : r+D = 0.17 := sub_add_cancel _ _
  have hr : 0 < r := hb.radius_pos
  let v := tx (1 + ε*C) north
  let p := fun t : ℝ => tx 0 (r • north) + t • v
  have hp (t : ℝ) : sp (p t) = (r+t) • north := by
    dsimp only [p]
    rw [sp_add, sp_smul, sp_tx, add_smul]
    simp only [v, sp_tx]
  have h₀ : p 0 = tx 0 (n.pin C s).1 := by
    dsimp only [p]
    rw [zero_smul, add_zero]; rfl
  have h₁ : tx (p D 0) center = p D := by
    rw [show center = sp (p D) by rw [hp, he]; rfl, tx_sp]
  refine ⟨p D 0, ?_⟩
  rw [← h₀, h₁]
  refine Lor.Chron.of_deriv hD (fun t _ =>
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)) ?_ ?_
  · intro t ht
    apply mem_interior_iff_mem_nhds.mpr
    refine (continuous_rad.comp continuous_sp).continuousAt (Icc_mem_nhds ?_ ?_) <;>
      rw [Function.comp_apply, hp, rad_smul, rad_north, mul_one,
        abs_of_pos (add_pos_of_pos_of_nonneg hr ht.1)]
    · exact hb.radius_in.1.trans_le (le_add_of_nonneg_right ht.1)
    · darith [he, ht.2]
  · intro t ht
    have hd : deriv p t = v := by
      have h : HasDerivAt p ((1:ℝ) • v) t :=
        ((ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.hasDerivAt).const_add _
      rw [h.deriv, one_smul]
    rw [hd]
    change bil _ _ _ < 0 ∧ _
    have hpos := add_pos_of_pos_of_nonneg hr ht.1
    have hv : v = tx (1 + ε*(C*1)) ((1:ℝ) • north) := by rw [mul_one, one_smul]
    rw [hv, hb.axis_square 0 hpos (hp t), tx_zero]
    have hsq : (-C*(r+t-0.17))^2 ≤ (n.u s)^2 := by
      have he' : D*C = n.u s := div_mul_cancel₀ _ hb.C_pos.ne'
      apply pow_le_pow_left₀
      · rarith [ht.2 * hb.C_pos, he * C]
      · rarith [he', ht.1 * hb.C_pos, he * C]
    have hsq' : n.c * (n.u s)^2 = (1-s)^2 := by rw [← hb.u_eq, mul_pow, hb.root_sq, mul_comm]
    exact ⟨by rarith [hb.c_pos * hsq, hsq', hb.C_pos],
      by rarith [hb.tilt.1 * hb.C_pos]⟩

end Base

/-! ## Tangency trapping -/

/-- A scalar Lyapunov function on a two-way orbit must be constant if
its derivative is bounded above by a continuous nonpositive function
on a compact state set, strictly negative except at one level. -/
lemma lyapunov {E : Type*} [TopologicalSpace E] [T2Space E] {K : Set E} {q : ℝ → E}
    {f cost : E → ℝ} {v : ℝ → ℝ} (hK : IsCompact K) (hq : ∀ t, q t ∈ K)
    (hf : ContinuousOn f K) (hc : ContinuousOn cost K) (level : ℝ)
    (hs : ∀ x ∈ K, cost x ≤ 0 ∧ (f x ≠ level → cost x < 0))
    (hd : ∀ t, HasDerivAt (fun s => f (q s)) (v t) t)
    (hv : ∀ t, v t ≤ cost (q t))
    (t : ℝ) : f (q t) = level := by
  have hm := antitone_of_hasDerivAt_nonpos hd
    (fun u => (hv u).trans (hs _ (hq u)).1)
  by_contra he
  let d := |f (q t) - level|
  let D := {x ∈ K | d ≤ |f x - level|}
  have ht : q t ∈ D := ⟨hq _, le_rfl⟩
  have hD : IsCompact D :=
    hK.of_isClosed_subset
      ((hf.sub continuousOn_const).abs.preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici)
      (fun _ h => h.1)
  obtain ⟨x, hx, hmx⟩ := hD.exists_isMaxOn ⟨_, ht⟩ (hc.mono fun _ h => h.1)
  have hneg := (hs x hx.1).2
    (sub_ne_zero.mp (abs_pos.mp ((abs_pos.mpr (sub_ne_zero.mpr he)).trans_le hx.2)))
  obtain ⟨U, hU⟩ := hK.bddAbove_image hf
  obtain ⟨L, hL⟩ := hK.bddBelow_image hf
  obtain ⟨b, hb, hb'⟩ : ∃ b : ℝ, 0 < b ∧ U-L < b * (-cost x) :=
    have ⟨b, h⟩ := exists_gt (max 0 ((U-L)/(-cost x)))
    ⟨b, (max_lt_iff.mp h).1, (div_lt_iff₀ (neg_pos.mpr hneg)).mp (max_lt_iff.mp h).2⟩
  have block (a : ℝ) : ∃ s ∈ Ioo a (a+b), |f (q s) - level| < d := by
    obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope _ v (lt_add_of_pos_right a hb)
      (fun u _ => (hd u).continuousAt.continuousWithinAt) (fun u _ => hd u)
    rw [add_sub_cancel_left, eq_div_iff hb.ne'] at heq
    refine ⟨s, hs, ?_⟩
    by_contra! h
    have hlow : L ≤ f (q (a+b)) := hL (mem_image_of_mem f (hq _))
    have high : f (q a) ≤ U := hU (mem_image_of_mem f (hq _))
    have hv' := (hv s).trans (hmx (show q s ∈ D from ⟨hq _, h⟩))
    rarith [hv' * hb, hlow, high, heq, hb']
  obtain ⟨s, hs, hs'⟩ := block t
  obtain ⟨u, hu, hu'⟩ := block (t-b)
  rw [sub_add_cancel] at hu
  have hlt : |f (q t) - level| < d :=
    abs_lt.mpr ⟨(abs_lt.mp hs').1.trans_le (sub_le_sub_right (hm hs.1.le) _),
      lt_of_le_of_lt (sub_le_sub_right (hm hu.2.le) _) (abs_lt.mp hu').2⟩
  exact lt_irrefl _ hlt

lemma region_compact (δ : ℝ) (cr : Bool) : IsCompact (region δ cr) := by
  cases cr
  · exact isCompact_locus δ
  · exact (isCompact_rad_le (n := 3) 0.18).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)

lemma region_shell (hx : x ∈ region δ cr) :
    rad x ∈ Icc 0.16 0.18 := by
  cases cr
  · exact locus_shell hx
  · exact hx

lemma region_ne (hx : x ∈ region δ cr) : x ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) (region_shell hx).1)

lemma cap_distance {θ : V 3} (hθ : rad θ = 1) :
    rad (θ - north)^2 = 2 - 2 * θ 2 := by
  rw [rad_sq, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    rad_eq_one.mp hθ, rad_eq_one.mp rad_north]
  simp only [north, dotProduct_single, single_dotProduct]
  rarith

namespace Trap

variable (hb : n.Base H δ C ε 1) (hn : n.Tuned H δ cr J)
include hb hn

lemma fuel_eq (hx : x ∈ region δ cr) :
    n.fuel C 1 0 x = n.c * X C x^2 + n.F (angle x) := by
  have hk : n.k (angle x) = 0 := by
    cases cr
    · exact (hb.cap _ (rad_angle _) hx.2).1
    · exact hn.untilted rfl _ (rad_angle _)
  simp [fuel, potential, u, K, hk]

variable {p v : ℝ → V 3}
    (hp : ∀ t, p t ∈ region δ cr)
    (hd : ∀ t, HasDerivAt p (v t) t)
    (hq : ∀ t, bil (n.model C ε 1 0 (tx t (p t))) (tx 1 (v t)) (tx 1 (v t)) ≤ 0)
include hp hd hq

omit hb hn hq in
lemma deriv_X (C t : ℝ) :
    HasDerivAt (fun s => X C (p s)) (dX C (p t) (v t)) t := by
  have hx := region_ne (hp t)
  rw [← fderiv_X C hx]
  exact (diff_X C hx).hasFDerivAt.comp_hasDerivAt t (hd t)

/-- X is nonincreasing; away from zero, strictly. -/
lemma const_X (a : ℝ) : X C (p a) = 0 := by
  have hf : Continuous (X C) :=
    continuous_const.mul (continuous_rad.sub continuous_const)
  let Y := fun x => n.c * X C x ^ 2
  have hy : Continuous Y := continuous_const.mul (hf.pow _)
  have hy0 x : 0 ≤ Y x := mul_nonneg hb.c_pos.le (sq_nonneg _)
  have hden x : 0 < 1 + ε * Y x := by rarith [hb.tilt.1 * hy0 x]
  refine lyapunov (cost := fun x => -Y x / (1 + ε * Y x))
    (region_compact _ _) hp hf.continuousOn
    ((hy.neg.div (continuous_const.add (continuous_const.mul hy))
      (fun x => (hden x).ne')).continuousOn)
    0 ?_ (deriv_X hp hd C) ?_ a
  · exact fun x _ => ⟨div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hy0 x)) (hden x).le,
      fun h => div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hb.c_pos (sq_pos_of_ne_zero h)))
        (hden x)⟩
  · intro t
    have hc := hb.cost (w := 0) (z := tx t (p t)) (by norm_num)
      (by rw [sp_tx]; exact region_ne (hp t)) (hq t) (by simp)
    simp only [sp_tx, Sv, tx_zero, Xv, fuel_eq hb hn (hp t)] at hc
    apply (le_div_iff₀ (hden (p t))).mpr
    unfold Y
    rarith [hc.1 * hb.F _ (rad_angle (p t)), hc.2]

lemma tight (t : ℝ) :
    n.F (angle (p t)) = 0 ∧ dθ (p t) (v t) = n.B (angle (p t)) := by
  have hx := const_X hb hn hp hd hq
  have hxv : dX C (p t) (v t) = 0 := by
    have hd' := deriv_X hp hd C t
    rw [funext hx] at hd'
    exact hd'.unique (hasDerivAt_const t _)
  have h := hq t
  have hz : sp (tx t (p t)) ≠ 0 := by rw [sp_tx]; exact region_ne (hp t)
  rw [square_model _ _ _ _ _ hz] at h
  simp only [sp_tx, drift, Sv, Xv, tx_zero, hxv, fuel_eq hb hn (hp t), hx, mul_zero,
    add_zero, one_mul, one_smul] at h
  refine ⟨?_, sub_eq_zero.mp (rad_eq_zero.mp (sq_eq_zero_iff.mp ?_))⟩
  · rarith [h, sq_nonneg (rad (dθ (p t) (v t) - n.B (angle (p t)))),
      hb.F _ (rad_angle (p t))]
  · rarith [h, sq_nonneg (rad (dθ (p t) (v t) - n.B (angle (p t)))),
      hb.F _ (rad_angle (p t))]

omit hp hd hq in
lemma height_cost (hx : x ∈ region δ cr) (hF : n.F (angle x) = 0) :
    n.B (angle x) 2 ≤ 0 ∧ (angle x 2 ≠ 1 → n.B (angle x) 2 < 0) := by
  by_cases he : angle x = north
  · simp [he, hb.north_data.2.2, show north 2 = 1 by simp [north]]
  have h := hn.lyap _ (rad_angle x) hF he
  have hh : cr = true ∨ angle x ≠ -north := by
    cases cr
    · right
      intro hs
      have hs' : angle x 2 = -1 := by simp [hs, north]
      have hc := pow_le_pow_left₀ (rad_nonneg _) (hx.2.trans hb.capsize.2) 2
      rarith [cap_distance (rad_angle x), hs', hc]
    · exact .inl rfl
  exact ⟨(h hh).le, fun _ => h hh⟩

lemma const_height (a : ℝ) : angle (p a) 2 = 1 := by
  have ha : ContinuousOn angle (region δ cr) :=
    fun _ hx => (contDiffAt_angle (k := 1) (region_ne hx)).continuousAt.continuousWithinAt
  have hF : ContinuousOn (fun x => n.F (angle x)) (region δ cr) :=
    fun x hx => (hb.F_cd _ (rad_angle x)).continuousAt.comp_continuousWithinAt (ha x hx)
  let K := {x ∈ region δ cr | n.F (angle x) = 0}
  have hK : IsCompact K :=
    (region_compact δ cr).of_isClosed_subset
      (hF.preimage_isClosed_of_isClosed (region_compact δ cr).isClosed isClosed_singleton)
      (fun _ h => h.1)
  have ha' : ContinuousOn angle K := ha.mono (fun _ h => h.1)
  have hB : ContinuousOn (fun x => n.B (angle x)) K :=
    fun x hx => (hb.B_cd _ (rad_angle x)).continuousAt.comp_continuousWithinAt (ha' x hx)
  refine lyapunov (q := p) (v := fun t => dθ (p t) (v t) 2) hK
    (fun t => ⟨hp t, (tight hb hn hp hd hq t).1⟩)
    ((continuous_apply 2).comp_continuousOn ha') ((continuous_apply 2).comp_continuousOn hB)
    1 (fun x h => height_cost hb hn h.1 h.2) ?_ ?_ a
  · intro t
    have hc := (contDiffAt_angle (k := 1) (region_ne (hp t))).differentiableAt one_ne_zero
    exact hasDerivAt_pi.mp (hc.hasFDerivAt.comp_hasDerivAt t (hd t)) 2
  · intro t
    exact le_of_eq (congrFun (tight hb hn hp hd hq t).2 2)

lemma pinned (t : ℝ) : p t = center := by
  have hx := const_X hb hn hp hd hq t
  have ha := const_height hb hn hp hd hq t
  have he : angle (p t) = north :=
    sub_eq_zero.mp (rad_eq_zero.mp (sq_eq_zero_iff.mp (by rarith [cap_distance (rad_angle (p t)), ha])))
  rw [X, mul_eq_zero] at hx
  have hr := sub_eq_zero.mp (hx.resolve_left (neg_ne_zero.mpr hb.C_pos.ne'))
  rw [← rad_smul_angle (p t), he, hr]
  rfl

end Trap

namespace Base
variable (hb : n.Base H δ C ε 1) (hn : n.Tuned H δ cr J)
include hb hn

lemma stopped {e : Phase}
    (he : Pin.Trapped (n.model C ε 1 0) (region δ cr) e) :
    e.1 = center ∧ Bichar.vel (n.model C ε 1 0 (tx 0 center)) e.2 = 0 := by
  let g := n.model C ε 1 0
  let p t := (ray g 0 e t).1
  let v t := Bichar.vel (g (tx t (p t))) (ray g 0 e t).2
  have hd (t : ℝ) : HasDerivAt p (v t) t := (he.stays t).lives.deriv.fst
  have hp : p = fun _ => center := by
    refine funext (Trap.pinned hb hn (fun t => ?_) hd (fun t => ?_))
    · have h : sp (tx t (p t)) ∈ region δ cr := (he.stays t).finish
      rwa [sp_tx] at h
    · obtain ⟨hr, hu⟩ := (he.stays t).lives.finish
      exact (tang_null hr.sliced hu).le
  have hv := hd 0
  rw [hp] at hv
  have h₀ := hv.unique (hasDerivAt_const _ _)
  have heq : p 0 = center := congrFun hp 0
  unfold v at h₀
  rw [heq, ray_self] at h₀
  exact ⟨by simpa only [p, ray_self] using heq, h₀⟩

lemma unique_trapped {e e' : Phase}
    (he : Pin.Trapped (n.model C ε 1 0) (region δ cr) e)
    (he' : Pin.Trapped (n.model C ε 1 0) (region δ cr) e') : e = e' := by
  obtain ⟨hx, hv⟩ := hb.stopped hn he
  obtain ⟨hx', hv'⟩ := hb.stopped hn he'
  refine Prod.ext (hx.trans hx'.symm) ?_
  have hz : sp (tx 0 center) ≠ 0 :=
    rad_pos_iff.mp (by rw [sp_tx, rad_center]; norm_num)
  have hs := hb.sliced (w := 0) (by norm_num) hz
  rw [← dir_eq he.unit, ← dir_eq he'.unit]
  exact (vel_eq_iff hs (rad_pos_iff.mp (by rw [he.unit]; norm_num))
    (rad_pos_iff.mp (by rw [he'.unit]; norm_num))).mp (hv.trans hv'.symm)

end Base

/-! ## Null spheres -/

open Sheet

structure Round (n : Neck) (H δ C ε s w r : ℝ) : Prop extends n.Base H δ C ε s where
  tune : |w| ≤ 1
  pos : 0 < r
  zero {θ : V 3} : rad θ = 1 → n.fuel C s w (r • θ) = 0

namespace Round
variable {r : ℝ} (h : n.Round H δ C ε s w r)
include h

lemma rad_x (hθ : rad θ = 1) : rad (r • θ) = r := by
  rw [rad_smul, hθ, mul_one, abs_of_pos h.pos]

lemma ang (hθ : rad θ = 1) : angle (r • θ) = θ :=
  (angle_smul h.pos _).trans (angle_eq hθ)

lemma off (hθ : rad θ = 1) : sp (tx 0 (r • θ)) ≠ 0 :=
  rad_pos_iff.mp (by rw [sp_tx, h.rad_x hθ]; exact h.pos)

lemma tangent (hθ : rad θ = 1) : θ ⬝ᵥ s • n.B θ = 0 := by
  rw [dotProduct_smul, h.tang _ hθ, smul_zero]

lemma pair (hθ : rad θ = 1) (v : V 4) :
    bil (n.model C ε s w (tx 0 (r • θ))) (tx 1 (r • s • n.B θ)) v =
      -C * (θ ⬝ᵥ sp v) := by
  let u := r • s • n.B θ
  have hx : Xv C (r • θ) (tx 1 u) = 0 := by
    rw [Xv, sp_tx, dX, h.ang hθ]
    dsimp only [u]
    rw [dotProduct_smul, h.tangent hθ, smul_zero, mul_zero]
  have hs : Sv C ε (r • θ) (tx 1 u) = 1 := by
    rw [Sv, tx_zero, hx, mul_zero, add_zero]
  have hn := h.off hθ
  rw [bil_model _ _ _ _ _ hn]
  rw [sp_tx] at hn
  have hd : n.drift C ε s (r • θ) (tx 1 u) = 0 := by
    rw [drift, sp_tx, hs, dθ, fderiv_angle hn, h.ang hθ, h.rad_x hθ]
    dsimp only [u]
    rw [dotProduct_smul, h.tangent hθ, smul_zero, zero_smul, sub_zero,
      inv_smul_smul₀ h.pos.ne', mul_one, sub_self]
  rw [sp_tx]
  dsimp only
  rw [hx, hs, hd, h.zero hθ]
  simp [Xv, dX, h.ang hθ]

lemma sphere_info :
    (sphere r 1).CSS (n.model C ε s w) ∧
      (sphere r 1).wind (n.model C ε s w) = fun x => s • n.B (angle x) := by
  refine css_of_drift (fun θ => s • n.B θ) h.pos (by simp)
    (model_steady _ _ _ _ _) fun θ hθ =>
      ⟨h.regular h.tune _ (h.off hθ), h.tangent hθ, ?_, C, h.C_pos, fun v => ?_⟩
  · rw [h.pair hθ, sp_tx, dotProduct_smul, h.tangent hθ, smul_zero, mul_zero]
  · rw [h.pair hθ, sp_tx, neg_one_mul]

lemma gravity (hθ : rad θ = 1) (hv : s • n.B θ = 0) :
    (sphere r 1).grav (n.model C ε s w) θ =
      -(2*n.c*(-C*(r-0.17) - n.u s) + n.K s θ) := by
  have hrad {t : ℝ} (ht : 0 < t) :
      timeSq (n.model C ε s w) (t • θ) =
        2 * n.potential s w (-C*(t-0.17)) θ := by
    have hx : rad (t • θ) = t := by rw [rad_smul, hθ, mul_one, abs_of_pos ht]
    have ha : angle (t • θ) = θ := (angle_smul ht _).trans (angle_eq hθ)
    have hz : sp (tx 0 (t • θ)) ≠ 0 := rad_pos_iff.mp (by rw [sp_tx, hx]; exact ht)
    rw [timeSq_eq, radial_square _ hz (r := 0) (S := 1) (by rw [sp_tx, zero_smul])
      (by simp), fuel, sp_tx, X, hx, ha, mul_one s, hv]
    simp
  have hr : HasDerivAt (fun t : ℝ => t • θ) θ r := by
    simpa using (hasDerivAt_id' r).smul_const θ
  have hd := (diff_timeSq (h.regular h.tune _ (h.off hθ))).hasFDerivAt.comp_hasDerivAt r hr
  have hy := (((hasDerivAt_id' r).sub_const 0.17).const_mul (-C)).sub_const (n.u s)
  have hquad := ((hy.pow 2).const_mul n.c).add (hy.const_mul (n.K s θ))
  have hpot := (hquad.add_const (s*n.F θ)).add_const (s*w)
  have he := hd.unique ((hpot.const_mul 2).congr_of_eventuallyEq
    ((lt_mem_nhds h.pos).mono fun t ht => hrad ht))
  have hp := h.pair hθ (tx 0 θ)
  rw [hv, smul_zero, sp_tx, rad_eq_one.mp hθ, mul_one] at hp
  rw [grav, pt, sphere_phase, angle_eq hθ, hp, he]
  rw [div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.mpr h.C_pos.ne'))]
  ring

lemma north_zero : (sphere r 1).wind (n.model C ε s w) north = 0 := by
  simp only [h.sphere_info.2, angle_eq rad_north, h.north_data.2.2, smul_zero]

lemma north_derivative {v : V 3} (hv : v 2 = 0) :
    fderiv ℝ ((sphere r 1).wind (n.model C ε s w)) north v = s • v := by
  have hn : north ≠ 0 := rad_pos_iff.mp (by rw [rad_north]; exact zero_lt_one)
  have hd := (contDiffAt_angle (k := 1) hn).differentiableAt one_ne_zero
  have he : (sphere r 1).wind (n.model C ε s w) =ᶠ[𝓝 north]
      fun y => s • (angle y 2 • angle y - north) := by
    have hc := continuous_rad.continuousAt.comp
      (hd.continuousAt.sub (continuousAt_const (y := north)))
    have hi : rad (angle north - north) < δ := by
      simpa [angle_eq rad_north] using h.capsize.1
    filter_upwards [hc.eventually (ge_mem_nhds hi)] with y hy
    simp only [h.sphere_info.2, (h.cap _ (rad_angle y) hy).2.2]
  have hdv : fderiv ℝ angle north v = v := by
    rw [fderiv_angle hn, angle_eq rad_north, rad_north]
    simp [north, hv]
  have ha := hd.hasFDerivAt
  have hb := (hasFDerivAt_apply 2 _).comp north ha
  have hD := ((hb.smul ha).sub_const north).const_smul s
  rw [(hD.congr_of_eventuallyEq he).fderiv]
  change s • ((angle north 2) • fderiv ℝ angle north v +
    fderiv ℝ angle north v 2 • angle north) = _
  rw [angle_eq rad_north, hdv, hv, zero_smul, add_zero]
  simp [north]

lemma north_diagonal :
    (sphere r 1).Diagonal (n.model C ε s w) north 2 (fun _ => s) :=
  ⟨h.sphere_info.1, .inl rfl, h.north_zero,
    fun _ hi => h.north_derivative (by simp [hi.symm])⟩

lemma south_diagonal {d : ℝ} (hzero : n.B (-north) = 0)
    (hd : ∀ v : V 3, v 2 = 0 → fderiv ℝ n.B (-north) v = (-d) • v) :
    (sphere r 1).Diagonal (n.model C ε s w) (-north) 2 (fun _ => -(s*d)) := by
  have hr : rad (-north) = 1 := by rw [rad_neg, rad_north]
  refine ⟨h.sphere_info.1, .inr rfl,
    by simp only [h.sphere_info.2, angle_eq hr, hzero, smul_zero], fun i hi => ?_⟩
  have hn : -north ≠ 0 := rad_pos_iff.mp (by rw [hr]; exact zero_lt_one)
  have ha := ((contDiffAt_angle (k := 1) hn).differentiableAt one_ne_zero).hasFDerivAt
  have hb := ((h.B_cd _ (rad_angle (-north))).differentiableAt (by simp)).hasFDerivAt
  have hD : HasFDerivAt ((sphere r 1).wind (n.model C ε s w)) _ (-north) :=
    ((hb.comp _ ha).const_smul s).congr_of_eventuallyEq (EventuallyEq.of_eq h.sphere_info.2)
  have hv : fderiv ℝ angle (-north) (Pi.single i 1) = Pi.single i 1 := by
    rw [fderiv_angle hn, angle_eq hr, hr]
    simp [north, hi]
  rw [hD.fderiv, smul_apply, ContinuousLinearMap.comp_apply, angle_eq hr, hv,
    hd _ (by simp [hi.symm]), smul_smul, mul_neg]

end Round

namespace Base
variable (hb : n.Base H δ C ε s)
include hb

lemma radius_eq : -C * (n.radius C s - 0.17) = n.u s := by
  rw [radius, sub_sub_cancel_left, neg_mul, mul_neg, neg_neg,
    mul_div_cancel₀ _ hb.C_pos.ne']

lemma round (hF : ∀ θ, rad θ = 1 → n.F θ = 0) :
    n.Round H δ C ε s 0 (n.radius C s) := by
  refine ⟨hb, by norm_num, hb.radius_pos, fun {θ} hθ => ?_⟩
  rw [fuel, potential, angle_smul hb.radius_pos, angle_eq hθ, hF _ hθ, X, rad_smul,
    hθ, mul_one, abs_of_pos hb.radius_pos, hb.radius_eq]
  ring

lemma polar_round : n.polar.Round H δ C ε s 0 (n.radius C s) :=
  hb.polar.round (fun _ _ => rfl)

variable (hn : n.Tuned H δ false J)
include hn

lemma full_round : n.Round H δ C ε s 0 (n.radius C s) := hb.round (hn.flat rfl)

lemma full_gravity (hθ : rad θ = 1) (hv : s • n.B θ = 0) :
    (sphere (n.radius C s) 1).grav (n.model C ε s 0) θ = -n.K s θ := by
  rw [(hb.full_round hn).gravity hθ hv, hb.radius_eq, sub_self, mul_zero, zero_add]

variable [RayAPI]

lemma full_north (hs : 0 < s) :
    (sphere (n.radius C s) 1).North (n.model C ε s 0) J (fun _ => north) (fun _ => -north) := by
  obtain ⟨d, hd, hsmall, hD⟩ := hn.south_D rfl
  obtain ⟨hk, hB⟩ := hn.south rfl
  have hr := hb.full_round hn
  have ht := hr.south_diagonal hB hD
  constructor
  · refine Height.ns hr.sphere_info.1 rad_north
      (hr.north_diagonal.attractor (by simp) (fun _ _ => by rarith [hs]))
      (ht.attractor (by simp) (fun _ _ => by rarith [hs * hd]))
      (fun θ hθ hx hy => ?_)
    simp only [hr.sphere_info.2, angle_eq hθ]
    rw [dotProduct_smul, north, single_dotProduct, smul_eq_mul, one_mul]
    exact mul_neg_of_pos_of_neg hs (hn.lyap θ hθ (hn.flat rfl θ hθ) hx (.inr hy))
  · intro i hi
    refine ht.bunch (r := -(s*d)) (by simp) (fun _ _ => by simp) ?_
    have hi' : (i:ℝ) ≤ J + 5 := by exact_mod_cast hi
    rw [hb.full_gravity hn ht.rad_one (by rw [hB, smul_zero]), K]
    rarith [hs * hk, hs * hi' * hd, hs * hsmall, hb.stage.2 * hb.root]

lemma full_round_strict (hs : s = 0) :
    (sphere (n.radius C s) 1).Strict (n.model C ε s 0) 1 (J+5) := by
  subst s
  have he := (hb.full_round hn).sphere_info
  refine (he.1.round (κ := -(2*Real.sqrt n.c)) (d := 1)
    (fun _ _ => by simp only [he.2, zero_smul]) (fun x hx => ?_) (by simp)
    (by rarith [hb.root])).2 _
  rw [hb.full_gravity hn hx (zero_smul _ _), K]
  ring

variable [Lor.PathCalc]

omit [RayAPI] in
lemma full_edge : (sphere (n.radius C s) 1).Edge (n.model C ε s 0) 0.16 0.18 :=
  ⟨(hb.full_round hn).sphere_info.1.valid,
    ⟨fun _ _ => hb.radius_in, fun _ _ => by rw [sphere_facing]; exact zero_lt_one⟩,
    hb.finitePast⟩

variable [EdgeFacts]

omit [RayAPI] in
lemma has_edge : HasEdge (n.model C ε s 0) 0.16 0.18 J :=
  have he := hb.full_edge hn
  ⟨by rwa [← he.eq_edge], by rw [← he.eq_edge]; exact sphere_reg _ _ _⟩

lemma north_edge (hs : 0 < s) : NorthEdge (n.model C ε s 0) 0.16 0.18 J (n.pin C s) := by
  refine ⟨hb.has_edge hn, ?_⟩
  rw [← (hb.full_edge hn).eq_edge]
  refine ⟨_, _, hb.full_north hn hs, ?_⟩
  rw [sphere_phase, angle_eq rad_north, one_smul, pin]

lemma strict_edge (hm : mult (n.model C ε s 0) 0 (n.pin C s) 1 < 1) :
    StrictEdge (n.model C ε s 0) 0.16 0.18 J := by
  rcases hb.stage.1.eq_or_lt with hs|hs
  · refine ⟨hb.has_edge hn, ?_⟩
    rw [← (hb.full_edge hn).eq_edge]
    exact hb.full_round_strict hn hs.symm
  · exact (hb.north_edge hn hs).strictEdge zero_lt_one (model_steady ..) hm

end Base

/-! ## The pinned axis

Work with an axis ray and expanding angular subspace. The polar
model is useful because the round sphere then works even to construct
a one-parameter curve of axis solutions (with tuning w adjusted).
-/

def axisRay (r : ℝ) : Phase := (r • north, north)
def sideVector (r : ℝ) (v : V 3) : Phase := (r • v, v)

structure Axis (g : Met) (r s K : ℝ) : Prop where
  lives (t) : Lives g 0 (axisRay r) t
  fixed : Clock.Fixed g (axisRay r)
  factor (t) : mult g 0 (axisRay r) t = Real.exp (-K * t)
  side (t) {v : V 3} : v 2 = 0 →
    phaseD (pRay g) 0 (axisRay r) t (sideVector r v) =
      Real.exp (s*t) • sideVector r v

namespace Axis
variable {g g' : Met} {r K : ℝ} (h : Axis g r s K)
include h

lemma ray_pos (t : ℝ) : (ray g 0 (axisRay r) t).1 = r • north :=
  congrArg Prod.fst (h.fixed t)

lemma through {U : Set (V 4)} (hU : ∀ t, tx t (r • north) ∈ U) (t : ℝ) :
    Through g U 0 (axisRay r) t :=
  ⟨h.lives t, fun u _ => by rw [h.ray_pos]; exact hU _⟩

lemma trapped {U : Set (V 3)} (hU : r • north ∈ U) :
    Pin.Trapped g U (axisRay r) :=
  ⟨rad_north, h.through (fun t => show sp (tx t _) ∈ U by rwa [sp_tx])⟩

lemma congr (he : ∀ t, g' =ᶠ[𝓝 (tx t (r • north))] g) :
    Axis g' r s K := by
  let U := {z | g' =ᶠ[𝓝 z] g}
  have hu : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hz => eventually_eventually_nhds.mpr hz
  have ht := h.through (U := U) he
  have hc t := (ht t).congr (g' := g') (fun _ hz => hz)
  refine ⟨fun t => (hc t).1.lives, fun t =>
    (congrArg normed (hc t).2).trans (h.fixed t), fun t => ?_, fun t v hv => ?_⟩
  · rw [mult, (hc t).2]
    exact h.factor t
  · have hp : (fun y => pRay g' 0 y t) =ᶠ[𝓝 (axisRay r)] (fun y => pRay g 0 y t) := by
      have hct : ContinuousAt (fun y => ((0:ℝ), y, t)) (axisRay r) :=
        continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
      filter_upwards [hct.eventually ((ht t).eventually hu)] with y hy
      exact congrArg normed (hy.congr (fun _ hz => hz)).2
    rw [phaseD, hp.fderiv_eq]
    exact h.side t hv

end Axis

lemma side_phase (r t : ℝ) {v : V 3} (hv : v 2 = 0) :
    fderiv ℝ ((sphere r 1).phase t) north v = sideVector r v := by
  have hn : north ≠ 0 := rad_pos_iff.mp (by rw [rad_north]; exact zero_lt_one)
  have ha := ((contDiffAt_angle (k := 1) hn).differentiableAt one_ne_zero).hasFDerivAt
  have he : HasFDerivAt ((sphere r 1).phase t) _ north :=
    (ha.const_smul r).prodMk (ha.const_smul (1:ℝ))
  rw [he.fderiv]
  change (r • fderiv ℝ angle north v, (1:ℝ) • fderiv ℝ angle north v) = _
  rw [fderiv_angle hn, angle_eq rad_north, rad_north]
  simp [north, hv, sideVector]

lemma Round.axis [RayAPI] {r : ℝ} (h : n.Round H δ C ε s w r) :
    Axis (n.model C ε s w) r s
      (2*n.c*(-C*(r - 0.17) - n.u s) + 2*(1-s)*Real.sqrt n.c) := by
  have hp t : (sphere r 1).phase t north = axisRay r := by
    rw [sphere_phase, angle_eq rad_north, one_smul, axisRay]
  have hc := h.sphere_info.1
  have hs := h.north_diagonal.step
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t v hv => ?_⟩
  · rw [← hp 0]; exact hc.valid.lives _ _ _
  · rw [← hp 0, hc.valid.invariant, hs, hp, hp]
  · have hm := hc.m_exp rad_north h.north_zero 0 t
    rwa [m, hp, h.gravity rad_north (by rw [h.north_data.2.2, smul_zero]), h.north_K, sub_zero] at hm
  · have hj := hc.jac_exp rad_north h.north_zero (by simp [north, hv]) (h.north_derivative hv)
    have hd := Sheet.Radial.phase_step hc.valid 0 rad_north t v
    rwa [hp, hs, hj, side_phase _ _ hv, sub_zero, map_smul, side_phase _ _ hv] at hd

namespace Base
variable (hb : n.Base H δ C ε s)
include hb

lemma polar_germ {r : ℝ} (hr : 0 < r) (t w : ℝ) :
    n.model C ε s w =ᶠ[𝓝 (tx t (r • north))] n.polar.model C ε s w := by
  have hz : sp (tx t (r • north)) ≠ 0 :=
    rad_pos_iff.mp (by rw [sp_tx, rad_smul, rad_north, mul_one, abs_of_pos hr]; exact hr)
  have ha := ((contDiffAt_angle (k := 1) hz).comp _ contDiff_sp.contDiffAt).continuousAt
  have hx : rad (angle (sp (tx t (r • north))) - north) < δ := by
    rw [sp_tx, angle_smul hr, angle_eq rad_north, sub_self, rad_zero]
    exact hb.capsize.1
  filter_upwards [(continuous_rad.continuousAt.comp (ha.sub continuousAt_const)).eventually
    (ge_mem_nhds hx)] with z hz
  obtain ⟨hk, hF, _⟩ := hb.cap _ (rad_angle (sp z)) hz
  unfold model Neck.tilt Clock.back Coord.pullback
  congr 1
  ext i j
  simp only [metric, Clock.read_sp, form, potential, K, hk, hF, Neck.polar, u]

lemma axis [RayAPI] :
    Axis (n.model C ε s 0) (n.radius C s) s (2*(1-s)*Real.sqrt n.c) := by
  have h : Axis (n.model C ε s 0) (n.radius C s) s
      (2*n.c*(-C*(n.radius C s - 0.17)-n.u s) + 2*(1-s)*Real.sqrt n.c) :=
    hb.polar_round.axis.congr (fun t => hb.polar_germ hb.radius_pos t 0)
  rwa [hb.radius_eq, sub_self, mul_zero, zero_add] at h

end Base

/-! ## Tangency

Varying the tuning quadratically, follow the equilibria and differentiate.
Use the parameter a such that the equilibrium radius is 0.17−a,
so its tangent vector already has the right normalization.
-/

namespace Fold

def tune (n : Neck) (C a : ℝ) : ℝ := -n.c * (C*a)^2

def point (a : ℝ) : Phase := axisRay (0.17 - a)

variable (hb : n.Base H δ C ε 1)
include hb

lemma branch [RayAPI] :
    ∀ᶠ a in 𝓝 (0:ℝ),
      Axis (n.model C ε 1 (tune n C a)) (0.17 - a) 1 (2*n.c*(C*a)) := by
  have hc : Continuous (tune n C) :=
    continuous_const.mul ((continuous_const.mul continuous_id).pow _)
  have ht : |tune n C 0| < 1 := by simp [tune]
  filter_upwards [hc.abs.continuousAt.eventually (ge_mem_nhds ht),
    gt_mem_nhds (by norm_num : (0:ℝ) < 0.17)] with a hw ha
  have hr := sub_pos.mpr ha
  have hu : n.polar.u 1 = 0 := by simp [u]
  have he : -C*(0.17 - a - 0.17) = C*a := by rarith
  have h : n.polar.Round H δ C ε 1 (tune n C a) (0.17 - a) := by
    refine ⟨hb.polar, hw, hr, fun {θ} hθ => ?_⟩
    rw [fuel, potential, hu, X, rad_smul, hθ, mul_one, abs_of_pos hr, he]
    simp [K, polar, tune]
  have hax := h.axis.congr (fun t => hb.polar_germ hr t (tune n C a))
  rw [he, hu, sub_zero, sub_self, mul_zero, zero_mul, add_zero] at hax
  exact hax

lemma family (hz : sp z ≠ 0) :
    FamilyAt (1+1) (n.model C ε 1) (0, z) := by
  refine ⟨(hb.smooth hz 0).of_le (by decide), ?_⟩
  have hc : ContinuousAt (fun p : ℝ × V 4 => sp p.2) (0, z) :=
    continuous_sp.continuousAt.comp continuousAt_snd
  filter_upwards [hc.eventually (eventually_ne_nhds hz),
    continuous_fst.abs.continuousAt.eventually
      (ge_mem_nhds (show |(0:ℝ)| < 1 by simp))] with _ hz hw
  exact hb.sliced hw hz

lemma central [RayAPI] :
    Axis (n.model C ε 1 0) 0.17 1 0 := by simpa [radius, u] using hb.axis

lemma smooth_return [RayAPI] (t : ℝ) :
    ContDiffAt ℝ 1 (fun z : ℝ × Phase => pRay (n.model C ε 1 z.1) 0 z.2 t)
      (0, axisRay 0.17) ∧
    ContDiffAt ℝ 1 (fun z : ℝ × Phase => mult (n.model C ε 1 z.1) 0 z.2 t)
      (0, axisRay 0.17) := by
  have hl := (central hb).lives t
  have hd := hl.cd_param (G := n.model C ε 1) le_rfl (by simp) (fun v _ => family hb (by
    rw [event, sp_tx, (central hb).ray_pos]
    exact rad_pos_iff.mp (by rw [rad_smul, rad_north]; norm_num)))
  have hr : ContDiffAt ℝ 1 (fun z : ℝ × Phase => ray (n.model C ε 1 z.1) 0 z.2 t)
      (0, axisRay 0.17) :=
    hd.comp (f := fun z : ℝ × Phase => (z.1, (0:ℝ), z.2, t)) (0, axisRay 0.17)
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (contDiffAt_snd.prodMk contDiffAt_const)))
  have hi : ContDiffAt ℝ 1 (fun z : ℝ × Phase => z.2.2) (0, axisRay 0.17) :=
    contDiffAt_snd.snd
  exact ⟨ContDiffAt.comp _ (f := fun z : ℝ × Phase => ray (n.model C ε 1 z.1) 0 z.2 t)
    (cd_normed hl.finish.2) hr,
    ((contDiffAt_rad hl.start.2).comp (f := fun z : ℝ × Phase => z.2.2) (0, axisRay 0.17) hi).div
    ((contDiffAt_rad hl.finish.2).comp (f := fun z : ℝ × Phase =>
      (ray (n.model C ε 1 z.1) 0 z.2 t).2) (0, axisRay 0.17) hr.snd)
    (rad_pos_iff.mpr hl.finish.2).ne'⟩

def arrow : Phase := (-north, 0)

omit hb in
lemma point_deriv : HasDerivAt point arrow 0 :=
  have hd := ((hasDerivAt_id' (0:ℝ)).const_sub 0.17).smul_const north
  (show HasDerivAt (fun a => ((0.17:ℝ)-a) • north) (-north) 0 by simpa using hd).prodMk
    (hasDerivAt_const _ north)

omit hb in
lemma read_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : Neck) (C : ℝ) {f : ℝ × Phase → E}
    (hf : ContDiffAt ℝ 1 f (0, axisRay 0.17)) :
    HasDerivAt (fun a => f (tune n C a, point a))
      (fderiv ℝ (f ∘ Prod.mk 0) (axisRay 0.17) arrow) 0 := by
  have hw : HasDerivAt (tune n C) 0 0 := by
    unfold tune
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul C).pow 2).const_mul (-n.c))
  have h := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hs := h.comp _ ((hasFDerivAt_const (0:ℝ) _).prodMk (hasFDerivAt_id (axisRay 0.17)))
  rw [hs.fderiv]
  exact h.comp_hasDerivAt_of_eq _ (hw.prodMk point_deriv) (by simp [tune, point])

lemma center_vector [RayAPI] {t : ℝ} (ht : 0 < t) :
    Pin.Center (n.model C ε 1 0) t (axisRay 0.17) arrow where
  pair := by
    change north ⬝ᵥ -north = -1
    rw [dotProduct_neg, rad_eq_one.mp rad_north]
  fixed :=
    (read_deriv n C (smooth_return hb t).1).unique
      (point_deriv.congr_of_eventuallyEq ((branch hb).mono fun _ h => h.fixed t))
  sign := by
    have hd := (((((hasDerivAt_id' (0:ℝ)).const_mul C).const_mul (2*n.c)).neg).mul_const t).exp
    have he := (read_deriv n C (smooth_return hb t).2).unique
      (hd.congr_of_eventuallyEq ((branch hb).mono fun _ h => h.factor t))
    exact lt_of_eq_of_lt he (mul_neg_of_pos_of_neg (Real.exp_pos _)
      (by rarith [hb.c_pos * hb.C_pos * ht]))

end Fold

/-! ## Hyperbolic side -/

private lemma squeeze_all (f : ℤ → ℝ) (hf : BddAbove (range f))
    {c : ℝ} (hc : 1 < c) (h : ∀ i, ∃ j, f i * c ≤ f j) (i : ℤ) : f i ≤ 0 := by
  have hl := ciSup_le (f := f) (c := (⨆ i, f i) / c) (fun i =>
    have ⟨j, hj⟩ := h i
    (le_div_iff₀ (zero_lt_one.trans hc)).mpr (hj.trans (le_ciSup hf j)))
  have hp := (le_div_iff₀ (zero_lt_one.trans hc)).mp hl
  by_contra! hi
  rarith [hc * (hi.trans_le (le_ciSup hf i)), hp]

lemma Axis.hyper {r t : ℝ} {g : Met}
    (h : Axis g r 1 0) (ht : 0 < t) :
    Pin.HyperSide g t (axisRay r) := by
  intro u step kernel bound
  obtain ⟨B, hB⟩ := bound
  have hc : 1 < Real.exp (1*t) := Real.one_lt_exp_iff.mpr (by simpa)
  have orth (v : V 3) (hv : v 2 = 0) (i : ℤ) :
      dtaut (sideVector r v) (u i) = 0 := by
    let f := dtautB (sideVector r v)
    have hb : BddAbove (range fun j => |f (u j)|) :=
      ⟨‖f‖ * B, by
        rintro _ ⟨j, rfl⟩
        exact (f.le_opNorm (u j)).trans (mul_le_mul_of_nonneg_left (hB j) (norm_nonneg _))⟩
    refine abs_nonpos_iff.mp (squeeze_all _ hb hc (fun j => ⟨j-1, ?_⟩) i)
    have hk : taut (axisRay r) (sideVector r v) = 0 := by
      change north ⬝ᵥ r • v = 0
      simp [north, hv]
    have he := (h.lives t).dtaut_pRay_unit rad_north hk (kernel (j-1))
    rw [h.side t hv, ← step, sub_add_cancel, h.factor, neg_zero, zero_mul,
      Real.exp_zero, one_mul (dtaut _ _), dtaut_eq, map_smul, smul_apply, smul_eq_mul] at he
    change _ * f (u j) = f (u (j-1)) at he
    rw [← he, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  have hz (i : ℤ) : (u i).2 2 = 0 := by
    have hd := (h.lives t).p_phaseD_dot (u (i-1))
    rw [h.fixed, ← step, sub_add_cancel] at hd
    simpa [axisRay, north] using hd
  have line (i : ℤ) : u i = sideVector r (u i).2 := by
    refine Prod.ext ?_ rfl
    change (u i).1 = r • (u i).2
    funext j
    by_cases hj : j = 2
    · have hk : (u i).1 2 = 0 := by
        simpa [taut, axisRay, north] using kernel i
      rw [hj, hk, Pi.smul_apply, hz, smul_zero]
    · have he := orth (Pi.single j 1) (by simp [Ne.symm hj]) i
      simpa [dtaut, taut, sideVector, dotProduct_smul, sub_eq_zero] using he
  have rise (i : ℤ) : u (i+1) = Real.exp (1*t) • u i := by
    rw [step, line i, h.side t (hz i)]
  have hb : BddAbove (range fun i => ‖u i‖) := ⟨B, by rintro _ ⟨i, rfl⟩; exact hB i⟩
  funext i
  refine norm_le_zero_iff.mp (squeeze_all _ hb hc (fun j => ⟨j+1, ?_⟩) i)
  rw [rise, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]

/-! ## Summary -/

namespace Base
variable [RayAPI] (hb : n.Base H δ C ε s) {P : ℝ}
include hb

lemma trapped (cr : Bool) :
    Pin.Trapped (n.model C ε s 0) (interior (region δ cr)) (n.pin C s) :=
  hb.axis.trapped (hb.pin_inside cr)

lemma upper (cr : Bool) (hp : 0 < P) :
    Pin.Up (n.model C ε s 0) P (region δ cr) (n.pin C s) :=
  ⟨⟨hb.axis.trapped (interior_subset (hb.pin_inside cr)), hb.axis.fixed P⟩, by
    change mult _ 0 (axisRay _) _ ≤ _
    rw [hb.axis.factor, Real.exp_le_one_iff]
    rarith [hb.stage.2 * hb.root * hp]⟩

lemma lt (hs : s < 1) (hp : 0 < P) :
    mult (n.model C ε s 0) 0 (n.pin C s) P < 1 := by
  change mult _ 0 (axisRay _) _ < _
  rw [hb.axis.factor, Real.exp_lt_one_iff]
  rarith [hs * hb.root * hp]

lemma tangent_pin (hn : n.Tuned H δ cr J) (hs : s = 1) (hp : 0 < P) :
    Pin.Tangency (n.model C ε s 0) P (region δ cr) (n.pin C s) := by
  subst s
  have up := hb.upper cr hp
  refine ⟨up, hb.trapped cr, ?_, ?_, ?_, fun _ he => hb.unique_trapped hn he up.toTrapped⟩
  · rw [pin_one]; simpa [axisRay, center] using (Fold.central hb).factor P
  · rw [pin_one]; exact (Fold.central hb).hyper hp
  · rw [pin_one]; exact ⟨_, Fold.center_vector hb hp⟩

theorem finish [Lor.PathCalc] [EdgeFacts] (hn : n.Tuned H δ cr J) :
    n.Laws δ cr J C ε s where
  setup := hb.setup
  regular := hb.regular
  axis := hb.center_square 0
  vertical := hb.vertical
  fixed := hb.axis.fixed
  up := hb.upper cr
  enclosed := hb.trapped cr
  mult_lt hs _ := hb.lt hs
  sends := hb.sends
  strict hs hcr := by
    subst cr
    exact hb.strict_edge hn (hb.lt hs zero_lt_one)
  tangency := hb.tangent_pin hn
  north hs hcr := by
    subst cr
    exact hb.north_edge hn (hs.symm ▸ zero_lt_one)

end Base

theorem makeAPI [RayAPI] [Lor.PathCalc] [EdgeFacts] : API where
  laws hn hC hε hs := (hn.base hC hε hs).finish hn

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Neck.makeAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Neck
