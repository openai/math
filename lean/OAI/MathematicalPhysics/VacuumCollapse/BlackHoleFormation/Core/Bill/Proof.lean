module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill.Deck
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.Profile
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Reed.Pitch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.OpticsAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.NeckAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Ray
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cone
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIFT
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Playback capability in a degenerate-to-strict optical design

This is part of our variant of the optical construction in VI. As in
the manuscript we want returns with controlled dynamics and cost. Here we
implant on tiny polar caps and pay for substituting trial data for the
true readings; in particular we can prescribe the small data via local
conditions instead of prescribing on a metric-dependent graph. The
cylinder and edge machinery is that of SB (`SmoothBranching`); the
specific degeneration and controls here are to facilitate quantitative
placement/width results for VI.

The output `tolerance` produces `Deck` at steady stations built to fit
a model, given

1. positive-accuracy approximation of the model (accuracy chosen here),
2. ordinary **exact** polar angular jet matching when approaching full
   homotopy strength.

`Deck` is not a solution at the steady metric: it's a capability of
producing solutions at nearby *playback* metrics, with good accuracy
and drift properties when based at full strength. Besides proximity,
those metrics need the `Chirp` hypotheses on trial readings, down to
an infinitesimal implant scale. See `Deck`; this limit happens
*after* fixing the steady station.

Proof guide:

* The actual graph solver is encapsulated by `Horn.API`; it's a
  strict-edge result for playback in the spacelike slicing, with
  **weighted** hypotheses on the trial readings. We'll need two limit
  passages back-to-back to obtain those hypotheses.
* In `transfer` we identify strict margins `Grade` (except that
  bulk aside, margins right at the poles in genuinely degenerating
  tests are not asked for). We use zoomed cap values to recover
  margins visiting those poles in the limit procedure.
* In `playback` we deduce capability if we have such margins at
  the steady station. Time arguments may be unbounded; playback is
  close on arbitrary shifted windows.
* In `margins` we arrange margins at steady stations approaching
  ideal data. We only need compactness on the single **limiting**
  ideal and need not estimate any uniformity of its exact cap region
  in families. We use the angular jets to get cap values. Unlike when
  ending at playback, we also need to pass a quantified height-drift
  margin down.
* To actually use this reasoning we need smooth approximation of
  ideal data; in `polar` we compute the ideal readings and prove
  convergence. It's essential to work with the *right data*, not ask
  for overly strong regularity of measurements tied to a degenerating
  slicing. The bordering trick here is about smoothness up to the
  limit; no rates of convergence needed.
* `production` combines the above. We use two unrelated kinds of
  tolerance: the output fit tolerance, and the ticket threshold
  (input from the solver). The logic: if fit tolerance could have
  to go to zero, we'd have a limiting ideal, where a fixed ticket can
  be chosen and used for nearby fits with the required polar jets.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

open SmoothBranching SmoothBranching.Extensions SmoothBranching.Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open SmoothBranching.Ultra _root_.Set _root_.Filter SmoothBranching.Geometry SmoothBranching.Bichar SmoothBranching.World Toll Horn
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

section transfer

/-!
## Passing strict neck tests through degenerate limits

An intermediate collection of inequalities with strict slack, strong enough
for the graph theorem. We encode on a panel all the readings entering these
tests. The small-cap hypothesis used to transfer is value-only: via zoom, we
recover also smallness of jets in the orders needed.
-/

/-- Scalar Hamiltonian and speed / toll / wind readings (scaled units). -/
structure Panel where
  H : Base × Jet → ℝ
  S : Base → ℝ
  K : Base → ℝ
  W : Base → V 3

def panel (g : Met) (μ R : ℝ) : Panel :=
  ⟨Horn.ham g μ, speed g μ R, toll g μ R, wind g μ R⟩

def heft (J n : ℕ) : ℝ := J + 5 + ((b n : ℝ) + 5*n)

def slab : Set Jet := Icc 0.16 0.18 ×ˢ Metric.closedBall 0 1

namespace Panel

/-- Strict neck inequalities at one ambient base point (used on the sphere).
Only the bulk tests are required even where the weight is zero.
The extra inequality when `δ=0` reserves a positive rise margin to
pay for graph error. -/
@[mk_iff] structure Grade (p : Panel) (J n : ℕ) (C τ δ : ℝ) (q : Base) : Prop where
  bulk : ∀ a ∈ slab, jnorm 6 p.H (q, a) < C ∧
    0 < iteratedFDeriv ℝ 2 p.H (q, a) (fun _ => (0, 1, 0))
  active : 0 < E δ q.2 →
    jnorm 4 p.S q < τ * E δ q.2 ^ (b n+5*n) ∧
    E δ q.2 ^ n < C * p.K q ∧
    (δ = 0 → E δ q.2 ^ b n < C * p.W q 2) ∧
    heft J n * jnorm 1 p.W q < E δ q.2 * (p.K q / 2 + C * p.W q 2)

structure NearAt (n : ℕ) (p : Hy Panel) (p₀ : Panel) (x : Base) : Prop where
  H : ∀ a ∈ slab, TendsCAt 6 uf (fun _ => p.H) p₀.H (x, a)
  S : TendsCAt (z n) uf (fun _ => p.S) p₀.S x
  K : TendsCAt (z n) uf (fun _ => p.K) p₀.K x
  W : TendsCAt (z n) uf (fun _ => p.W) p₀.W x

structure Canon (p : Panel) : Prop where
  S (t x) : p.S (t, x) = p.S (t, angle x)
  W (t x) : p.W (t, x) = rad x • p.W (t, angle x)
  tan (t x) : rad x = 1 → x ⬝ᵥ p.W (t, x) = 0

/-- Smallness and toll readings; see also `Chirp` in unscaled units. -/
def Notes (n : ℕ) (p : Hy Panel) (δ : Hy ℝ) :=
  ∀ {a : Hy ℝ}, Near (𝓝[>] 0) a → Ev (δ ≤ a) →
  ∀ (t : Hy ℝ) (pole : Bool) {y : Hy (V 2)} {y₀}, Near (𝓝 y₀) y →
    let q : Hy Base := (t, capP pole (a • y))
    Near (𝓝 0) ((a^z n)⁻¹ • p.S q) ∧
    Near (𝓝 0) ((a^(2*(n+1)+1))⁻¹ • row (p.W q)) ∧
    (Ev (a^2 = 2*E δ q.2) → Ev (E δ q.2 ^ n / 4 ≤ p.K q))

end Panel

lemma cap_unit (pole : Bool) {a : Hy ℝ} (ha : Near (𝓝[>] 0) a)
    {y : Hy (V 2)} {y₀} (hy : Near (𝓝 y₀) y) :
    Ev (rad (capP pole (a • y)) = 1) := by
  have h := (ha.of_within.smul hy).map_nhds continuous_rad.continuousAt
  exact (h.ev_lt (.const 1) (by simp)).mono fun lt => rad_capP _ lt.le

lemma jnorm_comp_add_left {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (k : ℕ) (a x : X) :
    jnorm k (fun z => f (a + z)) x = jnorm k f (a+x) := by
  simp only [jnorm, jnormWithin, iteratedFDerivWithin_univ, iteratedFDeriv_comp_add_left]

lemma E_eq (δ : ℝ) {x : V 3} (h : rad x = 1) : 2 * E δ x = δ^2 + rad (row x)^2 := by
  rw [E, rad_sq, ← rad_eq_one.mp h, Toll.square]
  ring

lemma E_nonneg (δ : ℝ) {x : V 3} (h : rad x = 1) : 0 ≤ E δ x :=
  nonneg_of_mul_nonneg_right ((E_eq δ h).symm ▸ add_nonneg (sq_nonneg _) (sq_nonneg _))
    zero_lt_two

lemma E_pos {δ : ℝ} (hd : 0 < δ) {x : V 3} (h : rad x = 1) : 0 < E δ x :=
  pos_of_mul_pos_right ((E_eq δ h).symm ▸ add_pos_of_pos_of_nonneg (pow_pos hd _) (sq_nonneg _))
    zero_le_two

lemma E_le {δ : ℝ} (hd : δ ∈ Icc 0 1) (x : V 3) : E δ x ≤ 1 := by
  unfold E; linarith only [pow_le_one₀ (n := 2) hd.1 hd.2, sq_nonneg (x 2)]

lemma E_near {δ : Hy ℝ} {x : Hy (V 3)} {δ₀ x₀}
    (hd : Near (𝓝 δ₀) δ) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 (E δ₀ x₀)) (E δ x) := by
  exact ((hd.pow 2).add ((Near.const 1).sub ((hx.apply 2).pow 2))).div (.const _) (by norm_num)

lemma E_zero {δ : ℝ} {x : V 3} (h : rad x = 1) (hz : E δ x = 0) :
    δ = 0 ∧ x 2 ≠ 0 := by
  have he := E_eq δ h
  rw [hz, mul_zero] at he
  constructor
  · exact sq_eq_zero_iff.mp (le_antisymm
      ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he.symm) (sq_nonneg _))
  · intro hf
    rw [E, hf] at hz
    linarith only [hz, sq_nonneg δ]

lemma tangent_last {x v : V 3} (h : x ⬝ᵥ v = 0) :
    x 2 * v 2 = -(row x ⬝ᵥ row v) :=
  eq_neg_of_add_eq_zero_right (((Fin.sum_univ_castSucc _).symm).trans h)

lemma tangent_near {x v : Hy (V 3)} {x₀}
    (hx : Near (𝓝 x₀) x) (hn : x₀ 2 ≠ 0)
    (ht : Ev (x ⬝ᵥ v = 0)) (hv : Near (𝓝 0) (row v)) :
    Near (𝓝 0) v := by
  have hm := ((hx.map_nhds row.continuous.continuousAt).prodMk hv).map_nhds
    (continuous_fst.dotProduct continuous_snd).continuousAt
  simp only [dotProduct_zero] at hm
  have h := hm.neg.div (hx.apply 2) hn
  rw [neg_zero, zero_div] at h
  have hh : Near (𝓝 0) (v 2) := by
    refine h.congr ?_
    filter_upwards [ht, (hx.apply 2).ev_ne (.const 0) hn] with _ ht hx
    rw [← tangent_last ht]
    exact mul_div_cancel_left₀ _ hx
  refine near_pi.mpr fun i => ?_
  fin_cases i
  · exact hv.apply 0
  · exact hv.apply 1
  · exact hh

/-- Matched scale near one pole. -/
structure Spot (δ : Hy ℝ) (x : Hy (V 3)) (x₀ : V 3) (pole : Bool)
    (a : Hy ℝ) : Prop where
  tiny : Near (𝓝[>] 0) a
  matched : Ev (a^2 = 2*E δ x)
  unit : Ev (rad x = 1)
  near : Near (𝓝 x₀) x
  hemi : 0 < mark pole * x₀ 2

variable {δ a : Hy ℝ} {x : Hy (V 3)} {x₀ : V 3} {pole : Bool}

lemma has_spot (hx : Near (𝓝 x₀) x) (hn : x₀ 2 ≠ 0) (hu : Ev (rad x = 1))
    (he : Near (𝓝 0) (E δ x)) (hp : Ev (0 < E δ x)) :
    ∃ pole a, Spot δ x x₀ pole a := by
  obtain ⟨pole, p⟩ : ∃ p, 0 < mark p * x₀ 2 := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨false, by simpa⟩
    · exact ⟨true, by simpa⟩
  have hm := ((Near.const 2).mul he).map_nhds Real.continuous_sqrt.continuousAt
  rw [mul_zero, Real.sqrt_zero] at hm
  exact ⟨pole, _, hm.within (hp.mono fun h => Real.sqrt_pos.mpr (mul_pos zero_lt_two h)),
    hp.mono (fun h => Real.sq_sqrt (mul_pos zero_lt_two h).le), hu, hx, p⟩

namespace Spot

variable (h : Spot δ x x₀ pole a)
include h

lemma pos : Ev (0 < a) := h.tiny.mem_of_within
lemma nonzero : x₀ 2 ≠ 0 := right_ne_zero_of_mul h.hemi.ne'

lemma rad_near : Near (𝓝 (rad x₀)) (rad x) :=
  h.near.map_nhds continuous_rad.continuousAt

lemma center : rad x₀ = 1 := h.rad_near.eq_of_const h.unit

lemma big : Ev (δ ≤ a) := by
  filter_upwards [h.pos, h.unit, h.matched] with _ p u e
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
    (e.trans (E_eq _ u)).symm) p.le

lemma sampled {x' : Hy (V 3)}
    (u : Ev (rad x' = 1)) (n : Near (𝓝 x₀) x')
    (b : ∃ y₀, Near (𝓝 y₀) (a⁻¹ • row x')) :
    ∃ (y : Hy (V 2)), ∃ y₀, Near (𝓝 y₀) y ∧ Ev (capP pole (a • y) = x') := by
  obtain ⟨y, hy⟩ := b
  refine ⟨_, y, hy, ?_⟩
  have p := ((Near.const _).mul (n.apply 2)).ev_pos h.hemi
  filter_upwards [h.pos, u, p] with _ ha u p
  rw [smul_inv_smul₀ ha.ne']
  exact capP_row _ u p.le

lemma bounded : ∃ y₀, Near (𝓝 y₀) (a⁻¹ • row x) := by
  refine exists_near_of_norm_le (C := 1) ?_
  filter_upwards [h.pos, h.unit, h.matched] with _ p u e
  apply (norm_le_rad _).trans
  rw [rad_smul, abs_of_pos (inv_pos.mpr p), inv_mul_le_iff₀ p, mul_one]
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq
    (e.trans (E_eq _ u)).symm) p.le

lemma cap : ∃ y : Hy (V 2), ∃ y₀, Near (𝓝 y₀) y ∧ Ev (capP pole (a • y) = x) :=
  h.sampled h.unit h.near h.bounded

lemma shift_near (v : V 3) : Near (𝓝 x₀) (x + a • v) := by
  simpa using h.near.add (h.tiny.of_within.smul (.const v))

lemma angle_shift_near (v : V 3) : Near (𝓝 x₀) (angle (x + a • v)) := by
  have hx : x₀ ≠ 0 := rad_pos_iff.mp (h.center.symm ▸ zero_lt_one)
  conv => lhs; rw [← angle_eq h.center]
  exact (h.shift_near v).map_nhds (contDiffAt_angle (k := 0) hx).continuousAt

lemma cap_shift (v : V 3) :
    ∃ y : Hy (V 2), ∃ y₀, Near (𝓝 y₀) y ∧
      Ev (capP pole (a • y) = angle (x + a • v)) := by
  refine h.sampled (.of_forall (by simp)) (h.angle_shift_near v) ?_
  obtain ⟨y₀, hy⟩ := h.bounded
  have hr := (h.shift_near v).map_nhds continuous_rad.continuousAt
  rw [h.center] at hr
  refine ⟨_, ((hr.inv one_ne_zero).smul (hy.add (.const (row v)))).congr ?_⟩
  filter_upwards [h.pos, hr.ev_pos zero_lt_one] with _ p hr
  rw [angle, ite_eq_right hr.ne', dir, map_smul, map_add, map_smul,
    smul_comm a⁻¹, smul_add a⁻¹, inv_smul_smul₀ p.ne']

end Spot

namespace Panel

variable {p : Hy Panel} {n : ℕ}

/-- Although we only need readings on the sphere, off-sphere derivatives
enter our formulation. Here we extend smallness off sphere by homogeneity. -/
lemma Notes.shift (r : Notes n p δ) (law : Ev p.Canon) (h : Spot δ x x₀ pole a)
    (t : Hy ℝ) (v : V 3) :
    Near (𝓝 0) ((a^z n)⁻¹ • p.S (t, x+a•v)) ∧
    Near (𝓝 0) ((a^(2*(n+1)+1))⁻¹ • p.W (t, x+a•v)) := by
  obtain ⟨y, y₀, hy, hc⟩ := h.cap_shift v
  obtain ⟨s, w, -⟩ := r h.tiny h.big t pole hy
  refine ⟨s.congr ?_, ?_⟩
  · filter_upwards [hc, law] with _ c l
    rw [c, ← l.S]
  have ht : Near (𝓝 0) ((a^(2*(n+1)+1))⁻¹ • p.W (t, angle (x+a•v))) := by
    refine tangent_near (h.angle_shift_near v) h.nonzero ?_ (w.congr ?_)
    · filter_upwards [law] with _ l
      rw [dotProduct_smul, l.tan _ _ (rad_angle _), smul_zero]
    · filter_upwards [hc] with _ c
      rw [c, map_smul]
  have hn := ((h.shift_near v).map_nhds continuous_rad.continuousAt).smul ht
  rw [smul_zero] at hn
  refine hn.congr ?_
  filter_upwards [law] with _ l
  rw [smul_comm, ← l.W]

end Panel

variable {q : Hy Base} {q₀ : Base}

lemma Spot.zoom {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {f : Hy (Base → F)} {f₀ : Base → F} (d j : ℕ)
    (h : Spot δ q.2 q₀.2 pole a) (hq : Near (𝓝 q₀) q)
    (hf : TendsCAt (2*d+j : ℕ) uf @f f₀ q₀)
    (hv : ∀ v, Near (𝓝 0) ((a^(2*d+j))⁻¹ • f (q+a•v))) :
    Near (𝓝 0) (jnorm j f q / E δ q.2 ^ d) := by
  have hf' : TendsCAt (2*d+j : ℕ) uf (fun _ v => f (q+v)) (fun v => f₀ (q₀+v)) 0 :=
    ((tendsCAt_const hq.tendsto).add tendsCAt_id).andThen (by simpa)
  have hz := (zoom_jet h.tiny hf' hv).mul (.const ((2:ℝ)^d))
  rw [zero_mul] at hz
  refine hz.congr ?_
  filter_upwards [h.matched] with _ e
  rw [jnorm_comp_add_left, add_zero, pow_mul, e, mul_pow, div_eq_mul_inv, mul_inv_rev,
    ← mul_assoc, mul_assoc _ _ ((2:ℝ)^d), inv_mul_cancel₀ (by positivity),
    mul_one, ← div_eq_mul_inv]

namespace Panel

variable {p : Hy Panel} {p₀ : Panel} {n : ℕ}

/-- Value-only cap readings ⇒ the jet comparisons we actually need. -/
lemma Notes.gain (r : Notes n p δ) (law : Ev p.Canon) (near : NearAt n p p₀ q₀)
    (h : Spot δ q.2 q₀.2 pole a) (hq : Near (𝓝 q₀) q) :
    Near (𝓝 0) (jnorm 4 p.S q / E δ q.2 ^ (b n+5*n)) ∧
    Near (𝓝 0) (jnorm 1 p.W q / E δ q.2 ^ (n+1)) ∧
    Ev (E δ q.2 ^ n / 4 ≤ p.K q) := by
  have hn : 2*(n+1)+1 ≤ z n := by unfold z b; omega
  have f (v : Base) := r.shift law h ((q+a•v).1) v.2
  refine ⟨h.zoom _ 4 hq near.S (fun v => (f v).1),
    h.zoom _ 1 hq (near.W.of_le (Nat.cast_le.mpr hn)) (fun v => (f v).2), ?_⟩
  obtain ⟨y, y₀, hy, e⟩ := h.cap
  have k := (r h.tiny h.big q.1 pole hy).2.2 (by
    filter_upwards [e, h.matched] with _ e m
    rwa [e])
  filter_upwards [e, k] with _ e k
  rwa [e] at k

lemma last (p : Panel) (q) : |p.W q 2| ≤ jnorm 1 p.W q :=
  (norm_le_pi_norm (p.W q) 2).trans (norm_le_jnorm 1 p.W q)

variable {J : ℕ} {δ₀ C τ : ℝ}

lemma dominate {p : Panel} {e : ℝ} {q : Base} (he : e ∈ Ioc 0 1)
    (hp : e ^ n / 4 ≤ p.K q) (hl : 0 ≤ C)
    (hw : (heft J n + C) * (jnorm 1 p.W q / e ^ (n+1)) < 1/8) :
    heft J n * jnorm 1 p.W q < e * (p.K q / 2 + C * p.W q 2) := by
  rw [← mul_div_assoc, div_lt_iff₀ (pow_pos he.1 _), pow_succ] at hw
  have hj : 0 ≤ jnorm 1 p.W q := jnorm_nonneg ..
  have hi : e * (-(p.W q 2)) ≤ jnorm 1 p.W q :=
    (mul_le_mul_of_nonneg_left (le_trans (neg_le_abs _) (p.last q)) he.1.le).trans
      (mul_le_of_le_one_left hj he.2)
  linarith only [hw, mul_le_mul_of_nonneg_left hi hl,
    mul_le_mul_of_nonneg_left hp he.1.le]

/-- Transfer through degeneration. If a spot is visited:

* speed smallness overmatches the speed demand;
* wind jet and height terms are both tiny even compared to weight times
  toll, so for the dominance test we don't need good height sign;
* if testing with zero floor we additionally need strict quantitative
  upward drift (`flash`). This is how we can transfer a rise margin
  despite degeneration; not required for transfer down to playback. -/
lemma grade_ev (hc : 4 < C) (ht : 0 < τ)
    (near : NearAt n p p₀ q₀) (good : p₀.Grade J n C τ δ₀ q₀)
    (hq : Near (𝓝 q₀) q) (hu : Ev (rad q.2 = 1))
    (hd : Near (𝓝 δ₀) δ) (law : Ev p.Canon) (chirps : δ₀ = 0 → Notes n p δ)
    (flash : δ₀ = 0 → ∀ {pole a}, Spot δ q.2 q₀.2 pole a →
      Ev (δ = 0 → E δ q.2 ^ b n < C * p.W q 2)) :
    Ev (p.Grade J n C τ δ q) := by
  have he := E_near hd hq.snd
  have u₀ := (hq.snd.map_nhds continuous_rad.continuousAt).eq_of_const hu
  simp only [grade_iff, ev_and]
  constructor
  · refine ev_forall.mpr fun a => ev_imp.mpr fun ha => ?_
    have co : IsCompact slab := isCompact_Icc.prod (isCompact_closedBall ..)
    obtain ⟨a₀, ha₀, ha⟩ := co.exists_near ha
    obtain ⟨j, k⟩ := good.bulk a₀ ha₀
    have b := near.H a₀ ha₀
    have r := hq.prodMk ha
    refine Ev.and
      ((r.index_pair.map (b.tendsto_jnorm le_rfl)).ev_lt (.const C) j)
      (((b.near_jet r (by decide : ((2:ℕ) : ℕ∞ω) ≤ 6)).map_nhds
        (f := fun B => B (fun _ => (0, 1, 0))) ?_).ev_pos k)
    exact (ContinuousMultilinearMap.apply ..).continuous.continuousAt
  refine ev_imp.mpr fun he' => ?_
  rcases (E_nonneg δ₀ u₀).eq_or_lt with hz|he₀
  · rw [← hz] at he
    obtain ⟨z, hx⟩ := E_zero u₀ hz.symm
    obtain ⟨pole, a, h⟩ := has_spot hq.snd hx hu he he'
    obtain ⟨s, w, k⟩ := Notes.gain (chirps z) law near h hq
    have t := (Near.const (heft J n + C)).mul w
    rw [mul_zero] at t
    filter_upwards [flash z h, s.ev_lt (.const τ) ht, t.ev_lt (.const (1/8)) (by norm_num), k, he',
      he.ev_lt (.const 1) zero_lt_one] with _ f s w k e e'
    refine ⟨(div_lt_iff₀ (pow_pos e _)).mp s, ?_, f,
      dominate ⟨e, e'.le⟩ k (by linarith) w⟩
    exact lt_of_lt_of_le (by linarith only [mul_lt_mul_of_pos_right hc (pow_pos e n)])
      (mul_le_mul_of_nonneg_left k (by linarith))
  · have sn := hq.index_pair.map (near.S.tendsto_jnorm (k := 4)
      (Nat.cast_le.mpr (by unfold z; omega)))
    have wn := hq.index_pair.map (near.W.tendsto_jnorm (k := 1)
      (Nat.cast_le.mpr (by unfold z; omega)))
    have k := near.K.near hq
    obtain ⟨s, lo, flash, hi⟩ := good.active he₀
    have fg : Ev (δ = 0 → E δ q.2 ^ b n < C * p.W q 2) := ev_imp.mpr fun e =>
      (he.pow _).ev_lt ((Near.const _).mul ((near.W.near hq).apply 2)) (flash (hd.eq_of_const e))
    exact Ev.and (sn.ev_lt ((Near.const _).mul (he.pow _)) s)
      (Ev.and ((he.pow _).ev_lt ((Near.const _).mul k) lo)
        (fg.and
          (((Near.const _).mul wn).ev_lt
            (he.mul ((k.div (.const _) (by norm_num)).add
              ((Near.const _).mul ((near.W.near hq).apply 2)))) hi)))

end Panel

lemma grade_test {J n : ℕ} {g : Met} {μ R C τ δ : ℝ} {q : Base}
    (h : (panel g μ R).Grade J n C τ δ q) (hc : 0 < C)
    (he : E δ q.2 ∈ Ioc 0 1) :
    Test g μ R J n (b n) C C τ δ q := by
  obtain ⟨s, k, -, w⟩ := h.active he.1
  refine ⟨?_, jnorm_le_iff.mp s.le, (div_le_iff₀' hc).mpr k.le, ?_⟩
  · intro a hr hp
    obtain ⟨j, c⟩ := h.bulk a ⟨hr, mem_closedBall_zero_iff.mpr hp⟩
    exact ⟨jnorm_le_iff.mp j.le, c⟩
  apply le_of_mul_le_mul_left _ he.1
  apply le_trans _ w.le
  rw [mul_add, mul_div_cancel₀ _ he.1.ne', heft, add_mul ((J:ℝ)+5)]
  exact add_le_add
    ((mul_le_of_le_one_left (by positivity) he.2).trans
      (mul_le_mul_of_nonneg_left (fderiv_le_jnorm (f := wind g μ R) le_rfl) (by positivity)))
    (mul_le_mul_of_nonneg_left ((panel g μ R).last q) (by positivity))

lemma panel_canon (g : Met) (μ : ℝ) {R : ℝ} (r : 0 < R) :
    (panel g μ R).Canon where
  S := by simp [panel, speed]
  W := by simp [panel, wind, smul_smul, div_eq_mul_inv]
  tan t x hx := by
    have e := fun v => angle_perp (smul_ne_zero r.ne'
      (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))) v
    simp only [angle_smul r, angle_eq hx] at e
    simp [panel, wind, Toll.read, angle_eq hx, dotProduct_smul, dotProduct_neg, e]

end transfer

section playback
open SmoothBranching.Cone.Extensions

/-!
## Playing a station

Given strict test margins (except required only off the poles when using
zero floor parameter), we show that nearby playback with the cap-reading
condition admits the strict edge with the required accuracy. We always
measure local convergence in the actual chamber slicing.
-/

def Shoulder (g : Met) :=
  ∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial g r

/-- Supplies the solver threshold. -/
structure Ticket (J n : ℕ) (C τ : ℝ) : Prop where
  hc : 4 < C
  he : C⁻¹ ∈ Ioc 0 0.001
  ht : 0 < τ
  use : ∀ (g : Met) (μ R δ P : ℝ),
    0 < μ → R ∈ Icc 0.165 0.175 → δ ∈ Ioc 0 1 →
    EdgeSetup g P rim stop J → Shoulder g →
    (∀ q, rad q.2 = 1 → Test g μ R J n (b n) C C τ δ q) →
    Sound g μ R J (b n) C⁻¹ δ

variable {J n : ℕ} {C τ : ℝ}

lemma ticket [Horn.API] (J : ℕ) (hn : 0 < n)
    (hc : 1000 < C) :
    ∃ τ, Ticket J n C τ := by
  have ok : 0 < C := by linarith
  have hl : C ∈ Icc 0 C := ⟨ok.le, le_rfl⟩
  have he : C⁻¹ ∈ Ioc 0 0.001 :=
    ⟨inv_pos.mpr ok, (inv_le_iff_one_le_mul₀ ok).mpr (by linarith)⟩
  obtain ⟨τ, h, u⟩ := Horn.API.solve J n (b n) C C⁻¹ hn (by unfold b; omega)
    (by linarith) he.1
  exact ⟨τ, by linarith, he, h, fun g μ R δ P h r => u g μ R C δ P h r hl⟩

variable {s μ R₀ : ℝ} {g₀ : Met} {δ R P : Hy ℝ} {g : Hy Met}
variable (h : Playback J n s μ R₀ g₀ δ R P g)

include h

omit h in
lemma grad_near {z : Hy (V 4)} {z₀} (hx : Near (𝓝 (sp z₀)) (sp z)) (hn : sp z₀ ≠ 0) :
    Near (𝓝 (grad (rad ∘ sp) z₀)) (grad (rad ∘ sp) z) := by
  refine near_pi.mpr fun i => ?_
  have eq (y : V 4) (hy : sp y ≠ 0) : grad (rad ∘ sp) y i =
      fderiv ℝ rad (sp y) (sp (Pi.single i 1)) := by
    have d := ((contDiffAt_rad (k := 1) hy).differentiableAt_one.hasFDerivAt).comp y
      (spCLM 3).hasFDerivAt
    rw [grad, pd, show fderiv ℝ (rad ∘ sp) y = _ from d.fderiv]; rfl
  rw [eq z₀ hn]
  have g := hx.map_nhds ((contDiffAt_rad (k := 1) hn).continuousAt_fderiv (by decide))
  refine (g.clm_apply (.const _)).congr ?_
  filter_upwards [hx.ev_ne (.const 0) hn] with _ hz using (eq _ hz).symm

lemma shoulder_ev (setup : Setup g₀ rim stop) (hs : Shoulder g₀) :
    Ev (Shoulder g) := by
  refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ev_forall.mpr fun z =>
    ev_imp.mpr fun hz => ?_
  have he : Ev (rad (sp z) ∈ Icc rim 0.16 ∪ Icc 0.18 stop) := by
    filter_upwards [hr, hz] with _ a e
    rwa [e]
  have sub : Icc rim 0.16 ∪ Icc 0.18 stop ⊆ Icc rim stop := union_subset
    (Icc_subset_Icc le_rfl (by unfold stop; norm_num))
    (Icc_subset_Icc (by unfold rim; norm_num) le_rfl)
  have sz : Ev (z ∈ shell rim stop) := he.mono fun e => sub e
  obtain ⟨x, n⟩ := exists_near_of_norm_le (sz.mono fun hy => (norm_le_rad _).trans hy.2)
  have rn := n.map_nhds continuous_rad.continuousAt
  have sx : tx 0 x ∈ shell rim stop := by
    show rad (sp (tx 0 x)) ∈ Icc rim stop
    rw [sp_tx]; exact rn.closed isClosed_Icc sz
  have rad0 := hs _ (rn.closed (isClosed_Icc.union isClosed_Icc) he) (tx 0 x)
    (by rw [sp_tx])
  have mt : Near (𝓝 (g₀ (tx 0 x))) (g z) := by
    refine ((h.nearby (z 0) _ sx).near
      (((Near.const (0:ℝ)).prodMk n).map_nhds (txCLE 3).continuous.continuousAt)).congr ?_
    exact .of_forall (by
      intro i
      rw [show txCLE 3 (0, sp z) = tx 0 (sp z) from rfl, shift_tx, zero_add, tx_sp])
  have sym : Ev ((g z).IsSymm) := by
    filter_upwards [h.setup, sz] with _ u zu using (u.setup.regular _ zu).sliced.isSymm
  exact (mt.tendsto.cone_ofSlice (setup.regular _ sx).sliced sym).eventually_temporal
    (grad_near (by rwa [sp_tx]) (rad_pos_iff.mp
      (lt_of_lt_of_le (by unfold rim; norm_num) sx.1))).tendsto rad0

variable (setup : Setup g₀ rim stop)
include setup

omit h setup in
lemma in_shell (t : ℝ) (x : V 3) {r : ℝ} (hr : r ∈ Icc 0.16 0.18) :
    tx t (r • angle x) ∈ shell rim stop := by
  show rad (sp (tx _ _)) ∈ Icc rim stop
  rw [sp_tx, rad_smul, rad_angle, mul_one,
    abs_of_pos (lt_of_lt_of_le (by norm_num) hr.1)]
  exact Icc_subset_Icc (by unfold rim; norm_num) (by unfold stop; norm_num) hr

lemma ham_near (hj : z n ≤ J)
    (t : Hy ℝ) {q : Base} (hx : q.2 ≠ 0) (a : Jet) (ha : a ∈ slab) :
    TendsCAt 6 uf (fun _ => Horn.ham (shift t g) μ) (Horn.ham g₀ μ) (q, a) := by
  have k : (6:ℕ∞ω) ≤ ↑(J+5 : ℕ) := by
    exact_mod_cast show 6 ≤ J+5 from by unfold z at hj; omega
  have i := tendsCAt_id (l := uf) (n := 6) (x := (q, a))
  have n := (i.fst.snd.prodMk i.snd).post
    (cd_normal hx (lt_of_lt_of_le (by norm_num) ha.1.1).ne')
  have z := (i.fst.fst.prodMk (i.snd.fst.smul (i.fst.snd.post
    (contDiffAt_angle hx)))).clm (txCLE 3).toContinuousLinearMap
  have m := in_shell q.1 q.2 ha.1
  have f := z.andThen ((h.nearby t _ m).of_le k)
  exact ((f.prodMk n).post (Bichar.cd_ham (setup.regular _ m).sliced (normal_ne _ _))).post
    (contDiffAt_id.div_const μ)

variable (r : R₀ ∈ Ioo 0.165 0.175) (hj : z n ≤ J)
include r hj

lemma trial_near (t : Hy ℝ) {q : Base} (hx : q.2 ≠ 0) :
    TendsCAt (z n) uf
      (fun _ q => Toll.read (shift t g) q.1 R (angle q.2))
      (fun q => Toll.read g₀ q.1 R₀ (angle q.2)) q := by
  have i := tendsCAt_id (l := uf) (n := ↑(z n)) (x := q)
  have m := in_shell q.1 q.2 (r := R₀) ⟨by linarith only [r.1], by linarith only [r.2]⟩
  exact (i.fst.prodMk ((tendsCAt_const h.radius.tendsto).prodMk
    (i.snd.post (contDiffAt_angle hx)))).andThen (read_tends (by linarith only [r.1])
    (rad_pos_iff.mp (by simp))
    ((h.nearby t _ m).of_le (by exact_mod_cast show z n + 1 ≤ J+5 from by omega))
    (setup.regular _ m).sliced)

lemma panel_near (t : Hy ℝ) {q : Base} (hx : q.2 ≠ 0) :
    Panel.NearAt n (panel (shift t g) μ R) (panel g₀ μ R₀) q := by
  have o := trial_near h setup r hj t hx
  exact ⟨ham_near h setup hj t hx, o.fst.post (contDiffAt_id.div_const μ),
    o.snd.fst.post (contDiffAt_id.div_const μ),
    ((tendsCAt_id.snd.post (contDiffAt_rad hx)).post (contDiffAt_id.div_const μ)).smul o.snd.snd⟩

omit h setup r hj

lemma notes (ch : Chirp n μ δ R g) (t : Hy ℝ) :
    Panel.Notes n (panel (shift t g) μ R) δ := by
  intro a ha hge t' p y y₀ hy
  obtain ⟨s, w, k⟩ := ch ha hge (t' + t) p hy
  simp only [panel, speed, wind, toll, Toll.read_shift]
  have unit := cap_unit p ha hy
  refine ⟨?_, ?_, fun m => ?_⟩
  · have e := s.mul (Near.const μ⁻¹)
    rw [zero_mul] at e
    refine e.congr ?_
    filter_upwards [unit] with _ u
    rw [angle_eq u]
    simp only [smul_eq_mul, div_eq_mul_inv, mul_assoc]
  · have e := (Near.const μ⁻¹).smul w
    rw [smul_zero] at e
    refine e.congr ?_
    filter_upwards [unit] with _ u
    rw [u, angle_eq u, one_div, map_smul, smul_comm]
  · filter_upwards [unit, k m] with _ u hi
    rwa [angle_eq u]

lemma unshift {g : Met} {R δ t : ℝ} {x : V 3}
    (h : (panel (shift t g) μ R).Grade J n C τ δ (0, x)) :
    (panel g μ R).Grade J n C τ δ (t, x) := by
  have hH : Horn.ham (shift t g) μ =
      fun z => Horn.ham g μ (((t, 0), 0) + z) := by
    funext z
    simp [Horn.ham, shift_tx, add_comm z.1.1]
  have hS : speed (shift t g) μ R = fun z => speed g μ R ((t, 0)+z) := by
    funext z
    simp [speed, Toll.read_shift, add_comm z.1]
  have hW : wind (shift t g) μ R = fun z => wind g μ R ((t, 0)+z) := by
    funext z
    simp [wind, Toll.read_shift, add_comm z.1]
  have hz : ((t, 0) : Base) + (0, x) = (t, x) := by simp
  have hz' (a : Jet) : (((t, 0), 0) : Base × Jet) + ((0, x), a) = ((t, x), a) := by simp
  simpa only [Panel.grade_iff, panel, hH, hS, hW, iteratedFDeriv_comp_add_left,
    jnorm_comp_add_left, hz, hz', toll, Toll.read_shift, zero_add] using h

include h setup r hj
variable (hm : 0 < μ)
include hm

omit setup hj hm in
lemma canon_ev (t : Hy ℝ) : Ev ((panel (shift t g) μ R).Canon) :=
  (h.radius.ev_pos (by linarith only [r.1])).mono fun pos => panel_canon _ _ pos

variable (ticket : Ticket J n C τ)
include ticket

lemma rises (gr : ∀ x, rad x = 1 → (panel g₀ μ R₀).Grade J n C τ 0 (0, x))
    (q : Hy Base) {x : V 3} (hu : Ev (rad q.2 = 1)) (hx : Near (𝓝 x) q.2) (away : |x 2| < 1)
    (sound : Ev (Sound g μ R J (b n) C⁻¹ δ)) :
    ∃ c > 0, Ev (c ≤ (actual g (edge g rim stop) q.1 q.2).2 2) := by
  have ux := (hx.map_nhds continuous_rad.continuousAt).eq_of_const hu
  have hx0 : x ≠ 0 := rad_pos_iff.mp (ux.symm ▸ zero_lt_one)
  have pn := panel_near h setup r hj q.1 (q := (0, x)) hx0
  have nw := (pn.W.near ((Near.const 0).prodMk hx)).apply 2
  have lo : 0 < E 0 x := by
    have e := pow_lt_one₀ (abs_nonneg _) away (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at e
    unfold E
    linarith only [e]
  have d := (Near.const μ).mul
    (nw.sub ((Near.const C⁻¹).mul ((E_near h.tiny.of_within hx).pow (b n))))
  have w := (inv_mul_lt_iff₀ (show 0 < C by linarith only [ticket.hc])).mpr
    (((gr x ux).active lo).2.2.1 rfl)
  obtain ⟨c, hc, hc'⟩ := exists_between
    (mul_pos hm (sub_pos.mpr w))
  refine ⟨c, hc, ?_⟩
  filter_upwards [(Near.const c).ev_lt d hc', sound, hu] with _ d w u
  simp only [panel, wind, Toll.read_shift, zero_add, u, angle_eq u, Pi.smul_apply, smul_eq_mul,
    one_div] at d
  rw [mul_sub, mul_inv_cancel_left₀ hm.ne'] at d
  have e := (norm_le_jnorm 1 (Horn.error g R) q).trans (jnorm_le_iff.mpr (w.faithful q u))
  have le := (norm_le_pi_norm (Horn.error g R q).2 2).trans ((norm_snd_le _).trans e)
  simp only [Horn.error, angle_eq u, Prod.snd_sub, Pi.sub_apply, Real.norm_eq_abs] at le
  linarith only [d, (abs_le.mp le).1]

lemma play {d₀ : ℝ} {d : Hy ℝ}
    (gr : ∀ x, rad x = 1 → (panel g₀ μ R₀).Grade J n C τ d₀ (0, x))
    (base : Shoulder g₀)
    (hd : Near (𝓝 d₀) d) (rng : Ev (d ∈ Ioc 0 1))
    (ch : d₀ = 0 → Chirp n μ d R g)
    (one : s = 1 → d₀ = 0 ∧ @d = @δ) :
    Play J n s μ δ R g := by
  have test : Ev (∀ q, rad q.2 = 1 → Test g μ R J n (b n) C C τ d q) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hu => ?_
    obtain ⟨x, u, hx⟩ := (isCompact_rad_eq 1).exists_near hu
    have hn := panel_near h setup r hj q.1 (q := (0, x))
      (rad_pos_iff.mp (u.symm ▸ zero_lt_one))
    have gg := Panel.grade_ev ticket.hc ticket.ht hn
      (gr _ u) ((Near.const 0).prodMk hx) hu hd (canon_ev h r q.1)
      (fun eq => notes (ch eq) q.1)
      (fun _ _ _ _ => rng.mono fun h e => (h.1.ne' e).elim)
    filter_upwards [gg, rng, hu] with _ gg d u
    exact grade_test (unshift gg) (by linarith only [ticket.hc])
      ⟨E_pos d.1 u, E_le ⟨d.1.le, d.2⟩ _⟩
  have rr := h.radius.mem (Icc_mem_nhds r.1 r.2)
  have sound : Ev (Sound g μ R J (b n) C⁻¹ d) := by
    filter_upwards [rr, rng, h.setup, shoulder_ev h setup base, test]
      using fun _ r d u => ticket.use g μ R _ P hm r d u
  refine ⟨sound.mono (fun s => s.strict), ?_, fun e => ?_,
    fun e q x hx nx off =>
      rises h setup r hj hm ticket ((one e).1 ▸ gr) q hx nx off ((one e).2 ▸ sound)⟩
  · filter_upwards [rr, rng, sound] with _ r hd w t x
    have eq : (edge g rim stop).r t (angle x) = (edge g rim stop).r t x :=
      congrArg Prod.fst (w.strict.canonical t x)
    have h := w.radius t _ (rad_angle x)
    rw [eq] at h
    have pow := pow_le_one₀ (n := b n) (E_pos hd.1 (rad_angle x)).le
      (E_le ⟨hd.1.le, hd.2⟩ _)
    have h' := abs_le.mp ((h.trans (mul_le_of_le_one_right ticket.he.1.le pow)).trans ticket.he.2)
    exact ⟨by linarith only [r.1, h'.1], by linarith only [r.2, h'.2]⟩
  · rw [← (one e).2]
    filter_upwards [sound, rng] with _ w hd q u
    exact (jnorm_le_iff.mpr (w.faithful q u)).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hm.le (le_trans ticket.he.2 (by norm_num)))
      (pow_nonneg (E_pos hd.1 u).le _))

omit h in
/-- Two options. Away from full strength we may lock in a positive
weight floor; sufficiently close we may use cap conditions and go into
the degenerating test, using implant scale itself to lift the poles. -/
lemma deck {d₀ : ℝ}
    (base : Shoulder g₀)
    (gr : ∀ x, rad x = 1 → (panel g₀ μ R₀).Grade J n C τ d₀ (0, x))
    (choice : d₀ = 1 ∧ s ≠ 1 ∨ d₀ = 0 ∧ 0.95 ≤ s) :
    Deck J n s μ R₀ g₀ := by
  intro δ R P g h
  rcases choice with ⟨rfl, ne⟩|⟨rfl, hs⟩
  · exact play h setup r hj hm ticket gr base (.const 1)
      (.of_forall ⟨zero_lt_one, le_rfl⟩) (fun e => (one_ne_zero e).elim) (fun e => (ne e).elim)
  · exact play h setup r hj hm ticket gr base h.tiny.of_within
      (h.tiny.mem (Ioc_mem_nhdsGT zero_lt_one)) (fun _ => h.chirp hs) (fun _ => ⟨rfl, rfl⟩)

end playback

section margins

/-!
## Buying test margins

To arrange the strict tests we

* read headroom pointwise on a limit panel, using only qualitative
  positivity off poles and the jets at the poles;
* make the choices uniform, and transfer down to steady stations,
  both using strict margin transfer. The cap condition for that
  transfer is paid for by prescribed ordinary (steady) angular jets.

There are two regimes:

* away from the degenerate setting `s=1` there's a toll baseline, we
  can test with a nonsingular weight, and don't need cap readings to
  transfer (thus no prescription at early stations);
* at that setting full degeneration is allowed.
-/

namespace Panel

def chart (p : Panel) (t : ℝ) (pole : Bool) (y : V 2) :=
  let x := capP pole y
  (p.S (t, x), p.K (t, x), row (p.W (t, x)))

/-- Cap polynomial. `s` is homotopy setting, `l` is toll baseline. -/
def motif (n : ℕ) (s l : ℝ) (pole : Bool) (y : V 2) :=
  ((0:ℝ), s * rad y ^ (2*n) + l, (-s * mark pole * rad y ^ m n) • y)

structure Tuned (n : ℕ) (s l : ℝ) (p : Panel) : Prop where
  steady (t pole) : p.chart t pole = p.chart 0 pole
  jet (pole) : ∀ i ≤ z n, iteratedFDeriv ℝ i (p.chart 0 pole) 0 =
    iteratedFDeriv ℝ i (motif n s l pole) 0

def scale (s : ℝ) : ℝ := if s = 1 then 0 else 1

/-- Qualitative ideal design conditions (`NearAt` also used). -/
structure Profile (n : ℕ) (s l : ℝ) (p : Panel) : Prop where
  baseline : 0 ≤ l
  low : s ≠ 1 → 0 < l
  tuned : p.Tuned n s l
  canon : p.Canon
  speed : p.S = 0
  convex (d) : ContDiffAt ℝ 2 p.H d →
    0 < iteratedFDeriv ℝ 2 p.H d (fun _ => (0, 1, 0))
  toll : ∀ x, rad x = 1 → 0 < E (scale s) x → 0 < p.K (0, x)
  rises : s ≠ 0 → ∀ x, rad x = 1 → 0 < E 0 x → 0 < p.W (0, x) 2
  spherical : s = 0 → p.W = 0

/-- Transition data: a sequence/limit pair with qualitative conditions
on the limit, and cap jet tuning along the sequence if approaching full
strength. This will include the constant pair. -/
structure Duet (n : ℕ) (s l : Hy ℝ) (p : Hy Panel) (s₀ l₀ : ℝ) (p₀ : Panel) : Prop where
  npos : 0 < n
  setting : Near (𝓝 s₀) s
  baseline : Near (𝓝 l₀) l
  nonneg : Ev (0 ≤ l)
  canon : Ev p.Canon
  near (x : V 3) : rad x = 1 → NearAt n p p₀ (0, x)
  tuned : s₀ = 1 → Ev (p.Tuned n s l)
  profile : p₀.Profile n s₀ l₀

variable {J n : ℕ} {C τ : ℝ}

namespace Duet

/-! ### Consequences of matching polynomial caps -/

variable {a δ : Hy ℝ} {pole : Bool} {y : Hy (V 2)} {y₀ : V 2}

lemma matched_unit (ha : Near (𝓝[>] 0) a) (hy : Near (𝓝 y₀) y)
    (ma : Ev (a^2 = 2*E 0 (capP pole (a • y)))) :
    rad y₀ = 1 := by
  refine (hy.map_nhds continuous_rad.continuousAt).eq_of_const ?_
  filter_upwards [ma, cap_unit pole ha hy, ha.mem_of_within] with _ ma u pos
  change 0 < a at pos
  rw [E_eq _ u, row_capP, rad_smul, abs_of_pos pos, mul_pow, zero_pow (by decide), zero_add] at ma
  have h := mul_left_cancel₀ (pow_pos pos 2).ne' (ma.symm.trans (mul_one _).symm)
  exact (sq_eq_sq₀ (rad_nonneg _) zero_le_one).mp (by rw [one_pow]; exact h)

lemma lower_order {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d e : ℕ} (lt : d < e) (ha : Near (𝓝[>] 0) a)
    {x : Hy F} {v} (h : Near (𝓝 v) ((a^e)⁻¹ • x)) :
    Near (𝓝 0) ((a^d)⁻¹ • x) := by
  have t := (ha.of_within.pow (e-d)).smul h
  rw [zero_pow (by omega), zero_smul] at t
  refine t.congr ?_
  filter_upwards [ha.mem_of_within] with _ pos
  change 0 < a at pos
  rw [pow_sub₀ a pos.ne' lt.le, smul_smul, mul_right_comm,
    mul_inv_cancel₀ (pow_pos pos _).ne', one_mul]

lemma budget (d : ℕ) {a e : ℝ} (ma : a^2 = 2*e) :
    e ^ d ≤ a^(2*d) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by linarith only [sq_nonneg a, ma])
    (by linarith only [sq_nonneg a, ma]) _

variable {s l : Hy ℝ} {p : Hy Panel} {s₀ l₀ : ℝ} {p₀ : Panel}
  (h : Duet n s l p s₀ l₀ p₀)
include h

lemma chart_near (pole : Bool) :
    TendsCAt (z n) uf (fun _ => p.chart 0 pole) (p₀.chart 0 pole) 0 := by
  have g := h.near _ (rad_capP pole (x := 0) (by simp))
  have x : TendsCAt (z n) uf (fun _ y => ((0:ℝ), capP pole y))
      (fun y => (0, capP pole y)) 0 :=
    tendsCAt_fixed.prodMk (((cd_capP pole (by simp)).of_le
      (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)).tendsCAt)
  exact x.andThen (g.S.prodMk (g.K.prodMk (g.W.clm row)))

lemma motif_near (pole : Bool) :
    TendsCAt (z n) uf (fun _ => motif n s l pole) (motif n s₀ l₀ pole) 0 :=
  tendsCAt_fixed.prodMk
    ((((tendsCAt_const h.setting.tendsto).mul
      (cd_rad_pow (by exact even_two_mul _)).contDiffAt.tendsCAt).add
        (tendsCAt_const h.baseline.tendsto)).prodMk
    ((((tendsCAt_const h.setting.tendsto).neg.mul tendsCAt_fixed).mul
      (cd_rad_pow (by exact ⟨50*n, by unfold m; omega⟩)).contDiffAt.tendsCAt).smul tendsCAt_id))

lemma cap (tun : Ev (p.Tuned n s l))
    (ha : Near (𝓝[>] 0) a) (hy : Near (𝓝 y₀) y)
    (t : Hy ℝ) (pole : Bool) :
    let q : Hy Base := (t, capP pole (a • y))
    Near (𝓝 0) ((a^z n)⁻¹ • p.S q) ∧
    Near (𝓝 (s₀ * rad y₀ ^ (2*n))) ((a^(2*n))⁻¹ * (p.K q - l)) ∧
    Near (𝓝 ((-s₀ * mark pole * rad y₀ ^ m n) • y₀))
      ((a^(m n+1))⁻¹ • row (p.W q)) := by
  intro q
  have mrg := zoom_same ha (h.chart_near pole) (h.motif_near pole)
    (tun.mono fun tune => tune.jet pole)
  have val : Near (𝓝 0)
      ((a^z n)⁻¹ • (p.chart t pole (a•y) - motif n s l pole (a•y))) := by
    refine ((mrg _ trivial).near hy).congr ?_
    filter_upwards [tun] with _ u
    rw [u.steady t]
  have r := hy.map_nhds continuous_rad.continuousAt
  refine ⟨?_, ?_, ?_⟩
  · simpa [chart, motif] using val.fst
  · have cost := (lower_order (show 2*n < z n by unfold z b; omega) ha val).snd.fst
    have v := cost.add (h.setting.mul (r.pow (2*n)))
    rw [Prod.snd_zero, Prod.fst_zero, zero_add] at v
    refine v.congr ?_
    filter_upwards [ha.mem_of_within] with _ pos
    change 0 < a at pos
    simp [chart, motif, q, rad_smul, abs_of_pos pos, mul_pow]
    field_simp; ring
  · have wind := (lower_order (show m n+1 < z n by unfold m z b; omega) ha val).snd.snd
    have v := wind.add (((h.setting.neg.mul (.const (mark pole))).mul (r.pow (m n))).smul hy)
    rw [Prod.snd_zero, Prod.snd_zero, zero_add] at v
    refine v.congr ?_
    filter_upwards [ha.mem_of_within] with _ pos
    change 0 < a at pos
    simp only [chart, motif, q, rad_smul, abs_of_pos pos, mul_pow, Prod.smul_snd, Prod.snd_sub]
    rw [smul_sub, smul_smul _ _ (a • y), smul_smul, sub_add_eq_add_sub, add_sub_assoc]
    have e : (a ^ (m n+1))⁻¹ * (-s * mark pole * (a ^ m n * rad y ^ m n)) * a =
        -s * mark pole * rad y ^ m n := by rw [pow_succ]; field_simp
    rw [e, sub_self, add_zero]

lemma notes (tun : Ev (p.Tuned n s l)) (d : s₀ = 1 → Ev (δ = 0)) :
    Notes n p δ := by
  intro a ha _ t pole y y₀ hy q
  obtain ⟨zero, cost, wind⟩ := h.cap tun ha hy t pole
  refine ⟨zero, lower_order ?_ ha wind, fun ma => ?_⟩
  · have := h.npos; unfold m; omega
  by_cases hs : s₀ = 1
  · have rad1 := matched_unit ha hy (pole := pole) (by
      filter_upwards [ma, d hs] with _ e d
      rwa [d] at e)
    have val := (Near.const (1/4)).ev_lt cost (by rw [hs, rad1]; norm_num)
    filter_upwards [ma, val, h.nonneg, ha.mem_of_within] with _ ma v lo pos
    rw [lt_inv_mul_iff₀ (pow_pos (mem_Ioi.mp pos) _)] at v
    change a^(2*n) * (1/4) < p.K q - l at v
    linarith only [v, lo, budget n ma]
  · have pow := ha.of_within.pow (2*n)
    rw [zero_pow (by have := h.npos; omega)] at pow
    have k := (pow.mul cost).add h.baseline
    rw [zero_mul, zero_add] at k
    have lt := (pow.div (.const 4) (by norm_num)).ev_lt k
      (by rw [zero_div]; exact h.profile.low hs)
    filter_upwards [ma, lt, ha.mem_of_within] with _ ma v pos
    rw [mul_inv_cancel_left₀ (pow_pos (mem_Ioi.mp pos) _).ne', sub_add_cancel] at v
    exact (div_le_div_of_nonneg_right (budget n ma) (by norm_num)).trans v.le

/-- The wind reading reserves our height margin down to the poles:
horizontal component of order (distance)^(m+1), hence height of order
(distance)^(m+2), enough to pay (distance)^(2 b). -/
lemma flash {x : Hy (V 3)} {x₀ : V 3} (spot : Spot 0 x x₀ pole a)
    (hs : s₀ = 1) (hc : 4 < C) :
    Ev (E 0 x ^ b n < C * p.W (0, x) 2) := by
  obtain ⟨y, y₀, hy, e⟩ := spot.cap
  have r := matched_unit spot.tiny hy (pole := pole) (by
    filter_upwards [e, spot.matched] with _ e ma
    rwa [e])
  have cap := spot.tiny.of_within.smul hy
  rw [zero_smul] at cap
  have height := ((cap.map_nhds (cd_capP pole (by simp)).continuousAt).congr e).apply 2
  rw [capP_last, dotProduct_zero, sub_zero, Real.sqrt_one, mul_one] at height
  have w := (h.cap (h.tuned hs) spot.tiny hy 0 pole).2.2
  have ne := right_ne_zero_of_mul ((mark_mul pole).trans_ne one_ne_zero)
  have num := ((hy.prodMk w).map_nhds
    (continuous_fst.dotProduct continuous_snd).continuousAt).neg
  simp only [hs, r, one_pow, mul_one, neg_mul, one_mul, dotProduct_smul,
    rad_eq_one.mp r, smul_eq_mul, neg_neg] at num
  have nw := (Near.const C).mul (num.div height ne)
  rw [div_self ne, mul_one] at nw

  filter_upwards [(Near.const 1).ev_lt nw (by linarith), spot.pos, spot.matched, spot.unit, e,
    height.ev_ne (.const 0) ne, h.canon, spot.tiny.of_within.ev_lt (.const 1) zero_lt_one]
    with _ lt pos ma u e nz canon small
  have tan := tangent_last (canon.tan 0 _ u)
  have er : row x = a • y := by rw [← e, row_capP]
  rw [er, smul_dotProduct, smul_eq_mul] at tan
  rw [e] at lt
  apply lt_of_le_of_lt ((budget _ ma).trans
    (pow_le_pow_of_le_one pos.le small.le (show m n+2 ≤ 2*b n by unfold m b; omega)))
  have v := mul_lt_mul_of_pos_left lt (pow_pos pos (m n+2))
  rw [mul_one] at v
  refine lt_of_lt_of_eq v ?_
  rw [pow_succ _ (m n + 1)]
  rw [mul_left_comm]
  congr 1
  field_simp
  linear_combination -tan

omit h in
lemma high : scale s₀ = 0 ↔ s₀ = 1 := by simp [scale]

lemma transfer (hc : 4 < C) (ht : 0 < τ)
    {x : Hy (V 3)} {x₀} (hx : rad x₀ = 1) (u : Ev (rad x = 1)) (nx : Near (𝓝 x₀) x)
    (gr : p₀.Grade J n C τ (scale s₀) (0, x₀)) :
    Ev (p.Grade J n C τ (scale s₀) (0, x)) := by
  refine grade_ev hc ht (h.near _ hx) gr ((Near.const 0).prodMk nx) u (.const _) h.canon
    (fun hi => h.notes (h.tuned (high.mp hi)) fun _ => .of_forall hi)
    (fun hi pole a spot => ?_)
  rw [hi] at spot ⊢
  exact (h.flash spot (high.mp hi) hc).mono fun f _ => f

lemma self : Duet n s₀ l₀ p₀ s₀ l₀ p₀ := by
  refine ⟨h.npos, .const _, .const _, .of_forall h.profile.baseline,
    .of_forall h.profile.canon, ?_, fun _ => .of_forall h.profile.tuned, h.profile⟩
  intro x hx
  have f := h.near x hx
  exact ⟨fun a ha => (f.H a ha).contDiffAt.tendsCAt, f.S.contDiffAt.tendsCAt,
    f.K.contDiffAt.tendsCAt, f.W.contDiffAt.tendsCAt⟩

/-! ### Pointwise qualitative alternatives -/

variable {x : V 3} (hx : rad x = 1)
include hx

lemma pole_zero (hs : s₀ ≠ 1) (hx0 : E 0 x = 0) : jnorm 1 p₀.W (0, x) = 0 := by
  obtain ⟨d, hd⟩ := exists_near (𝓝[>] (0:ℝ))
  have ne := E_near hd.of_within (.const x)
  rw [hx0] at ne
  have pos := hd.mem_of_within.mono fun h => E_pos h hx
  obtain ⟨pole, a, spot⟩ := has_spot (.const x) (E_zero hx hx0).2 (.of_forall hx) ne pos
  have notes : Notes n p₀ d := h.self.notes (.of_forall h.profile.tuned) fun e => (hs e).elim
  have w := (notes.gain h.self.canon (h.self.near x hx) spot (.const (0, x))).2.1
  have val := w.mul (ne.pow (n+1))
  rw [zero_mul] at val
  exact (val.eq_of_const (pos.mono fun p => div_mul_cancel₀ _ (pow_pos p _).ne')).symm

/-- When actually testing: positive upward drift, or testing with
nondegenerate weight and vanishing wind jet. -/
lemma alternative (act : 0 < E (scale s₀) x) :
    0 < p₀.W (0, x) 2 ∨ (scale s₀ ≠ 0 ∧ jnorm 1 p₀.W (0, x) = 0 ∧ p₀.W (0, x) 2 = 0) := by
  by_cases hz : s₀ = 0
  · right
    rw [h.profile.spherical hz, jnorm_zero_fun, hz]
    simp [scale]
  rcases (E_nonneg 0 hx).eq_or_lt with e|e
  · have ne : scale s₀ ≠ 0 := by intro he; rw [he, ← e] at act; exact lt_irrefl _ act
    have j := h.pole_zero hx (mt high.mpr ne) e.symm
    exact .inr ⟨ne, j, abs_nonpos_iff.mp ((p₀.last _).trans_eq j)⟩
  exact .inl (h.profile.rises hz x hx e)

lemma pointwise (J : ℕ) : ∀ᶠ C in atTop, p₀.Grade J n C 1 (scale s₀) (0, x) := by
  have cd := fun a ha => ((h.near x hx).H a ha).contDiffAt
  have co : IsCompact slab := isCompact_Icc.prod (isCompact_closedBall ..)
  have ca : ContinuousOn (fun a => jnorm 6 p₀.H ((0, x), a)) slab := by
    intro a ha
    have near := ((cd a ha).tendsCAt (l := 𝓝 a)).tendsto_jnorm le_rfl
    exact (near.comp (tendsto_id.prodMk (tendsto_const_nhds.prodMk_nhds tendsto_id))
      ).mono_left nhdsWithin_le_nhds
  obtain ⟨bnd, bd⟩ := co.bddAbove_image ca
  simp only [grade_iff, eventually_and]
  constructor
  · exact (eventually_gt_atTop bnd).mono fun _ hb a ha => ⟨lt_of_le_of_lt (bd ⟨a, ha, rfl⟩) hb,
      h.profile.convex _ ((cd a ha).of_le (by decide))⟩
  by_cases act : 0 < E (scale s₀) x
  swap
  · exact .of_forall fun _ e => (act e).elim
  have tk := h.profile.toll x hx act
  simp only [act, forall_const, h.profile.speed, jnorm_zero_fun, one_mul, eventually_and]
  refine ⟨.of_forall (fun _ => pow_pos act _),
    (eventually_gt_atTop (_ / _)).mono fun _ v => (div_lt_iff₀ tk).mp v, ?_⟩
  rcases h.alternative hx act with w|⟨ne, j, w⟩
  · exact ⟨(eventually_gt_atTop (_ / _)).mono fun _ v _ => (div_lt_iff₀ w).mp v,
      (eventually_gt_atTop (_ / _)).mono fun _ v =>
        (div_lt_iff₀' act).mp ((sub_lt_iff_lt_add').mp ((div_lt_iff₀ w).mp v))⟩
  · simp [ne, j, w, mul_pos act (half_pos tk)]

lemma upgrade {D : ℝ} (gr : p₀.Grade J n C 1 (scale s₀) (0, x))
    (cd : C ≤ D) (ht : 0 < τ) :
    p₀.Grade J n D τ (scale s₀) (0, x) := by
  refine ⟨fun a ha => ⟨(gr.bulk a ha).1.trans_le cd, (gr.bulk a ha).2⟩, fun act => ?_⟩
  obtain ⟨-, k, w, v⟩ := gr.active act
  have wn : 0 ≤ p₀.W (0, x) 2 := (h.alternative hx act).elim le_of_lt fun e => e.2.2.ge
  have cost := mul_le_mul_of_nonneg_right cd wn
  rw [h.profile.speed, jnorm_zero_fun]
  exact ⟨mul_pos ht (pow_pos act _),
    k.trans_le (mul_le_mul_of_nonneg_right cd (h.profile.toll x hx act).le),
    fun hi => (w hi).trans_le cost,
    v.trans_le (mul_le_mul_of_nonneg_left (by gcongr) act.le)⟩

omit hx

/-! ### Uniform choices -/

/-- Global choice via self-transfer + monotonicity. Monotonicity is used
ONLY on the limit panel (where we have the sign when testing). -/
lemma compact (J : ℕ) : ∃ C : ℝ, 1000 < C ∧
    ∀ x, rad x = 1 → p₀.Grade J n C 1 (scale s₀) (0, x) := by
  obtain ⟨D, hd⟩ := exists_near (atTop : Filter ℝ)
  have ev : Ev (∀ x, rad x = 1 → p₀.Grade J n D 1 (scale s₀) (0, x)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun u => ?_
    obtain ⟨x₀, hx, nx⟩ := (isCompact_rad_eq 1).exists_near u
    obtain ⟨C, hc, gr⟩ := ((eventually_gt_atTop 4).and (h.pointwise hx J)).exists
    filter_upwards [h.self.transfer hc zero_lt_one hx u nx gr, u,
      hd.ev (eventually_ge_atTop C)] with _ gr u ge using h.upgrade u gr ge zero_lt_one
  obtain ⟨i, d, gr⟩ := ((hd.ev (eventually_gt_atTop 1000)).and ev).exists
  exact ⟨_, d, gr⟩

/-- Once the strict margins are arranged for a constant speed tolerance
on the limit panel, we can actually support any positive speed tolerance
there. This lets us fix all solver parameters and transfer the margins. -/
lemma buy [Horn.API] (J : ℕ) : ∃ C τ, Ticket J n C τ ∧
    Ev (∀ x, rad x = 1 → p.Grade J n C τ (scale s₀) (0, x)) := by
  obtain ⟨C, hc, gr⟩ := h.compact J
  obtain ⟨τ, t⟩ := ticket J h.npos hc
  refine ⟨_, _, t, ev_forall.mpr fun x => ev_imp.mpr fun u => ?_⟩
  obtain ⟨x₀, hx, nx⟩ := (isCompact_rad_eq 1).exists_near u
  exact h.transfer t.hc t.ht hx u nx (h.upgrade hx (gr _ hx) le_rfl t.ht)

omit h

lemma serve [Horn.API] {g : Hy Met} {μ R : Hy ℝ}
    (h : Duet n s l (panel g μ R) s₀ l₀ p₀)
    (setup : Ev (Setup g rim stop)) (shoulder : Ev (Shoulder g))
    (radius : Ev (R ∈ Ioo 0.165 0.175)) (pos : Ev (0 < μ)) (hj : z n ≤ J) :
    Ev (Deck J n s μ R g) := by
  obtain ⟨C, τ, t, gr⟩ := h.buy J
  have ch : Ev (scale s₀ = 1 ∧ s ≠ 1 ∨ scale s₀ = 0 ∧ 0.95 ≤ s) := by
    by_cases hs : s₀ = 1
    · have lt : 0.95 < s₀ := hs.symm ▸ (by norm_num : (0.95:ℝ) < 1)
      exact (h.setting.mem (le_mem_nhds lt)).mono fun le => .inr ⟨high.mpr hs, le⟩
    · exact (h.setting.ev_ne (.const 1) hs).mono fun ne => .inl ⟨ite_eq_right hs, ne⟩
  filter_upwards [gr, setup, shoulder, radius, pos, ch] with _ gr u sh r pos ch
    using deck u r hj pos t sh gr ch

end Duet
end Panel
end margins

section polar

/-!
## Test readings near a null-sliced model

To use the scalar Hamiltonian of the spacelike slicing close to this
model, we have to control it smoothly despite the slicing degeneracy.
We use primal criticality: write the velocity as solving the Lagrange
equations for optimizing spatial momentum on a cone section, after time
scaling. At the limit the spatial block is singular, but the _bordered_
equations are not (for the momentum range here; always nonzero radial
component). We get smooth convergence of the Hamiltonian, and of all
the readings needed.

We identify the limiting readings. The bulk Hamiltonian, at arbitrary
radial and angular trial data, is strictly convex in radial location.
-/

/-! ### The bordered system -/

def rayVec (v : V 3) := tx (-1) v

def resid (M : Mat 4 4) (p : V 3) (y : ℝ × V 3) :=
  (bil M (rayVec y.2) (rayVec y.2), sp (M *ᵥ rayVec y.2) + y.1 • p)

/-- Criticality equations: (-1, spatial velocity) null; lowered spatial
part = -(positive multiplier) times spatial momentum. -/
structure Critical (M : Mat 4 4) (p : V 3) (y : ℝ × V 3) : Prop where
  pos : 0 < y.1
  zero : resid M p y = 0

/-- No isotropic spatial kernel vector compatible with the momentum. -/
structure Border (M : Mat 4 4) (p : V 3) : Prop where
  symm : M.IsSymm
  ne : p ≠ 0
  ker : ∀ w : V 3, p ⬝ᵥ w = 0 → bil M (tx 0 w) (tx 0 w) = 0 → w = 0

namespace Critical

variable {M : Mat 4 4} {p : V 3} {y y' : ℝ × V 3}

lemma pair_iff (M : Mat 4 4) (v : V 4) (c : ℝ) (p : V 3) :
    sp (M *ᵥ v) + c • p = 0 ↔
      ∀ w, bil M (tx 0 w) v = -(c * (p ⬝ᵥ w)) := by
  simp only [bil, dotProduct_comm (tx _ _), dot_tx_zero, ← add_eq_zero_iff_eq_neg,
    ← smul_eq_mul, ← smul_dotProduct, ← add_dotProduct]
  exact ⟨fun h w => by rw [h, zero_dotProduct], fun h => funext fun i => by
    simpa only [dotProduct_single, mul_one, Pi.zero_apply] using h (Pi.single i 1)⟩

lemma pair (h : Critical M p y) :
    ∀ w, bil M (tx 0 w) (rayVec y.2) = -(y.1 * (p ⬝ᵥ w)) :=
  (pair_iff ..).mp (congrArg Prod.snd h.zero)

lemma null (h : Critical M p y) : bil M (rayVec y.2) (rayVec y.2) = 0 :=
  congrArg Prod.fst h.zero

lemma unique (h : Critical M p y) (h' : Critical M p y')
    (b : Border M p) : y.2 = y'.2 := by
  let w := y.2 - y'.2
  have eq : tx 0 w = rayVec y.2 - rayVec y'.2 := by
    rw [rayVec, rayVec, ← tx_sub, sub_self]
  have h1 := h.pair w
  have h2 := h'.pair w
  have orth : p ⬝ᵥ w = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (add_pos h.pos h'.pos).ne'
    rw [add_mul, ← neg_eq_zero, neg_add, ← h1, ← h2, eq, bil_sub_left, bil_sub_left,
      h.null, h'.null, b.symm.bil_comm]; ring
  refine sub_eq_zero.mp (b.ker w orth ?_)
  nth_rw 2 [eq]
  rw [bil_sub_right, h1, h2, orth]
  ring

lemma cd {k : ℕ∞ω} {M : Mat 4 4} {p : V 3} {y : ℝ × V 3} :
    ContDiffAt ℝ k (fun z => resid z.1.1 z.1.2 z.2) ((M, p), y) := by
  have rv : ContDiffAt ℝ k (fun z => rayVec z.2.2) ((M, p), y) :=
    contDiffAt_const.tx contDiffAt_snd.snd
  exact (contDiffAt_fst.fst.bil rv rv).prodMk
    ((contDiffAt_fst.fst.matrix_mulVec rv).sp.add
      (contDiffAt_snd.fst.smul contDiffAt_fst.snd))

lemma jac (h : Critical M p y) (b : Border M p) (u : ℝ × V 3) :
    fderiv ℝ (resid M p) y u = (-2*y.1*(p ⬝ᵥ u.2), sp (M *ᵥ tx 0 u.2) + u.1 • p) := by
  let f := fun t : ℝ => y + t • u
  have hf : HasDerivAt f u 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add y
  have dif : DifferentiableAt ℝ (resid M p) (f 0) :=
    (cd.comp (f 0) ((contDiffAt_const (c := (M, p))).prodMk contDiffAt_id)).differentiableAt_one
  have hv : HasDerivAt (fun t => rayVec (f t).2) (tx 0 u.2) 0 :=
    (hasDerivAt_const ..).tx hf.snd
  have df : HasDerivAt (fun t => (f t).1) u.1 0 := hf.fst
  have hm := hasDerivAt_const (0:ℝ) M
  have eq := (dif.hasFDerivAt.comp_hasDerivAt _ hf).unique
    ((hm.bil hv hv).prodMk ((hm.matrix_mulVec hv).sp.add (df.smul_const p)))
  rw [show f 0 = y from by simp [f]] at eq
  rw [eq, b.symm.bil_comm (rayVec _), h.pair, Matrix.zero_mulVec, zero_add,
    show bil (0 : Mat 4 4) (rayVec y.2) (rayVec y.2) = 0 by simp [bil]]
  congr 1; ring

lemma inv_lemma {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (h : ∀ x, L x = 0 → x = 0) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero L).mpr h
  exact ⟨(LinearEquiv.ofBijective _ ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩)
    |>.toContinuousLinearEquiv, rfl⟩

lemma invertible (h : Critical M p y) (b : Border M p) :
    (fderiv ℝ (resid M p) y).IsInvertible := by
  refine inv_lemma _ fun u hu => ?_
  rw [h.jac b, Prod.mk_eq_zero] at hu
  have ho := (mul_eq_zero.mp hu.1).resolve_left (mul_ne_zero (by norm_num) h.pos.ne')
  have hz := b.ker u.2 ho (by rw [(pair_iff ..).mp hu.2, ho, mul_zero, neg_zero])
  have e := hu.2
  rw [hz] at e
  have : u.1 • p = 0 := by simpa using e
  exact Prod.ext ((smul_eq_zero.mp this).resolve_right b.ne) hz

/-- Critical spatial velocity in the scaled metric agrees with the scaled
physical velocity. `u` is the tangent in physical slicing with time
component μ⁻¹; it's null and its spatial momentum is a positive multiple
of p. -/
lemma velocity {g : Met} {z : V 4} {μ : ℝ}
    (h : Critical M p y) (hm : 0 < μ) (hs : SteadyMetric g) (sl : Sliced (g z))
    (link : ∃ a : ℝ, 0 < a ∧ M = a • Clock.back (-1/μ) 0 g z) :
    y.2 = μ⁻¹ • Bichar.vel (g z) p := by
  obtain ⟨a, ha, eq⟩ := link
  have ts (t : ℝ) : g (tx t (sp z)) = g z := by
    have ht := congrFun (hs (t - z 0)) (tx (z 0) (sp z))
    rwa [shift_tx, tx_sp, add_sub_cancel] at ht
  have back (v w) : bil M v w =
      a * bil (g z) (tx (-1/μ * v 0) (sp v)) (tx (-1/μ * w 0) (sp w)) := by
    simp [eq, smul_bil, Clock.bil_back, Clock.fderiv_read (φ := 0) _ (differentiableAt_const _),
      Clock.read, ts]
  let u := tx μ⁻¹ y.2
  have un : bil (g z) u u = 0 := by
    simpa [back, rayVec, neg_div, ha.ne'] using h.null
  have e : mom (g z) u = (y.1 / a) • p := by
    rw [mom, sp_neg, neg_eq_iff_add_eq_zero, pair_iff]
    intro w
    have hp := h.pair w
    rw [back] at hp
    rw [div_mul_eq_mul_div, ← neg_div, eq_div_iff ha.ne', mul_comm]
    simpa [u, rayVec, neg_div] using hp
  have t := tang_mom sl un (inv_pos.mpr hm)
  rw [e, tang_smul _ _ (div_pos h.pos ha)] at t
  simpa [u, tang, sp_smul] using congrArg sp t.symm

end Critical

/-! ### The ideal critical velocity -/

/-- Lightweight assumptions to compute in polar coordinates in the model. -/
structure Ideal (l : Neck) (C s R : ℝ) : Prop where
  C_pos : 0 < C
  c_pos : 0 < l.c
  trial : -C * (R - 0.17) = l.u s
  flat : ∀ θ, rad θ = 1 → l.F θ = 0
  tangent : ∀ θ, rad θ = 1 → θ ⬝ᵥ l.B θ = 0

abbrev Pin := Base →L[ℝ] ℝ

/-- Angular momentum vector (negative sign convention). -/
def tangential (x : V 3) (p : Pin) := angle x - normal x (1, p)

def ideal (l : Neck) (C s R : ℝ) : Panel where
  H := fun ⟨⟨_, x⟩, r, p⟩ =>
    let d := tangential x p
    l.c * C * (r - R)^2 - l.K s (angle x) * (r-R) -
      (d ⬝ᵥ s • l.B (angle x)) - C * (d ⬝ᵥ d) / 2
  S := fun _ => 0
  K := fun q => l.K s (angle q.2)
  W := fun q => rad q.2 • -(s • l.B (angle q.2))

def vr (l : Neck) (C s R : ℝ) (x : V 3) (r : ℝ) (p : Pin) :=
  l.c * C * (r-R)^2 - l.K s (angle x) * (r-R) +
    C * (tangential x p ⬝ᵥ tangential x p) / 2

def va (l : Neck) (C s : ℝ) (x : V 3) (p : Pin) :=
  s • l.B (angle x) + C • tangential x p

def polar (l : Neck) (C s R : ℝ) (x : V 3) (r : ℝ) (p : Pin) :=
  vr l C s R x r p • angle x + r • va l C s x p

namespace Ideal

variable {l : Neck} {C s R : ℝ} (h : Ideal l C s R) {x : V 3} {r : ℝ} {p : Pin}

lemma tangent_d (x : V 3) (p : Pin) : tangential x p ⬝ᵥ angle x = 0 := by
  rw [tangential, sub_dotProduct, normal_radial, rad_eq_one.mp (rad_angle _), sub_self]

lemma amount (hr : 0 < r) (w : V 3) :
    normal x (r, p) ⬝ᵥ w =
      angle x ⬝ᵥ w - tangential x p ⬝ᵥ Neck.dθ (r • angle x) w := by
  apply mul_left_cancel₀ hr.ne'
  rw [mul_sub, ← smul_eq_mul r (tangential _ _ ⬝ᵥ _), ← dotProduct_smul, Neck.dθ,
    ← tangent_split x hr, dotProduct_sub, dotProduct_smul, tangent_d, smul_zero, sub_zero,
    tangential, sub_dotProduct, normal_dot, normal_dot]
  field_simp; ring

lemma tangential_zero (x : V 3) : tangential x 0 = 0 := by
  rw [tangential, normal_zero, sub_self]

lemma border (hr : 0 < r) (t : ℝ) :
    Border (l.metric C s 0 (tx t (r • angle x))) (normal x (r, p)) where
  symm := l.symm ..
  ne := normal_ne _ _
  ker := by
    intro w hv hz
    have d : Neck.dθ (r • angle x) w = 0 := by
      simpa [Neck.bil_metric, Neck.form, dotProduct_self_eq_zero] using hz
    rw [amount hr, d, dotProduct_zero, sub_zero] at hv
    have e := tangent_split x hr w
    rw [← Neck.dθ, d, hv] at e
    simpa using e

include h

lemma radial :
    angle x ⬝ᵥ polar l C s R x r p = vr l C s R x r p := by
  rw [polar, dotProduct_add, dotProduct_smul, rad_eq_one.mp (rad_angle _),
    dotProduct_smul, va, dotProduct_add, dotProduct_smul, h.tangent _ (rad_angle x),
    dotProduct_smul, dotProduct_comm, tangent_d]
  simp

lemma angular (hr : 0 < r) :
    Neck.dθ (r • angle x) (polar l C s R x r p) = va l C s x p := by
  apply smul_right_injective _ hr.ne'
  dsimp only
  rw [Neck.dθ, ← tangent_split x hr, h.radial, polar, add_sub_cancel_left]

lemma value (hr : 0 < r) (t : ℝ) :
    normal x (r, p) ⬝ᵥ polar l C s R x r p = (ideal l C s R).H ((t, x), r, p) := by
  rw [amount hr, h.radial, h.angular hr, va, dotProduct_add, vr]
  simp only [ideal, dotProduct_smul, smul_eq_mul]
  ring

lemma critical (hr : 0 < r) (t : ℝ) :
    Critical (l.metric C s 0 (tx t (r • angle x))) (normal x (r, p))
      (C, polar l C s R x r p) := by
  have drift :
      Neck.dθ (r • angle x) (polar l C s R x r p) +
        (s * -1) • l.B (angle x) = C • tangential x p := by
    rw [h.angular hr, va, mul_neg_one, neg_smul, add_neg_cancel_comm]
  refine ⟨h.C_pos, Prod.ext ?_ ((Critical.pair_iff ..).mpr fun w => ?_)⟩
  · have X : Neck.X C (r • angle x) - l.u s = -C * (r-R) := by
      rw [Neck.X, rad_smul, rad_angle, abs_of_pos hr, ← h.trial]
      ring
    simp only [resid, rayVec, Neck.bil_metric, Neck.form, sp_tx, tx_zero, Neck.dX,
      angle_smul hr, angle_angle, drift, Neck.potential, X, h.flat _ (rad_angle _),
      h.radial, vr, dotProduct_smul, smul_dotProduct, smul_eq_mul, Prod.fst_zero]
    ring
  · simp only [rayVec, Neck.bil_metric, Neck.form, sp_tx, tx_zero, Neck.dX,
      angle_smul hr, angle_angle, drift, mul_zero, zero_mul, zero_smul, add_zero]
    rw [amount hr, dotProduct_smul, smul_eq_mul, dotProduct_comm _ (tangential _ _)]
    ring

end Ideal

/-! ### Approach through scaled metrics -/

def band := Ioo (0.159 : ℝ) 0.181

def spanBand : Set (V 4) := {z | rad (sp z) ∈ band}

structure Linked (g f : Met) (μ : ℝ) : Prop where
  pos : 0 < μ
  steady : SteadyMetric g
  setup : Setup g rim stop
  back : ∀ z ∈ spanBand, ∃ a : ℝ, 0 < a ∧ f z = a • Clock.back (-1/μ) 0 g z

structure Approach (k : ℕ) (l : Neck) (C s R₀ : ℝ)
    (g f : Hy Met) (μ R : Hy ℝ) : Prop where
  ideal : Ideal l C s R₀
  band : R₀ ∈ band
  radius : Near (𝓝 R₀) R
  linked : Ev (Linked g f μ)
  tends : TendsCOn (k+1 : ℕ) uf @f (l.metric C s 0) spanBand

abbrev State := Base × Jet

def place (d : State) := tx d.1.1 (d.2.1 • angle d.1.2)

def pin (d : State) := normal d.1.2 d.2

def fly (g : Met) (μ : ℝ) (d : State) :=
  μ⁻¹ • Bichar.vel (g (place d)) (pin d)

def glide (l : Neck) (C s R : ℝ) (d : State) :=
  polar l C s R d.1.2 d.2.1 d.2.2

def Good (d : State) := d.1.2 ≠ 0 ∧ d.2.1 ∈ band

variable {d : State}

namespace Good

variable (hd : Good d)
include hd

lemma pos : 0 < d.2.1 := lt_trans (by norm_num) hd.2.1

lemma mem : place d ∈ spanBand := by
  simpa [spanBand, place, rad_smul, abs_of_pos hd.pos] using hd.2

lemma reg {g f : Met} {μ : ℝ} (u : Linked g f μ) : Regular g (place d) :=
  u.setup.regular _ (Ioo_subset_Icc_self.trans
    (Icc_subset_Icc (by unfold rim; norm_num) (by unfold stop; norm_num)) hd.mem)

lemma ev : ∀ᶠ d' in 𝓝 d, Good d' :=
  (continuousAt_fst.snd.eventually_ne hd.1).and
    (continuousAt_snd.fst.eventually (isOpen_Ioo.mem_nhds hd.2))

lemma cd_place {k : ℕ∞ω} : ContDiffAt ℝ k place d :=
  contDiffAt_fst.fst.tx (contDiffAt_snd.fst.smul
    ((contDiffAt_angle hd.1).comp d contDiffAt_fst.snd))

lemma cd_pin {k : ℕ∞ω} : ContDiffAt ℝ k pin d :=
  (cd_normal hd.1 hd.pos.ne').comp d (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma amount {g f : Met} {μ : ℝ} (u : Linked g f μ) :
    pin d ⬝ᵥ fly g μ d = Horn.ham g μ d := by
  have ne : pin d ≠ 0 := normal_ne _ _
  rw [fly, dotProduct_smul, dot_vel (hd.reg u).sliced ne, smul_eq_mul, ← div_eq_inv_mul]
  rfl

end Good

variable {k : ℕ} {l : Neck} {C s R₀ : ℝ} {g f : Hy Met} {μ R : Hy ℝ}

variable (h : Approach k l C s R₀ g f μ R)
include h

/-- Across the degeneration the critical velocity approaches, smoothly,
the explicit polar formula. Existence by ordinary IFT; identify on
the model side by uniqueness and on the physical side by momenta. -/
lemma fly_near (hd : Good d) :
    TendsCAt (k+1 : ℕ) uf (fun _ => fly g μ) (glide l C s R₀) d := by
  let y := (C, glide l C s R₀ d)
  have pair := (hd.cd_place.tendsCAt.andThen (h.tends _ hd.mem)).prodMk hd.cd_pin.tendsCAt
  have res := (((tendsCAt_id (x := (d, y))).fst.andThen pair).prodMk
    tendsCAt_id.snd).post Critical.cd
  have hc : Critical (l.metric C s 0 (place d)) (pin d) y :=
    h.ideal.critical hd.pos d.1.1
  have hb : Border (l.metric C s 0 (place d)) (pin d) := Ideal.border hd.pos d.1.1
  obtain ⟨v, v₀, n, eq, sol, sol₀, -⟩ :=
    res.exists_implicit (by simp) hc.zero (hc.invertible hb)
  have pos := lt_mem_nhds (show 0 < (v₀ d).1 from eq.symm ▸ hc.pos)
  refine n.snd.congr ?_ ?_
  · filter_upwards [tendsto_fst.eventually h.linked, tendsto_snd.eventually hd.ev,
      n.fst.tendsto.eventually pos, sol] with ⟨i, d'⟩ u hd p sol
    have cr : Critical (f (place d')) (pin d') (v i d') := ⟨p, sol⟩
    exact cr.velocity u.pos u.steady (hd.reg u).sliced (u.back _ hd.mem)
  · filter_upwards [hd.ev, n.fst.contDiffAt.continuousAt.eventually pos, sol₀] with d hd p sol
    exact (h.ideal.critical hd.pos d.1.1).unique ⟨p, sol⟩ (Ideal.border hd.pos _) |>.symm

lemma scalar_near (hd : Good d) :
    TendsCAt (k+1 : ℕ) uf (fun _ => Horn.ham g μ) (ideal l C s R₀).H d := by
  have n := (hd.cd_pin.tendsCAt.prodMk (fly_near h hd)).post
    (contDiffAt_fst.dotProduct contDiffAt_snd)
  exact n.congr (((tendsto_fst.eventually h.linked).and (tendsto_snd.eventually hd.ev)).mono
    fun _ hz => hz.2.amount hz.1)
    (hd.ev.mono fun _ hd => h.ideal.value hd.pos _)

/-! ### Convexity and readings -/

omit h

def slope (l : Neck) (C s R : ℝ) (d : State) :=
  2 * (l.c*C) * (d.2.1 - R) - l.K s (angle d.1.2)

def outward : State := (0, 1, 0)

lemma radial_deriv (hd : DifferentiableAt ℝ (ideal l C s R₀).H d) :
    fderiv ℝ (ideal l C s R₀).H d outward = slope l C s R₀ d := by
  obtain ⟨q, r, p⟩ := d
  have der := hd.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_const r q).prodMk
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r p)))
  apply der.unique
  simp only [Function.comp_def, ideal, slope]
  have dr := (hasDerivAt_id' r).sub_const R₀
  refine (((((dr.pow 2).const_mul _).sub (dr.const_mul _)).sub_const _).sub_const _).congr_deriv ?_
  norm_num; ring

lemma ideal_convex (i : Ideal l C s R₀) {d : Base × Jet}
    (hd : ContDiffAt ℝ 2 (ideal l C s R₀).H d) :
    0 < iteratedFDeriv ℝ 2 (ideal l C s R₀).H d (fun _ => (0, 1, 0)) := by
  obtain ⟨q, r, p⟩ := d
  have line : HasDerivAt (fun x => (q, x, p)) outward r :=
    (hasDerivAt_const ..).prodMk ((hasDerivAt_id' r).prodMk (hasDerivAt_const ..))
  have der := (((hd.fderiv_right (by decide)).differentiableAt_one.hasFDerivAt
    ).comp_hasDerivAt r line).clm_apply (hasDerivAt_const r outward)
  rw [map_zero, add_zero] at der
  have sec : HasDerivAt (fun x => slope l C s R₀ (q, x, p)) (2 * (l.c*C)) r := by
    simp only [slope]
    exact ((((hasDerivAt_id' r).sub_const _).const_mul _).sub_const _).congr_deriv (mul_one _)
  rw [iteratedFDeriv_two_apply]
  refine (der.unique (sec.congr_of_eventuallyEq ?_)).symm ▸
    mul_pos zero_lt_two (mul_pos i.c_pos i.C_pos)
  filter_upwards [line.continuousAt.eventually (hd.eventually (by decide))] with x hx
  exact radial_deriv (hx.differentiableAt (by decide))

/-- Smooth comparison of readings follows (toll by the radial derivative,
wind by the angular velocity). -/
lemma approach_near {n : ℕ} (h : Approach (z n) l C s R₀ g f μ R)
    {q : Base} (hq : q.2 ≠ 0) :
    Panel.NearAt n (panel g μ R) (ideal l C s R₀) q := by
  have hd : Good (q, R₀, 0) := ⟨hq, h.band⟩
  have nn : ((z n : ℕ) : ℕ∞ω) ≤ ↑(z n+1 : ℕ) := Nat.cast_le.mpr (by omega)
  have j : TendsCAt (z n) uf (fun _ q => ((q, R, 0) : State))
      (fun q => (q, R₀, 0)) q :=
    tendsCAt_id.prodMk ((tendsCAt_const h.radius.tendsto).prodMk tendsCAt_fixed)
  have sn := scalar_near h hd
  constructor
  · intro a ha
    have hd : Good (q, a) :=
      ⟨hq, Icc_subset_Ioo (by norm_num) (by norm_num) ha.1⟩
    exact (scalar_near h hd).of_le (by exact_mod_cast show 6 ≤ z n+1 from by unfold z b; omega)
  · refine (j.andThen (sn.of_le nn)).congr (.of_forall fun _ => (speed_eq ..).symm)
      (.of_forall fun q => ?_)
    simp [ideal, Ideal.tangential_zero]
  · have neg := (((sn.fderiv_right (m := z n) (by simp)).clm_apply
      (tendsCAt_fixed (c := outward))).neg)
    refine (j.andThen neg).congr ?_ ?_
    · filter_upwards [tendsto_fst.eventually h.linked, j.tendsto.eventually hd.ev]
        with ⟨i, q⟩ u gd
      rw [outward, trial_deriv gd.1 gd.pos (gd.reg u)]
      simp [panel]
    · filter_upwards [j.contDiffAt.continuousAt.eventually hd.ev] with q gd
      rw [radial_deriv ((scalar_near h gd).contDiffAt.differentiableAt (by simp))]
      simp [slope, ideal]
  · have ff := j.andThen ((fly_near h hd).of_le nn)
    have ne : R₀ • angle q.2 ≠ 0 :=
      smul_ne_zero hd.pos.ne' (rad_pos_iff.mp (by simp))
    have d := (j.snd.fst.smul (j.fst.snd.post (contDiffAt_angle hq))).post
      ((contDiffAt_angle ne).fderiv_right (m := z n) le_rfl)
    have w := (j.fst.snd.post (contDiffAt_rad hq)).smul ((d.clm_apply ff).neg)
    refine w.congr (.of_forall fun _ => ?_) (.of_forall fun q => ?_)
    · simp [panel, wind, Toll.read, fly, pin, place, normal_zero, div_eq_mul_inv, smul_smul]
    · simp only [glide]
      rw [← Neck.dθ, h.ideal.angular hd.pos]
      simp [va, Ideal.tangential_zero, ideal]

end polar

section production

/-!
## Tolerance for deck production

The optical palette and prescribed steady angular jets give strict
margins, hence playback capability (`Deck`). We obtain a positive
fit tolerance, uniform in stage and curvature for a fixed apparatus.
-/

open SmoothBranching.Sphere.Optics Reed

variable {J n j : ℕ} {γ H δ C : ℝ} {model : ℝ → Neck}

def baseline (c s : ℝ) := 2 * (1-s) * √c

lemma baseline_nonneg (c : ℝ) {s : ℝ} (hs : s ∈ Icc 0 1) : 0 ≤ baseline c s :=
  mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hs.2)) (Real.sqrt_nonneg _)

public lemma cap_local (pole : Bool) : ∀ᶠ y in 𝓝 0, rad (capP pole y) = 1 :=
  (continuous_rad.continuousAt.eventually (ge_mem_nhds (by simp : rad (0:V 2) < 1))).mono
    fun _ u => rad_capP _ u

lemma tuned_panel {g : Met} {c s μ R : ℝ}
    (steady : SteadyMetric g) (hm : 0 < μ)
    (pitch : Pitch (m n) n R c s μ (0 : Message j) g) (hj : z n ≤ j) :
    (panel g μ R).Tuned n s (baseline c s) where
  steady t pole := by
    conv => rhs; rw [← steady t]
    funext y
    simp [Panel.chart, panel, speed, toll, wind, Toll.read_shift]
  jet pole i hi := by
    refine ((EqJet.smul (EqJet.const μ⁻¹) (pitch pole)).congr ?_ ?_).eq i (hi.trans hj)
    · filter_upwards [cap_local pole] with y u
      simp [Panel.chart, panel, speed, toll, wind, u, angle_eq u, readCap, div_eq_inv_mul]
    · refine .of_forall fun y => ?_
      simp only [Panel.motif, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, unpack_zero,
        add_zero, Prod.smul_mk, mul_zero, smul_eq_mul, smul_smul, baseline,
        inv_mul_cancel_left₀ hm.ne']
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_neg, inv_mul_cancel₀ hm.ne', neg_one_mul]

lemma belt {x : V 3} (h : 0 < E 0 x) :
    |x 2| < 1 ∧ x ≠ Neck.north ∧ x ≠ -Neck.north := by
  have hi : |x 2| < 1 := lt_of_pow_lt_pow_left₀ 2 zero_le_one (by
    rw [sq_abs]; unfold E at h; linarith only [h])
  refine ⟨hi, ?_, ?_⟩ <;> rintro rfl <;> simp [Neck.north] at hi

lemma tuned_ideal {l : Neck} (mel : Mellow n l) (C s R : ℝ) :
    (ideal l C s R).Tuned n s (baseline l.c s) where
  steady _ _ := rfl
  jet pole i _ := by
    have eq : (ideal l C s R).chart 0 pole =ᶠ[𝓝 0] Panel.motif n s (baseline l.c s) pole := by
      filter_upwards [cap_local pole, mel.cap pole] with y u h
      simp only [Panel.chart, ideal, Panel.motif, u, angle_eq u, Neck.K, h.1, baseline]
      rw [one_smul, map_neg, map_smul, h.2, smul_smul, ← neg_smul, ← neg_mul, ← mul_assoc]
    exact (eq.iteratedFDeriv ℝ i).eq_of_nhds

lemma profile {l : Neck} (v : l.Valid H δ false) (mel : Mellow n l)
    {C s R : ℝ} (hs : s ∈ Icc 0 1) (i : Ideal l C s R) :
    (ideal l C s R).Profile n s (baseline l.c s) := by
  have lo (ne : s ≠ 1) : 0 < baseline l.c s :=
    mul_pos (mul_pos zero_lt_two (sub_pos.mpr (lt_of_le_of_ne hs.2 ne)))
      (Real.sqrt_pos.mpr i.c_pos)
  refine ⟨baseline_nonneg _ hs, lo, tuned_ideal mel C s R, ?_, rfl,
    fun _ => ideal_convex i, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => rfl, by simp [ideal], fun t x hx => ?_⟩
    simp [ideal, angle_eq hx, dotProduct_smul, dotProduct_neg, v.tang x hx]
  · intro x hx he
    simp only [ideal, angle_eq hx, Neck.K]
    by_cases e : s = 1
    · rw [show Panel.scale s = 0 from ite_eq_left e] at he
      simpa [e] using mel.pos x hx (belt he).1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hs.1 (v.k x hx).1) (lo e)
  · intro ne x hx he
    have b := v.lyap x hx (v.flat rfl x hx) (belt he).2.1 (.inr (belt he).2.2)
    simpa [ideal, angle_eq hx, hx] using mul_neg_of_pos_of_neg (lt_of_le_of_ne hs.1 ne.symm) b
  · intro e
    funext x
    simp [ideal, e]

public lemma trial_mem {c s : ℝ} (hb : 1000 ≤ C) (hc : c ∈ Curv) (hs : s ∈ Icc 0 1) :
    trial C c s ∈ Ioo 0.165 0.175 := by
  have root : 1/3 ≤ √c := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hc.1)
  have pos : 0 < C := by linarith
  have hi : (1-s)/√c ≤ 3 :=
    (div_le_iff₀ (by linarith)).mpr (by linarith only [hs.1, root])
  unfold trial
  exact ⟨lt_sub_comm.mp ((div_lt_iff₀ pos).mpr (by linarith)),
    (sub_le_self _ (div_nonneg (div_nonneg (sub_nonneg.mpr hs.2) (Real.sqrt_nonneg _))
      pos.le)).trans_lt (by norm_num)⟩

variable (pal : Palette γ H δ false model)
include pal

lemma metric_cd {c s : ℝ} (hc : c ∈ Curv) {x : V 4} (hx : sp x ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (model q.1.1).metric C q.1.2 0 q.2) ((c, s), x) := by
  have j : ContDiffAt ℝ ∞ (fun q => (q.1.1, q.2)) ((c, s), angle (sp x)) :=
    contDiffAt_fst.fst.prodMk contDiffAt_snd
  have cd := Neck.cd_metric (x := (c, s)) (n₀ := fun p => model p.1)
    (k := ∞) (C₀ := fun _ => C) (s₀ := Prod.snd) (w₀ := fun _ => 0)
    (by simp only [pal.c]; exact contDiffAt_fst)
    (by rw [pal.c]; exact curv_pos hc) contDiffAt_const contDiffAt_snd contDiffAt_const hx
    ((pal.k_cd _ hc _ (rad_angle _)).comp ((c, s), angle (sp x)) (f := fun q => (q.1.1, q.2)) j)
    ((pal.F_cd _ hc _ (rad_angle _)).comp ((c, s), angle (sp x)) (f := fun q => (q.1.1, q.2)) j)
    ((pal.B_cd _ hc _ (rad_angle _)).comp ((c, s), angle (sp x)) (f := fun q => (q.1.1, q.2)) j)
  exact cd

def Proxy (τ : ℝ) (J : ℕ) (l : Neck) (C s : ℝ) (f : Met) :=
  ∀ x ∈ spanBand,
    ContDiffAt ℝ (J+5 : ℕ) f x ∧ jnorm (J+5) (f - l.metric C s 0) x ≤ τ

omit pal in
lemma proxy_of_fit {τ : ℝ} {l : Neck} {s μ : ℝ} {g : Met}
    (fit : ExactFit τ J l C s μ g)
    (pos : 0 < μ) (st : SteadyMetric g) (u : Setup g rim stop) :
    ∃ f, Linked g f μ ∧ Proxy τ J l C s f := by
  obtain ⟨f, -, h⟩ := fit
  exact ⟨f, ⟨pos, st, u, fun x hx => (h x (Ioo_subset_Icc_self hx)).1⟩,
    fun x hx => (h x (Ioo_subset_Icc_self hx)).2⟩

variable {c s τ : Hy ℝ} {c₀ s₀ : ℝ} {f : Hy Met}

lemma proxy_near
    (hc : Near (𝓝 c₀) c) (cur : c₀ ∈ Curv) (hs : Near (𝓝 s₀) s) (ht : Near (𝓝 0) τ)
    (p : Ev (Proxy τ J (model c) C s f)) {x} (hx : x ∈ spanBand) :
    TendsCAt (J+5 : ℕ) uf @f ((model c₀).metric C s₀ 0) x := by
  have open_ : IsOpen spanBand :=
    isOpen_Ioo.preimage (continuous_rad.comp (show Continuous (@sp 3) from
      continuous_pi fun _ => continuous_apply _))
  have ne : sp x ≠ 0 := rad_pos_iff.mp (lt_trans (by norm_num) hx.1)

  let M : Hy Met := (model c).metric C s 0
  have top : ((J+5 : ℕ) : ℕ∞ω) ≤ ∞ := by
    rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top
  have mm : TendsCAt (J+5 : ℕ) uf @M ((model c₀).metric C s₀ 0) x := by
    have t := ((tendsCAt_const (hc.prodMk hs).tendsto).prodMk tendsCAt_id).post
      ((metric_cd (C := C) pal cur ne).of_le top)
    exact t
  have d : TendsCAt (J+5 : ℕ) uf (fun _ => f - M) 0 x := by
    apply TendsCAt.of_tendsto_jnorm
    · filter_upwards [tendsto_fst.eventually p, tendsto_snd.eventually (open_.mem_nhds hx),
        mm.eventually_contDiffAt le_rfl (by generalize J+5 = k; simp)] with _ p hx cd
        using (p _ hx).1.sub cd
    refine squeeze_zero' (.of_forall fun _ => jnorm_nonneg ..) ?_ (ht.tendsto.comp tendsto_fst)
    filter_upwards [tendsto_fst.eventually p, tendsto_snd.eventually (open_.mem_nhds hx)]
      with _ p hx using (p _ hx).2
  simpa only [Pi.zero_apply, Pi.sub_apply, zero_add, sub_add_cancel] using d.add mm

omit pal

@[expose] public def Allows (J n j : ℕ) (model : ℝ → Neck) (C τ : ℝ) : Prop :=
  ∀ c ∈ Curv, ∀ s ∈ Icc (0:ℝ) 1, ∀ μ, 0 < μ → ∀ g,
    ExactFit τ J (model c) C s μ g →
    (0.9 ≤ s → Pitch (m n) n (trial C c s) c s μ (0 : Message j) g) →
    SteadyMetric g →
    Setup g rim stop →
    (∀ r ∈ Icc rim 0.16 ∪ Icc 0.18 stop, Radial g r) →
    Deck J n s μ (trial C c s) g

/-- A fit tolerance sufficing for playback. It is chosen before
curvature, homotopy setting, or even positive strength scale. Despite
the positive tolerance, in the final homotopy range we also assume
exact prescribed angular jets at the two poles. -/
public theorem tolerance [Horn.API] (hn : 0 < n) (hj : z n ≤ j) (hh : j ≤ J)
    (hb : 1000 ≤ C)
    (pal : Palette γ H δ false model)
    (mellow : ∀ c ∈ Curv, Mellow n (model c)) :
    ∀ᶠ τ in 𝓝[>] 0, Allows J n j model C τ := by
  refine eventually_iff_near.mpr fun τ ht => ?_
  refine ev_forall.mpr fun c => ev_imp.mpr fun cur =>
    ev_forall.mpr fun s => ev_imp.mpr fun range =>
    ev_forall.mpr fun μ => ev_imp.mpr fun pos =>
    ev_forall.mpr fun g => ev_imp.mpr fun fit =>
    ev_imp.mpr fun pitch => ev_imp.mpr fun st =>
    ev_imp.mpr fun setup => ev_imp.mpr fun shoulders => ?_

  obtain ⟨c₀, cok, nc⟩ := isCompact_Icc.exists_near cur
  obtain ⟨s₀, sok, ns⟩ := isCompact_Icc.exists_near range
  have big : 0 < C := by linarith
  have root := Real.sqrt_pos.mpr (curv_pos cok)
  have nr := nc.map_nhds Real.continuous_sqrt.continuousAt
  let R : Hy ℝ := trial C c s
  let R₀ := trial C c₀ s₀
  have radius : Near (𝓝 R₀) R :=
    (Near.const _).sub ((((Near.const _).sub ns).div nr root.ne').div (.const _) big.ne')
  have r₀ := trial_mem hb cok sok
  have rr := radius.mem (Ioo_mem_nhds r₀.1 r₀.2)
  have v := pal.valid _ cok
  have i : Ideal (model c₀) C s₀ R₀ := by
    refine ⟨big, curv_pos v.c, ?_, v.flat rfl, v.tang⟩
    dsimp only [R₀]
    rw [Neck.u, pal.c, trial, sub_sub_cancel_left, neg_mul_neg, mul_div_cancel₀ _ big.ne']

  have exproxy : Ev (∃ f, Linked g f μ ∧ Proxy τ J (model c) C s f) := by
    filter_upwards [fit, pos, st, setup] using fun _ => proxy_of_fit
  obtain ⟨f, hf⟩ := ev_exists.mp exproxy
  have app : Approach (z n) (model c₀) C s₀ R₀ g f μ R := by
    refine ⟨i, (Ioo_subset_Ioo (by norm_num) (by norm_num)) r₀, radius, hf.left, fun x hx => ?_⟩
    exact (proxy_near pal nc cok ns ht.of_within hf.right hx).of_le (Nat.cast_le.mpr (by omega))

  have duet : Panel.Duet n s (baseline c s) (panel g μ R)
      s₀ (baseline c₀ s₀) (ideal (model c₀) C s₀ R₀) := by
    refine ⟨hn, ns, ((Near.const _).mul ((Near.const _).sub ns)).mul nr,
      range.mono (fun r => baseline_nonneg _ r), ?_, ?_, ?_, ?_⟩
    · exact rr.mono fun r => panel_canon _ _ (lt_trans (by norm_num) r.1)
    · exact fun x hx => approach_near app (rad_pos_iff.mp (hx.symm ▸ zero_lt_one))
    · intro e
      have high : Ev (0.9 ≤ s) := ns.mem (le_mem_nhds (by rw [e]; norm_num))
      filter_upwards [pitch, high, st, pos] with _ p hs st pos using tuned_panel st pos (p hs) hj
    · have pf := profile v (mellow _ cok) sok i
      rwa [pal.c] at pf
  exact duet.serve setup shoulders rr pos (hj.trans hh)

end production

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Bill
