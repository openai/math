module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphRadial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The radial support operator

Used e.g. in Ai, Aj, for strict barriers and for computing characteristic and
contact speeds. See also `Gauge` for affine height changes.

* `Jet` specifies a point (time and angle), radius, and slope (full differential
  in time and angle, represented as an ambient functional).
* `speed` is the support function for the causal velocities of time component one,
  evaluated on slope minus radial differential. Thus a causal path satisfies
  `dgap ≥ -speed * dt` with equality on the optimizer. The speed is smooth even
  at zero slope because the radial coefficient is fixed.
* `velocity` and `angular` are spacetime and angular optimizing velocities.
  `alpha` gives radial variation (the sign appropriate to height transport).

We consider only positive radii, and angles are normally unit vectors. In extending
functions of angle to a neighborhood, we normalize the direction (but not the slope).
The angle-velocity off sphere is that of the normalized angle.

The dependence on Lorentzian cone theory is isolated as the contract `SpeedAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace Graph
open RadGraph

abbrev Slope := ℝ × V 3 →L[ℝ] ℝ

abbrev Jet := (ℝ × V 3) × ℝ × Slope

end Graph

def RadGraph.jet (h : RadGraph) (q : ℝ × V 3) : Graph.Jet :=
  (q, h.r q, fderiv ℝ h.r q)

namespace Graph
open RadGraph

def place (q : ℝ × V 3) (r : ℝ) : V 4 :=
  tx q.1 (r • angle q.2)

/-- Angular projection derivative. -/
def turn (x : V 3) (r : ℝ) (v : V 4) : V 3 :=
  r⁻¹ • (sp v - (angle x ⬝ᵥ sp v) • angle x)

/-- Gap conormal, normalized by the radial direction. -/
def normal (x : V 3) (r : ℝ) (j : Slope) : V 4 :=
  fun i =>
    let e : V 4 := Pi.single i 1
    angle x ⬝ᵥ sp e - j (e 0, turn x r e)

/-- Adjusted conormal, oriented as covector of velocity (negative on
future timelike). s is to be the speed. -/
def cov (x : V 3) (r : ℝ) (j : Slope) (s : ℝ) : V 4 :=
  -normal x r j - s • Pi.single 0 1

def speedAt (m : Mat 4 4) (x : V 3) (r : ℝ) (j : Slope) : ℝ :=
  -minSpeed m (Pi.single 0 1) (normal x r j)

def velocityAt (m : Mat 4 4) (x : V 3) (r : ℝ) (j : Slope) : V 4 :=
  minVel m (Pi.single 0 1) (normal x r j)

section
variable (g : V 4 → Mat 4 4)

def speed (a : Jet) : ℝ :=
  speedAt (g (place a.1 a.2.1)) a.1.2 a.2.1 a.2.2

def velocity (a : Jet) : V 4 :=
  velocityAt (g (place a.1 a.2.1)) a.1.2 a.2.1 a.2.2

def angular (a : Jet) : V 3 :=
  turn a.1.2 a.2.1 (velocity g a)

def alpha (a : Jet) : ℝ :=
  -fderiv ℝ (speed g) a (0, 1, 0)

end

open scoped Matrix

/-- The optimal velocity and support inequality for the radial gap operator. -/
structure Optimal (m : Mat 4 4) (x : V 3) (r : ℝ) (j : Slope)
    (s : ℝ) (w : V 4) : Prop where
  le {v} (hv : (Cone.ofSlice m).causal v) : -s * v 0 ≤ normal x r j ⬝ᵥ v
  eq : normal x r j ⬝ᵥ w = -s
  nonneg {v} (hv : (Cone.ofSlice m).causal v) : 0 ≤ v 0
  time : w 0 = 1
  causal : (Cone.ofSlice m).causal w
  null : bil m w w = 0
  null_cov : bil m⁻¹ (cov x r j s) (cov x r j s) = 0
  pos : 0 < (m⁻¹ *ᵥ cov x r j s) 0
  raise : m⁻¹ *ᵥ cov x r j s = (m⁻¹ *ᵥ cov x r j s) 0 • w

class SpeedAPI : Prop where
  optimalAt {m : Mat 4 4} (hs : Sliced m) (x : V 3) {r : ℝ} (hr : 0 < r) (j : Slope) :
    Optimal m x r j (speedAt m x r j) (velocityAt m x r j)
  speedAt_cd {k : ℕ∞ω} (hk : k ≤ ∞) {m : Mat 4 4} (hs : Sliced m)
      {x : V 3} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (j : Slope) :
    ContDiffAt ℝ k (fun a => speedAt a.1 a.2.1 a.2.2.1 a.2.2.2) (m, x, r, j)
  velocityAt_cd {k : ℕ∞ω} (hk : k ≤ ∞) {m : Mat 4 4} (hs : Sliced m)
      {x : V 3} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) (j : Slope) :
    ContDiffAt ℝ k (fun a => velocityAt a.1 a.2.1 a.2.2.1 a.2.2.2) (m, x, r, j)

export SpeedAPI (optimalAt speedAt_cd velocityAt_cd)

/-! ### Polar charts -/

variable {q : ℝ × V 3} {r t : ℝ} {x : V 3} {p : V 4}

@[simp] lemma place_time (q : ℝ × V 3) (r : ℝ) : place q r 0 = q.1 := rfl

lemma sp_place (q : ℝ × V 3) (r : ℝ) : sp (place q r) = r • angle q.2 := sp_tx ..

lemma rad_place (q : ℝ × V 3) (hr : 0 < r) : rad (sp (place q r)) = r := by
  rw [sp_place, rad_smul, rad_angle, mul_one, abs_of_pos hr]

lemma angle_place (q : ℝ × V 3) (hr : 0 < r) : angle (sp (place q r)) = angle q.2 := by
  rw [sp_place, angle_smul hr, angle_angle]

lemma place_ne (q : ℝ × V 3) (hr : 0 < r) : sp (place q r) ≠ 0 :=
  rad_pos_iff.mp ((rad_place q hr).symm ▸ hr)

lemma base_place (hx : rad q.2 = 1) (hr : 0 < r) : base (place q r) = q := by
  rw [base, place_time, angle_place q hr, angle_eq hx]

lemma place_base (p : V 4) : place (base p) (rad (sp p)) = p := by
  simp only [place, base, angle_angle, rad_smul_angle, tx_sp]

lemma place_pt (h : RadGraph) (hx : rad q.2 = 1) : place q (h.r q) = h.pt q := by
  rw [place, angle_eq hx]
  rfl

lemma fderiv_rad_place (q : ℝ × V 3) (hr : 0 < r) (v : V 4) :
    fderiv ℝ (fun p => rad (sp p)) (place q r) v = angle q.2 ⬝ᵥ sp v := by
  have hne := place_ne q hr
  have hd := (differentiableAt_rad hne).hasFDerivAt.comp (f := sp) (place q r)
    (txCLE 3).symm.hasFDerivAt.snd
  rw [show (fun p => rad (sp p)) = rad ∘ sp from rfl, hd.fderiv]
  change fderiv ℝ rad (sp (place q r)) (sp v) = _
  rw [fderiv_rad hne, ← angle_eq_dir hne, angle_place q hr]

lemma fderiv_base_place (q : ℝ × V 3) (hr : 0 < r) (v : V 4) :
    fderiv ℝ base (place q r) v = (v 0, turn q.2 r v) := by
  have hne := place_ne q hr
  have hd := (contDiffAt_angle hne).differentiableAt one_ne_zero
  have h2 := hd.hasFDerivAt.comp (f := sp) (place q r) (txCLE 3).symm.hasFDerivAt.snd
  have h := (txCLE 3).symm.hasFDerivAt.fst.prodMk h2
  have he := h.fderiv
  change fderiv ℝ base _ = _ at he
  rw [he]
  change (v 0, fderiv ℝ angle (sp (place q r)) (sp v)) = _
  rw [fderiv_angle hne, angle_place q hr, rad_place q hr]
  rfl

lemma turn_tangent (x : V 3) (r : ℝ) (v : V 4) : angle x ⬝ᵥ turn x r v = 0 := by
  rw [turn, dotProduct_smul, dotProduct_sub, dotProduct_smul,
    ← rad_sq, rad_angle, one_pow, smul_eq_mul, smul_eq_mul, mul_one, sub_self, mul_zero]

lemma sp_turn (x : V 3) (hr : 0 < r) (v : V 4) :
    sp v = r • turn x r v + (angle x ⬝ᵥ sp v) • angle x := by
  rw [turn, smul_inv_smul₀ hr.ne', sub_add_cancel]

private lemma clm_dot (f : V 4 →L[ℝ] ℝ) (v : V 4) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ v = f v := by
  have hd : ∑ i, v i • (Pi.single i 1 : V 4) = v := by
    ext
    simp [Pi.single_apply]
  simpa only [dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm] using congrArg f hd

lemma normal_eq (q : ℝ × V 3) (hr : 0 < r) (j : Slope) (v : V 4) :
    normal q.2 r j ⬝ᵥ v =
      fderiv ℝ (fun p => rad (sp p)) (place q r) v - j (fderiv ℝ base (place q r) v) := by
  let f := fderiv ℝ (fun p => rad (sp p)) (place q r) - j.comp (fderiv ℝ base (place q r))
  have hn : normal q.2 r j = fun i => f (Pi.single i 1) := by
    funext i
    simp only [f, sub_apply, ContinuousLinearMap.comp_apply,
      fderiv_rad_place q hr, fderiv_base_place q hr]
    rfl
  rw [hn, clm_dot]
  rfl

lemma normal_dot (x : V 3) (hr : 0 < r) (j : Slope) (v : V 4) :
    normal x r j ⬝ᵥ v = angle x ⬝ᵥ sp v - j (v 0, turn x r v) := by
  exact (normal_eq (0, x) hr j v).trans (by
    rw [fderiv_rad_place _ hr, fderiv_base_place _ hr])

lemma normal_ray (x : V 3) (hr : 0 < r) (j : Slope) :
    normal x r j ⬝ᵥ tx 0 (angle x) = 1 := by
  rw [normal_dot _ hr, turn, tx_zero, sp_tx, ← rad_sq, rad_angle, one_pow,
    one_smul, sub_self, smul_zero]
  exact (congrArg (fun z => 1 - z) (map_zero j)).trans (sub_zero _)

lemma normal_gap {h : RadGraph} (hx : rad q.2 = 1) (hr : 0 < r)
    (hd : DifferentiableAt ℝ h.r q) (v : V 4) :
    normal q.2 r (fderiv ℝ h.r q) ⬝ᵥ v = fderiv ℝ h.gap (place q r) v := by
  have hn := place_ne q hr
  have hrad : DifferentiableAt ℝ (fun p => rad (sp p)) (place q r) :=
    (differentiableAt_rad hn).comp _ (txCLE 3).symm.differentiableAt.snd
  have hd' : HasFDerivAt h.r (fderiv ℝ h.r q) (base (place q r)) := by
    rw [base_place hx hr]
    exact hd.hasFDerivAt
  have hg := (hrad.hasFDerivAt.sub (hd'.comp _ ((cd_base hn).differentiableAt
    one_ne_zero).hasFDerivAt)).fderiv
  exact (normal_eq q hr _ v).trans (DFunLike.congr_fun hg v).symm

/-! ### Smoothness -/

variable {k : ℕ∞ω} {g : V 4 → Mat 4 4}

lemma place_cd (hx : q.2 ≠ 0) (r : ℝ) :
    ContDiffAt ℝ k (fun a => place a.1 a.2) (q, r) :=
  (txCLE 3).contDiff.contDiffAt.comp _ <|
    contDiffAt_fst.fst.prodMk <|
      contDiffAt_snd.smul ((contDiffAt_angle hx).comp (q, r) contDiffAt_fst.snd)

private lemma dot_cd : ContDiff ℝ k (fun a : V 3 × V 3 => a.1 ⬝ᵥ a.2) := by
  unfold dotProduct
  fun_prop

lemma turn_cd (hx : x ≠ 0) (hr : 0 < r) (v : V 4) :
    ContDiffAt ℝ k (fun a => turn a.1 a.2.1 a.2.2) (x, r, v) :=
  have hu : ContDiffAt ℝ k (fun a => angle a.1) (x, r, v) :=
    (contDiffAt_angle hx).comp (x, r, v) contDiffAt_fst
  have hw : ContDiffAt ℝ k (fun a => sp a.2.2) (x, r, v) :=
    (txCLE 3).symm.contDiff.contDiffAt.snd.comp _ contDiffAt_snd.snd
  let hd := dot_cd.contDiffAt.comp _ (hu.prodMk hw)
  (contDiffAt_snd.fst.inv hr.ne').smul (hw.sub (hd.smul hu))

lemma normal_cd (hx : x ≠ 0) (hr : 0 < r) (j : Slope) :
    ContDiffAt ℝ k (fun a => normal a.1 a.2.1 a.2.2) (x, r, j) := by
  apply contDiffAt_pi.mpr
  intro i
  let e : V 4 := Pi.single i 1
  have ht := (turn_cd (k := k) hx hr e).comp (x, r, j) (contDiffAt_fst.prodMk
    (contDiffAt_snd.fst.prodMk contDiffAt_const))
  have hu := (contDiffAt_angle (k := k) hx).comp (x, r, j) contDiffAt_fst
  have hd := dot_cd.contDiffAt.comp _ (hu.prodMk (contDiffAt_const (c := sp e)))
  exact hd.sub (contDiffAt_snd.snd.clm_apply ((contDiffAt_const (c := e 0)).prodMk ht))

private lemma input_cd (hx : q.2 ≠ 0) (hg : ContDiffAt ℝ k g (place q r)) (j : Slope) :
    ContDiffAt ℝ k (fun a => (g (place a.1 a.2.1), a.1.2, a.2)) (q, r, j) :=
  (hg.comp (q, r, j) ((place_cd hx r).comp (q, r, j)
    (contDiffAt_fst.prodMk contDiffAt_snd.fst))).prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd)

section
variable [SpeedAPI]

lemma speed_cd (hk : k ≤ ∞) (hx : q.2 ≠ 0) (hr : 0 < r)
    (hg : ContDiffAt ℝ k g (place q r)) (hs : Sliced (g (place q r))) (j : Slope) :
    ContDiffAt ℝ k (speed g) (q, r, j) := by
  have h := (speedAt_cd hk hs hx hr j).comp (q, r, j) (input_cd hx hg j)
  exact h

lemma velocity_cd (hk : k ≤ ∞) (hx : q.2 ≠ 0) (hr : 0 < r)
    (hg : ContDiffAt ℝ k g (place q r)) (hs : Sliced (g (place q r))) (j : Slope) :
    ContDiffAt ℝ k (velocity g) (q, r, j) := by
  have h := (velocityAt_cd hk hs hx hr j).comp (q, r, j) (input_cd hx hg j)
  exact h

lemma angular_cd (hk : k ≤ ∞) (hx : q.2 ≠ 0) (hr : 0 < r)
    (hg : ContDiffAt ℝ k g (place q r)) (hs : Sliced (g (place q r))) (j : Slope) :
    ContDiffAt ℝ k (angular g) (q, r, j) := by
  have h := (turn_cd hx hr (velocity g (q, r, j))).comp (q, r, j) (contDiffAt_fst.snd.prodMk <|
    contDiffAt_snd.fst.prodMk (velocity_cd hk hx hr hg hs j))
  exact h

lemma alpha_cd {k' : ℕ∞ω} (hk' : k' ≤ ∞) (hk : k + 1 ≤ k')
    (hx : q.2 ≠ 0) (hr : 0 < r) (hg : ContDiffAt ℝ k' g (place q r))
    (hs : Sliced (g (place q r))) (j : Slope) :
    ContDiffAt ℝ k (alpha g) (q, r, j) :=
  (((speed_cd hk' hx hr hg hs j).fderiv_right hk).clm_apply contDiffAt_const).neg

end

lemma jet_cd {h : RadGraph} {k' : ℕ∞ω} (hd : ContDiffAt ℝ k' h.r q) (hk : k + 1 ≤ k') :
    ContDiffAt ℝ k h.jet q :=
  contDiffAt_id.prodMk ((hd.of_le ((le_self_add).trans hk)).prodMk (hd.fderiv_right hk))

/-! ### Support and momentum derivative -/

lemma optimal [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r))) (j : Slope) :
    Optimal (g (place q r)) q.2 r j (speed g (q, r, j)) (velocity g (q, r, j)) :=
  optimalAt hs _ hr j

lemma angular_tangent (g : V 4 → Mat 4 4) (a : Jet) :
    angle a.1.2 ⬝ᵥ angular g a = 0 :=
  turn_tangent ..

lemma sp_velocity [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r))) (j : Slope) :
    sp (velocity g (q, r, j)) = r • angular g (q, r, j) +
      (j (1, angular g (q, r, j)) - speed g (q, r, j)) • angle q.2 := by
  have ho := optimal hr hs j
  have he := ho.eq
  rw [normal_dot _ hr, ho.time] at he
  rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_add_neg] at he
  rw [sp_turn q.2 hr, he]
  rfl

lemma speed_add_le [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r))) (j d : Slope) :
    speed g (q, r, j) + d (1, angular g (q, r, j)) ≤ speed g (q, r, j + d) := by
  have ho := optimal hr hs j
  have h₁ := ho.eq
  have h₂ := (optimal hr hs (j + d)).le ho.causal
  rw [normal_dot _ hr, ho.time] at h₁ h₂
  rw [mul_one, add_apply] at h₂
  unfold angular
  linarith only [h₁, h₂]

lemma speed_add [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r)))
    (j d : Slope) (c : ℝ) (hc : ∀ v, angle q.2 ⬝ᵥ v = 0 → d (1, v) = c) :
    speed g (q, r, j + d) = speed g (q, r, j) + c := by
  apply le_antisymm
  · have h := speed_add_le hr hs (j + d) (-d)
    rw [neg_apply, hc _ (angular_tangent g (q, r, j + d)), add_neg_cancel_right] at h
    exact sub_le_iff_le_add.mp h
  · rw [← hc _ (angular_tangent g (q, r, j))]
    exact speed_add_le hr hs j d

/-- Differential in radial and slope variables. -/
lemma fderiv_speed [SpeedAPI] (hr : 0 < r) (hs : Sliced (g (place q r)))
    {j : Slope} (hd : DifferentiableAt ℝ (speed g) (q, r, j)) (z : ℝ) (d : Slope) :
    fderiv ℝ (speed g) (q, r, j) (0, z, d) =
      d (1, angular g (q, r, j)) - alpha g (q, r, j) * z := by
  -- Freeze the maximizing velocity. It gives an affine function
  -- touching speed from below, in the slope variable.
  let a : Jet := (q, r, j)
  let w : Jet := (0, 0, d)
  let c := d (1, angular g a)
  have hj : HasDerivAt (fun s : ℝ => j + s • d) d 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add j)
  have hk : HasDerivAt (fun s => (q, r, j + s • d)) w (0 : ℝ) :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk hj)
  have hbase : HasFDerivAt (speed g) (fderiv ℝ (speed g) a) (q, r, j + (0 : ℝ) • d) := by
    rw [zero_smul, add_zero]
    exact hd.hasFDerivAt
  have hdiff : HasDerivAt (fun s : ℝ => speed g (q, r, j + s • d) - s * c)
      (fderiv ℝ (speed g) a w - c) 0 := by
    have h := (hbase.comp_hasDerivAt 0 hk).sub ((hasDerivAt_id' (0 : ℝ)).mul_const c)
    rw [one_mul] at h
    exact h
  have hmin : IsLocalMin (fun s : ℝ => speed g (q, r, j + s • d) - s * c) 0 := by
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [zero_smul, add_zero, zero_mul, sub_zero]
    exact le_sub_iff_add_le.mpr (speed_add_le hr hs j (s • d))
  have he := sub_eq_zero.mp (hmin.hasDerivAt_eq_zero hdiff)
  change fderiv ℝ (speed g) a (0, z, d) = c - alpha g a * z
  have hsplit : ((0, z, d) : Jet) = w + z • ((0, 1, 0) : Jet) := by
    simp [w]
  rw [hsplit, map_add, he, map_smul, smul_eq_mul, alpha, neg_mul, sub_neg_eq_add,
    mul_comm z]

/-! ### Consequences for fronts -/

section
variable [SpeedAPI] {h : RadGraph}

lemma optimal_jet (hx : rad q.2 = 1) (hr : 0 < h.r q) (hs : Sliced (g (h.pt q))) :
    Optimal (g (h.pt q)) q.2 (h.r q) (fderiv ℝ h.r q) (speed g (h.jet q))
      (velocity g (h.jet q)) := by
  rw [← place_pt h hx] at hs ⊢
  exact optimal hr hs _

lemma speed_le_iff (hx : rad q.2 = 1) (hr : 0 < h.r q) (hd : DifferentiableAt ℝ h.r q)
    (hs : Sliced (g (h.pt q))) {s : ℝ} :
    speed g (h.jet q) ≤ s ↔
      ∀ v, (Cone.ofSlice (g (h.pt q))).causal v → -s * v 0 ≤ fderiv ℝ h.gap (h.pt q) v := by
  have ho := optimal_jet hx hr hs
  have eq (v) := normal_gap hx hr hd v
  simp only [place_pt h hx] at eq
  constructor
  · intro hs' v hv
    rw [← eq]
    exact (mul_le_mul_of_nonneg_right (neg_le_neg hs') (ho.nonneg hv)).trans (ho.le hv)
  · intro h'
    have hw := h' _ ho.causal
    rwa [ho.time, mul_one, ← eq, ho.eq, neg_le_neg_iff] at hw

lemma outflow_iff {I : Set ℝ} (hr : h.Reg 1 I)
    (hs : ∀ q : ℝ × V 3, q.1 ∈ I → rad q.2 = 1 → Sliced (g (h.pt q))) :
    h.Outflow g I ↔ ∀ q : ℝ × V 3, q.1 ∈ I → rad q.2 = 1 → speed g (h.jet q) ≤ 0 := by
  have he (q : ℝ × V 3) (ht : q.1 ∈ I) (hx : rad q.2 = 1) :=
    speed_le_iff hx (hr.pos ht hx) ((hr.cd ht hx).differentiableAt one_ne_zero)
      (hs q ht hx) (s := 0)
  simp only [neg_zero, zero_mul] at he
  constructor
  · intro ho q ht hx
    exact (he q ht hx).mpr (fun _ hv => ho ht (hr.gap_pt ht hx) hv)
  · intro hc p ht hp
    have hx : rad (base p).2 = 1 := rad_angle _
    have hp' : h.pt (base p) = p := proj_eq hp
    have h' := (he _ ht hx).mp (hc _ ht hx)
    rw [hp'] at h'
    exact fun _ => h' _

end

lemma pt_tangent {h : RadGraph} (hd : DifferentiableAt ℝ h.r q) (v : ℝ × V 3) :
    fderiv ℝ h.pt q v = tx v.1 (h.r q • v.2 + fderiv ℝ h.r q v • q.2) := by
  have hid := hasFDerivAt_id (𝕜 := ℝ) q
  have hp := hid.fst.prodMk (hd.hasFDerivAt.smul hid.snd)
  have he := ((txCLE 3).hasFDerivAt.comp q hp).fderiv
  exact DFunLike.congr_fun he v

lemma lift_angular [SpeedAPI] {h : RadGraph} (hx : rad q.2 = 1) (hr : 0 < h.r q)
    (hd : DifferentiableAt ℝ h.r q) (hs : Sliced (g (h.pt q))) (hz : speed g (h.jet q) = 0) :
    fderiv ℝ h.pt q (1, angular g (h.jet q)) = velocity g (h.jet q) := by
  have ht := (optimal_jet hx hr hs).time
  rw [← place_pt h hx] at hs
  have he := sp_velocity hr hs (fderiv ℝ h.r q)
  change sp (velocity g (h.jet q)) = h.r q • angular g (h.jet q) +
    (fderiv ℝ h.r q (1, angular g (h.jet q)) - speed g (h.jet q)) • angle q.2 at he
  rw [hz, sub_zero, angle_eq hx] at he
  exact (pt_tangent hd _).trans <| (congrArg₂ tx ht he).symm.trans (tx_sp _)

/-! ### Time translation -/

lemma place_shift (P : ℝ) (q : ℝ × V 3) (r : ℝ) :
    place (q + (P, 0)) r = place q r + tx P 0 := by
  change tx (q.1 + P) (r • angle (q.2 + 0)) = _
  rw [add_zero]
  have e := (txCLE 3).map_add (q.1, r • angle q.2) (P, 0)
  rw [Prod.mk_add_mk, add_zero] at e
  exact e

lemma jet_shift {h h' : RadGraph} {P : ℝ} (he : ∀ q, h.r (q + (P, 0)) = h'.r q)
    (q : ℝ × V 3) :
    h.jet (q + (P, 0)) = h'.jet q + ((P, 0), 0, 0) := by
  rw [jet, he, ← fderiv_comp_add_right, funext he]
  simp only [jet, Prod.mk_add_mk, add_zero]

section
variable {P : ℝ} {g' : V 4 → Mat 4 4} (he : ∀ p, g (p + tx P 0) = g' p)
include he

lemma speed_shift (a : Jet) :
    speed g (a + ((P, 0), 0, 0)) = speed g' a := by
  simp only [speed, Prod.fst_add, Prod.snd_add, add_zero, place_shift, he]

lemma velocity_shift (a : Jet) :
    velocity g (a + ((P, 0), 0, 0)) = velocity g' a := by
  simp only [velocity, Prod.fst_add, Prod.snd_add, add_zero, place_shift, he]

lemma angular_shift (a : Jet) :
    angular g (a + ((P, 0), 0, 0)) = angular g' a := by
  simp only [angular, velocity_shift he, Prod.fst_add, Prod.snd_add, add_zero]

lemma alpha_shift (a : Jet) :
    alpha g (a + ((P, 0), 0, 0)) = alpha g' a := by
  rw [alpha, alpha, ← fderiv_comp_add_right, funext (speed_shift he)]

end

/-! ### Positive conformal factors -/

lemma inv_smul_mat {n : ℕ} (m : Mat n n) {c : ℝ} (hc : c ≠ 0) :
    (c • m)⁻¹ = c⁻¹ • m⁻¹ := by
  have h : (c • (1 : Mat n n))⁻¹ = c⁻¹ • 1 := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_assoc, one_mul, inv_smul_smul₀ hc]
  have hm : c • m = m * (c • 1) := by rw [mul_smul_comm, mul_one]
  rw [hm, Matrix.mul_inv_rev, h, smul_mul_assoc, one_mul]

private lemma scale_quad (a b d : ℝ) {c : ℝ} (hc : 0 < c) :
    (c*b + Real.sqrt ((c*b)^2 - (c*a)*(c*d))) / (c*a) = (b + Real.sqrt (b^2 - a*d)) / a := by
  have he : (c*b)^2 - (c*a)*(c*d) = c^2*(b^2 - a*d) := by ring
  rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc.le, ← mul_add,
    mul_div_mul_left _ _ hc.ne']

lemma minSpeed_smul {n : ℕ} (m : Mat n n) {c : ℝ} (hc : 0 < c) (t u : V n) :
    minSpeed (c • m) t u = minSpeed m t u := by
  have hb (v w : V n) : bil (c • m)⁻¹ v w = c⁻¹ * bil m⁻¹ v w := by
    rw [bil, inv_smul_mat _ hc.ne', Matrix.smul_mulVec, dotProduct_smul]
    rfl
  rw [minSpeed, hb, hb, hb]
  exact scale_quad _ _ _ (inv_pos.mpr hc)

lemma speedAt_smul (m : Mat 4 4) {c : ℝ} (hc : 0 < c) (x r j) :
    speedAt (c • m) x r j = speedAt m x r j := by
  rw [speedAt, minSpeed_smul _ hc]
  rfl

lemma speed_conformal {g' : V 4 → Mat 4 4}
    (he : ∀ p, ∃ c > (0 : ℝ), g' p = c • g p) : speed g' = speed g := by
  funext a
  obtain ⟨c, hc, hc'⟩ := he (place a.1 a.2.1)
  rw [speed, hc', speedAt_smul _ hc]
  rfl

/-! ### Angle normalization -/

lemma place_angle (t x r) : place (t, angle x) r = place (t, x) r := by
  simp only [place, angle_angle]

lemma turn_angle (x r v) : turn (angle x) r v = turn x r v := by
  simp only [turn, angle_angle]

lemma normal_angle (x r j) : normal (angle x) r j = normal x r j := by
  funext i
  simp only [normal, angle_angle, turn_angle]

variable (g)
lemma speed_angle (t x r j) :
    speed g ((t, angle x), r, j) = speed g ((t, x), r, j) := by
  simp only [speed, speedAt, place_angle, normal_angle]

lemma velocity_angle (t x r j) :
    velocity g ((t, angle x), r, j) = velocity g ((t, x), r, j) := by
  simp only [velocity, velocityAt, place_angle, normal_angle]

lemma angular_angle (t x r j) :
    angular g ((t, angle x), r, j) = angular g ((t, x), r, j) := by
  simp only [angular, velocity_angle, turn_angle]

end Graph

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
