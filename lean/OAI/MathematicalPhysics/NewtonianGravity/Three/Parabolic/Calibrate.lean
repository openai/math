module

public import OAI.MathematicalPhysics.NewtonianGravity.Triple.RemoteSystem
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Junction
import OAI.MathematicalPhysics.NewtonianGravity.FlowBasic
import OAI.MathematicalPhysics.NewtonianGravity.VF.Flow
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.NC
import OAI.MathematicalPhysics.NewtonianGravity.NC.At
import OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.ClockNC
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.PackingNC
import OAI.MathematicalPhysics.NewtonianGravity.Geographic.Full
import OAI.MathematicalPhysics.NewtonianGravity.NC.Angular
import OAI.MathematicalPhysics.NewtonianGravity.Kepler.Invariants
import OAI.MathematicalPhysics.NewtonianGravity.NC.Implicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.NewtonianGravity.CAt

@[expose] public section
noncomputable section
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox OAI.MathematicalPhysics.NewtonianGravity.FastCoord

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

open Triple Geographic Two

variable {d : ℕ}

/-- Undo velocity units. Thus go to the "remote" variables with σ = ε². -/
def slow (ε : ℝ) : Pt d →L[ℝ] Pt d :=
  .prodMap 1 (.prodMap (ε • (1 : V d →L[ℝ] V d)) 1)

/-- Undo both units. -/
def restore (ε : ℝ) : Pt d →L[ℝ] Pt d :=
  (shrink (ε ^ 2)⁻¹).comp (slow ε)

/-- Undo units on a reduced state. -/
def restorePort {Z : Type} (ε : ℝ) (x : Reduced Z) : Reduced Z :=
  (x.1, x.2.1 / ε ^ 2, ε * x.2.2)

/-- Scaled apocenter reconstruction. -/
def snapshot (j ε : ℝ) (x : Port d) (ρ : ℝ) : Pt d :=
  let D := reduced 0 j x.1
  ((x.2.1 • D.1.1, ρ • D.2.1),
   (x.2.2 • D.1.1 + (ε / x.2.1) • D.1.2, ρ⁻¹ • D.2.2))

theorem slow_apply (ε : ℝ) (x : Pt d) :
    slow ε x = (x.1, ε • x.2.1, x.2.2) := rfl

theorem restore_apply (ε : ℝ) (x : Pt d) :
    restore ε x = (((ε ^ 2)⁻¹ • x.1.1, x.1.2), ε • x.2.1, x.2.2) := rfl

theorem shrink_restore {ε : ℝ} (hε : ε ≠ 0) (x : Pt d) :
    shrink (ε ^ 2) (restore ε x) = slow ε x :=
  Prod.ext (Prod.ext (smul_inv_smul₀ (pow_ne_zero _ hε) _) rfl) rfl

theorem snapshot_one (j : ℝ) (x : Port d) (ρ : ℝ) :
    snapshot j 1 x ρ = EpochCut.trial j x ρ := by
  unfold snapshot
  rw [one_div]
  rfl

private theorem vel {r ε : ℝ} : ε * (ε / r) = (r / ε ^ 2)⁻¹ := by
  rw [inv_div, ← mul_div_assoc, sq]

theorem restore_snapshot (j ε : ℝ) (x : Port d) (ρ : ℝ) :
    restore ε (snapshot j ε x ρ) = EpochCut.trial j (restorePort ε x) ρ := by
  dsimp only [restore_apply, snapshot, EpochCut.trial, apoState, restorePort]
  rw [smul_smul, mul_comm _ x.2.1, ← div_eq_mul_inv,
    smul_add, smul_smul, smul_smul, vel]

private theorem vel' (b : Bool) (ε v : ℝ) :
    ε * orient b v = orient b (v * ε) := by
  rw [mul_comm]; cases b
  · exact neg_mul _ _
  · rfl

theorem restorePort_toReduced {Z : Type} (κ c : ℝ) (b : Bool) (ε : ℝ) (y : Knot Z) :
    restorePort ε (toReduced κ c b 1 y) = toReduced κ c b ε y := by
  dsimp only [restorePort, toReduced]
  rw [one_pow, div_one, mul_one, vel']

open Two.EpochCut
open scoped RealInnerProductSpace

private theorem attitude (θ : ℝ) (n : V d) (J J' : Biv d) :
    attFrame (readAtt θ n J) = attFrame (readAtt θ n J') := by
  match d with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | _ + 4 => rfl

private theorem rotate_second (A : V d →L[ℝ] V d) {x y : Rays d} (h : x.2 = y.2) :
    (rotate A x).2 = (rotate A y).2 :=
  congrArg (A.prodMap A) h

private theorem read_center (θ : ℝ) {x y : Pt d} (h : unitDir x.1.1 = unitDir y.1.1)
    (h' : innerRay x = innerRay y) :
    (read θ x).1 = (read θ y).1 := by
  dsimp only [EpochCut.read, fullInv]
  rw [show (rays x).1.1 = (rays y).1.1 from h,
    attitude _ _ _ (totalJ (rays y))]
  exact congrArg stereoInv (rotate_second _ h')

variable {ε θ : ℝ} {z : Pt d}

theorem restore_readable (hε : ε ≠ 0) (hz : Readable θ z) :
    Readable θ (restore ε z) := by
  have hp := inv_pos_of_pos (sq_pos_of_ne_zero hε)
  rw [restore_apply]
  exact ⟨by rw [map_smul, real_inner_smul_right]; exact mul_pos hp hz.outer,
    hz.inner,
    by rw [unitDir_smul hp]; exact hz.stereo⟩

theorem restore_lon (hε : ε ≠ 0) (z : Pt d) :
    readLon θ (restore ε z) = readLon θ z :=
  congrArg (longitude θ) (unitDir_smul (inv_pos_of_pos (sq_pos_of_ne_zero hε)) _)

theorem restore_read (hε : ε ≠ 0) (z : Pt d) :
    read θ (restore ε z) = restorePort ε (read θ z) := by
  have hp := inv_pos_of_pos (sq_pos_of_ne_zero hε)
  rw [restore_apply]
  apply Prod.ext
  · exact read_center _ (unitDir_smul hp _) rfl
  · dsimp only [restorePort, EpochCut.read, outerRad, radial]
    rw [norm_smul, Real.norm_of_nonneg hp.le, unitDir_smul hp, real_inner_smul_right,
      mul_comm _ ‖z.1.1‖, ← div_eq_mul_inv]

private theorem radial_mk {n w : V d} {r : ℝ} (hr : 0 < r) (h : IsRay (n, w))
    (v a : ℝ) :
    radial (r • n) (v • n + a • w) = (r, v) := by
  have hn : ‖n‖ = 1 := h.1
  have hw : ⟪n, w⟫ = 0 := h.2
  rw [radial, norm_smul, Real.norm_of_nonneg hr.le, hn, mul_one,
    unitDir_smul hr, unitDir_eq_self hn,
    inner_add_right, real_inner_smul_right, real_inner_smul_right, hw, mul_zero,
    real_inner_self_eq_norm_mul_norm, hn, one_mul, mul_one, add_zero]

theorem snapshot_read {x : Port d} {j : ℝ} (ρ : ℝ) (hr : 0 < x.2.1)
    (hd : IsRay (reduced 0 j x.1).1) :
    read θ (snapshot j ε x ρ) = read θ (EpochCut.trial j x ρ) :=
  Prod.ext (read_center _ rfl rfl)
    ((radial_mk hr hd _ _).trans (radial_mk hr hd _ _).symm)

theorem snapshot_readable {x : Port d} {j ρ : ℝ} (h : Readable θ (EpochCut.trial j x ρ)) :
    Readable θ (snapshot j ε x ρ) :=
  ⟨h.outer, h.inner, h.stereo⟩

/-! ### The radial motion of a snapshot

The outer pair satisfies an exact Kepler equation as we translate the clock,
in the purely radial case (ε = 0, the limit at infinity). We include the case
of zero speed parameter δ: then we need not assume ε = 0 and the motion is
constant.
-/

variable {Z : Type} {κ T δ : ℝ}

/-- Translate the clock of a knot. -/
def advance (y : Knot Z) (t : ℝ) : Knot Z := (y.1 + t, y.2)

theorem advance_zero (y : Knot Z) : advance y 0 = y :=
  Prod.ext (add_zero _) rfl

/-- Outer pair in `snapshot` at the given knot. -/
def flyer (κ c j : ℝ) (b : Bool) (ε : ℝ) (y : Knot (Center d)) : V d × V d :=
  outer d <| snapshot j ε (toReduced κ c b 1 y) 0

private theorem flyer_eq (κ c j : ℝ) (b : Bool) (ε : ℝ) (y : Knot (Center d)) :
    flyer κ c j b ε y =
    let x := radius κ c y.1 y.2.2
    let v := orient b (velocity c y.1 y.2.2)
    let n := (reduced 0 j y.2.1).1
    (x • n.1, v • n.1 + (ε / x) • n.2) := by
  simp only [flyer, toReduced, one_pow, div_one, mul_one]
  rfl

/-- Clock speed at the indicated step rate δ. -/
def drift (b : Bool) (δ T : ℝ) := orient b (δ / T)

theorem drift_period (b : Bool) (δ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    drift b δ T * orient b T = δ := by
  cases b
  · exact (neg_mul_neg _ _).trans (div_mul_cancel₀ _ hT)
  · exact div_mul_cancel₀ _ hT

theorem drift_zero (b : Bool) (T : ℝ) : drift b 0 T = 0 := by
  cases b <;> simp only [drift, orient, zero_div, Bool.false_eq_true, ↓reduceIte, neg_zero]

private theorem speed_radius (b : Bool) (δ v : ℝ) (hk : κ ≠ 0) (hT : T ≠ 0) :
    (κ / (κ / T) * v) * drift b δ T = δ * orient b v := by
  have h : (κ / (κ / T) * v) * (δ / T) = δ * v := by field_simp
  cases b
  · change _ * -(δ / T) = δ * -v
    rw [mul_neg, mul_neg, h]
  · exact h

private theorem speed_velocity (b : Bool) (δ z : ℝ) (hk : κ ≠ 0) (hT : T ≠ 0) :
    orient b (-(z ^ 2) / (κ / T) * drift b δ T) = δ * (-κ / (κ / z) ^ 2) := by
  have h : -(z ^ 2) / (κ / T) * (δ / T) = δ * (-κ / (κ / z) ^ 2) := by
    rw [div_pow, div_div_eq_mul_div]
    field_simp
  cases b
  · change -(_ * -(δ / T)) = _
    rw [mul_neg, neg_neg, h]
  · exact h

private theorem radial_force {x : ℝ} (hx : 0 < x) {n : V d} (hn : ‖n‖ = 1) :
    Kepler.force κ (x • n) = (-κ / x ^ 2) • n := by
  rw [Kepler.force, norm_smul, hn, mul_one, Real.norm_of_nonneg hx.le,
    smul_smul, pow_succ, div_mul_eq_div_div, div_mul_cancel₀ _ hx.ne']

private theorem radial_deriv {b : Bool} {s t e : ℝ} {n : V d}
    (hk : 0 < κ) (hT : 0 < T) (hn : ‖n‖ = 1)
    (h : Regular (κ / T) (t + drift b δ T * s) e) :
    let r (s : ℝ) := radius κ (κ / T) (t + drift b δ T * s) e
    let v (s : ℝ) := orient b (velocity (κ / T) (t + drift b δ T * s) e)
    HasDerivAt (fun s => (r s • n, v s • n))
      (δ • (v s • n), δ • Kepler.force κ (r s • n)) s := by
  have harg : HasDerivAt (fun s => t + drift b δ T * s) (drift b δ T) s := by
    have hh := ((hasDerivAt_id' s).const_mul (drift b δ T)).const_add t
    rwa [mul_one] at hh
  have hor (b : Bool) {f : ℝ → ℝ} {v : ℝ} (hf : HasDerivAt f v s) :
      HasDerivAt (fun x => orient b (f x)) (orient b v) s := by
    cases b
    · exact HasDerivAt.neg hf
    · exact hf
  have rh := (h.hasDerivAt_radius κ).comp s harg
  rw [speed_radius _ _ _ hk.ne' hT.ne'] at rh
  have vh := hor b (h.hasDerivAt_velocity.comp s harg)
  rw [speed_velocity _ _ _ hk.ne' hT.ne'] at vh
  intro r v
  rw [radial_force (h.radius_pos hk) hn, smul_smul, smul_smul]
  exact (rh.smul_const n).prodMk (vh.smul_const n)

theorem hasDerivAt_flyer {j : ℝ} {b : Bool} {s : ℝ} {y : Knot (Center d)}
    (hk : 0 < κ) (hT : 0 < T) (hn : ‖(reduced 0 j y.2.1).1.1‖ = 1)
    (h : Regular (κ / T) (y.1 + drift b δ T * s) y.2.2)
    (h0 : ε = 0 ∨ δ = 0) :
    let f (s : ℝ) := flyer κ (κ / T) j b ε (advance y (drift b δ T * s))
    HasDerivAt f (δ • (f s).2, δ • Kepler.force κ (f s).1) s := by
  rcases h0 with rfl | rfl
  · simp only [flyer_eq, advance, zero_div, zero_smul, add_zero]
    exact radial_deriv hk hT hn h
  · simp only [drift_zero, zero_mul, zero_smul]
    exact hasDerivAt_const _ _

theorem flyer_ne_zero {c j : ℝ} {y : Knot (Center d)} (hk : 0 < κ)
    (hn : ‖(reduced 0 j y.2.1).1.1‖ = 1) (h : Regular c y.1 y.2.2)
    (b : Bool) (ε : ℝ) :
    (flyer κ c j b ε y).1 ≠ 0 := by
  have hp := h.radius_pos hk
  rw [flyer_eq]
  exact smul_ne_zero hp.ne' (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Lens

open Triple Filter Set Topology NC

/-! ### Zoomed dynamics

For dynamics in our block units, a useful trick is to **separate**
the rate δ of the outer motion from ε. On the physical diagonal
δ = ε³ and ε ≠ 0 we have the true equations. On each axis we have pure Kepler
motion for both pairs (outer pair stationary if δ = 0). This lets
us factor δε out of the per-step errors; we get the required
fourth-power accuracy with no long Taylor expansion in the equations
of motion.

To make exact solutions transparent we define the fields also past
spurious collision loci when δ = 0 (cross-force exactly zero).
Joint analyticity assertions only concern the common open domain.
-/

variable {d : ℕ}

/-- Common domain. `Spot`: a regular view in these units. -/
def Spot (m : M) (ε : ℝ) (x : Pt d) : Prop :=
  m.Pos ∧ x.1.1 ≠ 0 ∧ x.1.2 ≠ 0 ∧ x.1 ∈ Split.B.outerDom m (ε ^ 2)

def domain (m : M) (ε δ : ℝ) : Set (Pt d) :=
  {x | m.Pos ∧ x.1.1 ≠ 0 ∧ x.1.2 ≠ 0 ∧ (δ = 0 ∨ x.1 ∈ Split.B.outerDom m (ε ^ 2))}

/-- Zoomed field. -/
def vec (m : M) (ε δ : ℝ) (x : Pt d) : Pt d :=
  ((δ • x.2.1, x.2.2),
    δ • (Split.B.outerGrad m (ε ^ 2) x.1).1,
    Kepler.force (Split.B.k m) x.1.2 + (δ * ε ^ 3) • (Split.B.outerRemGrad m (ε ^ 2) x.1).2)

variable {m : M} {ε δ : ℝ} {x : Pt d}

/-- On the axes. -/
theorem pure_mem (hm : m.Pos) (hx : x.1.1 ≠ 0) (hy : x.1.2 ≠ 0)
    (h : ε = 0 ∨ δ = 0) : x ∈ domain m ε δ := by
  refine ⟨hm, hx, hy, ?_⟩
  rcases h with rfl | rfl
  · right; rw [zero_pow two_ne_zero, Split.mem_outerDom_zero _ hm]; exact hx
  · exact .inl rfl

theorem pure_vec (hm : m.Pos) (hx : x.1.1 ≠ 0) (h : ε = 0 ∨ δ = 0) :
    vec m ε δ x =
      ((δ • x.2.1, x.2.2),
        δ • Kepler.force (Split.B.kappa m) x.1.1,
        Kepler.force (Split.B.k m) x.1.2) := by
  rcases h with rfl | rfl
  · rw [vec, zero_pow two_ne_zero, Split.B.outerGrad_zero hm hx,
      zero_pow (by decide : 3 ≠ 0), mul_zero, zero_smul, add_zero]
  · rw [vec, zero_mul, zero_smul, zero_smul, zero_smul, zero_smul, add_zero]

theorem spot_zero (hm : m.Pos) (hx : x.1.1 ≠ 0) (hy : x.1.2 ≠ 0) :
    Spot m 0 x := by
  refine ⟨hm, hx, hy, ?_⟩
  rwa [zero_pow two_ne_zero, Split.mem_outerDom_zero _ hm]

theorem Spot.mem (h : Spot m ε x) (δ : ℝ) : x ∈ domain m ε δ :=
  ⟨h.1, h.2.1, h.2.2.1, .inr h.2.2.2⟩

theorem Spot.eventually (h : Spot m ε x) :
    ∀ᶠ z in 𝓝 (m, ε, x), Spot z.1 z.2.1 z.2.2 := by
  let h0 : ContinuousAt
      (fun z : M × ℝ × Pt d => (z.1, z.2.1 ^ 2, z.2.2.1)) (m, ε, x) :=
    continuousAt_fst.prodMk ((continuousAt_snd.fst.pow 2).prodMk continuousAt_snd.snd.fst)
  have h1 : ContinuousAt (fun z : M × ℝ × Pt d => z.2.2.1) (m, ε, x) :=
    continuousAt_snd.snd.fst
  filter_upwards [h0 ((Split.B.isOpen_outerDom_joint d).mem_nhds ⟨h.1, h.2.2.2⟩),
      h1.fst.eventually_ne h.2.1, h1.snd.eventually_ne h.2.2.1]
    with z hz hx hy
  exact ⟨hz.1, hx, hy, hz.2⟩

private theorem domain_open (m : M) (ε δ : ℝ) :
    IsOpen (domain (d := d) m ε δ) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hm, hx, hy, rfl | h⟩
  · filter_upwards [continuousAt_fst.fst.eventually_ne hx,
        continuousAt_fst.snd.eventually_ne hy] with y hy₁ hy₂
    exact ⟨hm, hy₁, hy₂, .inl rfl⟩
  · have hs : Spot m ε x := ⟨hm, hx, hy, h⟩
    filter_upwards [(continuousAt_const.prodMk (continuousAt_const.prodMk
        continuousAt_id)).eventually hs.eventually] with y hy₁
    exact hy₁.mem _

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E] {u : E}

private theorem vec_nc {m : E → M} {ε δ : E → ℝ} {x : E → Pt d}
    (hm : NCAt m u) (hε : NCAt ε u) (hδ : NCAt δ u) (hx : NCAt x u)
    (h : Spot (m u) (ε u) (x u)) :
    NCAt (fun u => vec (m u) (ε u) (δ u) (x u)) u := by
  have a := hm.pair ((hε.pow 2).pair hx.fst)
  have b := a.andThen (Split.B.ncAt_outerGrad h.1 h.2.2.2)
  have g := a.andThen (Split.B.ncAt_outerRemGrad h.1 h.2.1 h.2.2.2)
  have k := (Split.B.ncAt_k h.1).comp hm
  exact ((hδ.smul hx.snd.fst).pair hx.snd.snd).pair
    ((hδ.smul b.fst).pair
      ((Kepler.ncAt_force k hx.fst.snd h.2.2.1).add
        ((hδ.mul (hε.pow 3)).smul g.snd)))

private theorem vec_zero (m : M) (ε : ℝ) (x : Pt d) :
    vec m ε 0 x = ((0, x.2.2), 0, Kepler.force (Split.B.k m) x.1.2) := by
  simp only [vec, zero_smul, zero_mul, add_zero]

private theorem vec_analytic (h : Spot m ε x) :
    AnalyticAt ℝ (vec m ε δ) x := by
  have g : NCAt (fun z : M × ℝ × ℝ × Pt d => vec z.1 z.2.1 z.2.2.1 z.2.2.2) (m, ε, δ, x) :=
    vec_nc (by nc) (by nc) (by nc) (by nc) h
  exact AnalyticAt.comp (f := fun x => (m, ε, δ, x)) g.analyticAt
    (analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod analyticAt_id)))

/-- Dynamics in block units, extending to zero scale. -/
def vf (m : M) (ε δ : ℝ) : VF (Pt d) where
  dom := domain m ε δ
  vec := vec m ε δ
  isOpen := by exact domain_open m ε δ
  contDiff := by
    rintro x ⟨hm, hx, hy, rfl | h⟩
    · rw [show vec m ε 0 = vec m 0 0 from funext fun y => by rw [vec_zero, vec_zero]]
      exact (vec_analytic (spot_zero hm hx hy)).contDiffAt.contDiffWithinAt
    · exact (vec_analytic ⟨hm, hx, hy, h⟩).contDiffAt.contDiffWithinAt

private abbrev Fam (p : M × ℝ × ℝ) : VF (Pt d) := vf p.1 p.2.1 p.2.2

private theorem flow_zero_nc {t : ℝ} (ht : t ∈ (vf m 0 0).times x) :
    (∀ᶠ z in 𝓝 ((m, 0, 0), t, x), z.2.1 ∈ (Fam z.1).times z.2.2) ∧
    NCAt (fun z : (M × ℝ × ℝ) × ℝ × Pt d => (Fam z.1).flow z.2.1 z.2.2)
      ((m, 0, 0), t, x) := by
  let X := Fam (m, 0, 0) (d := d)
  have spot (s : ℝ) (hs : s ∈ uIcc 0 t) : Spot m 0 (X.flow s x) := by
    rcases X.flow_mem (X.uIcc_subset_times ht hs) with ⟨hm, hx, hy, -⟩
    exact spot_zero hm hx hy
  refine VF.ncAt_flow_param Fam ht ?_ ?_
  · intro s hs
    have hu : ContinuousAt
        (fun z : (M × ℝ × ℝ) × Pt d => (z.1.1, z.1.2.1, z.2))
        ((m, 0, 0), X.flow s x) :=
      continuousAt_fst.fst.prodMk (continuousAt_fst.snd.fst.prodMk continuousAt_snd)
    exact (hu.eventually (spot s hs).eventually).mono fun z hz => hz.mem _
  · intro s hs
    exact vec_nc (by nc) (by nc) (by nc) (by nc) (spot s hs)

theorem nc_flow {m : E → M} {ε δ t : E → ℝ} {x : E → Pt d}
    (hm : NCAt m u) (hε : NCAt ε u) (hδ : NCAt δ u)
    (ht : NCAt t u) (hx : NCAt x u)
    (he : ε u = 0) (hd : δ u = 0)
    (h : t u ∈ (vf (m u) (ε u) (δ u)).times (x u)) :
    (∀ᶠ u in 𝓝 u, t u ∈ (vf (m u) (ε u) (δ u)).times (x u)) ∧
    NCAt (fun u => (vf (m u) (ε u) (δ u)).flow (t u) (x u)) u := by
  rw [he, hd] at h
  have hpair := (hm.pair (hε.pair hδ)).pair (ht.pair hx)
  rcases flow_zero_nc h with ⟨h1, h2⟩
  rw [← show (ε u, δ u) = (0, 0) from Prod.ext he hd] at h1 h2
  exact ⟨hpair.continuousAt.eventually h1, hpair.andThen h2⟩

/-! #### Energy and apocenter tests -/

open scoped RealInnerProductSpace

def energy (m : M) (ε : ℝ) (x : Pt d) : ℝ :=
  Kepler.energy (Split.B.k m) x.1.2 x.2.2 +
    ‖ε • x.2.1‖ ^ 2 / 2 - ε ^ 2 * Split.B.outerU m (ε ^ 2) x.1

/-- Derivative of half the squared binary radius. -/
def signal (x : Pt d) : ℝ :=
  ⟪x.1.2, x.2.2⟫

/-- Derivative of `signal` along solutions. -/
def slope (m : M) (ε δ : ℝ) (x : Pt d) : ℝ :=
  ‖x.2.2‖ ^ 2 + ⟪x.1.2, (vec m ε δ x).2.2⟫

theorem energy_zero (m : M) (x : Pt d) :
    energy m 0 x = Kepler.energy (Split.B.k m) x.1.2 x.2.2 := by
  rw [energy, zero_smul, norm_zero, zero_pow two_ne_zero,
    zero_div, zero_mul, add_zero, sub_zero]

theorem slope_zero (m : M) (x : Pt d) :
    slope m 0 0 x = ‖x.2.2‖ ^ 2 - Split.B.k m / ‖x.1.2‖ := by
  rw [slope, vec_zero]
  have h (a r : ℝ) : a / r ^ 3 * r ^ 2 = a / r := by
    by_cases hr : r = 0
    · rw [hr, zero_pow two_ne_zero, mul_zero, div_zero]
    rw [pow_succ', div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero _ hr)]
  rw [Kepler.force, real_inner_smul_right, real_inner_self_eq_norm_sq, h, neg_div]
  rfl

theorem nc_energy {m : E → M} {ε : E → ℝ} {x : E → Pt d}
    (hm : NCAt m u) (hε : NCAt ε u) (hx : NCAt x u)
    (h : Spot (m u) (ε u) (x u)) :
    NCAt (fun u => energy (m u) (ε u) (x u)) u := by
  have k := hm.andThen (Split.B.ncAt_k h.1)
  have en := Kepler.ncAt_energy k hx.fst.snd hx.snd.snd h.2.2.1
  have pot := (hm.pair ((hε.pow 2).pair hx.fst)).andThen
    (Split.B.ncAt_outerU h.1 h.2.2.2)
  exact (en.add ((hε.smul hx.snd.fst).norm_sq.div (by nc) two_ne_zero)).sub
    ((hε.pow 2).mul pot)

theorem nc_signal {x : E → Pt d} (hx : NCAt x u) : NCAt (fun u => signal (x u)) u :=
  hx.fst.snd.inner hx.snd.snd

theorem nc_slope {m : E → M} {ε δ : E → ℝ} {x : E → Pt d}
    (hm : NCAt m u) (hε : NCAt ε u) (hδ : NCAt δ u) (hx : NCAt x u)
    (h : Spot (m u) (ε u) (x u)) :
    NCAt (fun u => slope (m u) (ε u) (δ u) (x u)) u :=
  hx.snd.snd.norm_sq.add (hx.fst.snd.inner (vec_nc hm hε hδ hx h).snd.snd)

theorem pair_deriv {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ → X × Y} {v : X × Y} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun s => (f s).1) v.1 t ∧ HasDerivAt (fun s => (f s).2) v.2 t :=
  ⟨(ContinuousLinearMap.fst ℝ X Y).hasFDerivAt.comp_hasDerivAt _ h,
   (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt.comp_hasDerivAt _ h⟩

theorem deriv_signal {t : ℝ} (ht : t ∈ (vf m ε δ).times x) :
    HasDerivAt (fun s => signal ((vf m ε δ).flow s x))
      (slope m ε δ ((vf m ε δ).flow t x)) t := by
  have h := (vf m ε δ).hasDerivAt_flow ht
  rw [slope, ← real_inner_self_eq_norm_sq, add_comm]
  exact (pair_deriv (pair_deriv h).1).2.inner ℝ (pair_deriv (pair_deriv h).2).2

/-! #### True dynamics

On the physical diagonal, the `slow` map intertwines with remote dynamics,
even at ε = 0. In particular an ordinary solution gives a regularized
passage there.
-/

private theorem spot_diag (h : x ∈ domain m ε (ε ^ 3)) : Spot m ε x := by
  rcases h with ⟨hm, hx, hy, h0 | h⟩
  · have : ε = 0 := by_contra fun hn => pow_ne_zero _ hn h0
    exact this ▸ spot_zero hm hx hy
  · exact ⟨hm, hx, hy, h⟩

theorem Spot.remote (h : Spot m ε x) :
    slow ε x ∈ (Split.B.remote m (ε ^ 2) d).ordinary := by
  rw [Split.remote_ordinary]
  exact ⟨h.2.2.2, h.2.2.1⟩

private theorem accel_inner (h : Spot m ε x) :
    ε ^ 2 • (Split.B.outerGrad m (ε ^ 2) x.1).2 =
      (ε ^ 3 * ε ^ 3) • (Split.B.outerRemGrad m (ε ^ 2) x.1).2 := by
  rw [Split.B.outerGrad_expansion h.1 h.2.1 h.2.2.2]
  dsimp only [Prod.snd_add, Prod.smul_snd]
  rw [zero_add, smul_smul, ← pow_mul, ← pow_add, ← pow_add]

theorem Spot.remote_vec (h : Spot m ε x) :
    (Split.B.remote m (ε ^ 2) d).vec (slow ε x) =
      slow ε (vec m ε (ε ^ 3) x) := by
  rw [Split.B.remote_vec h.1 h.remote]
  dsimp only [slow_apply, vec]
  rw [accel_inner h, smul_smul, ← pow_succ, smul_smul ε, ← pow_succ', ← pow_mul]

theorem remote_pass {t : ℝ} (ht : t ∈ (vf m ε (ε ^ 3)).times x) :
    (Split.B.remote m (ε ^ 2) d).PassOrd (slow ε x)
      (slow ε ((vf m ε (ε ^ 3)).flow t x)) t := by
  let X := vf (d := d) m ε (ε ^ 3)
  have v := Split.B.remote_valid (X.mem_dom ht).1 (ε ^ 2) d
  have spots (s) (hs : s ∈ uIcc 0 t) : Spot m ε (X.flow s x) :=
    spot_diag (X.flow_mem (X.uIcc_subset_times ht hs))
  have p := v.passOrd_of_deriv (I := uIcc 0 t) ordConnected_uIcc
    (g := fun s => slow ε (X.flow s x))
    (fun s hs => (spots s hs).remote)
    (fun s hs => by
      rw [(spots s hs).remote_vec]
      exact ((slow ε).hasFDerivAt.comp_hasDerivAt _
        (X.hasDerivAt_flow (X.uIcc_subset_times ht hs))).hasDerivWithinAt)
    left_mem_uIcc right_mem_uIcc
  rwa [X.flow_zero, sub_zero] at p

theorem remote_energy (m : M) (ε : ℝ) (x : Pt d) :
    (Split.B.remote m (ε ^ 2) d).H (slow ε x) = energy m ε x := by
  rw [Split.remote_H]
  dsimp only [energy, slow_apply, K, Kepler.energy]
  rw [add_div, sub_right_comm, add_sub_assoc, add_comm _ (_ - _)]

theorem H_restore (hm : m.Pos) (hε : ε ≠ 0) (x : Pt d) :
    Split.B.H m (restore ε x) = energy m ε x :=
  (Split.B.H_unshrink hm (sq_pos_of_ne_zero hε) _).trans (remote_energy _ _ _)

theorem Spot.apo_restore (h : Spot m ε x) (hε : ε ≠ 0)
    (hs : signal x = 0) (hl : slope m ε (ε ^ 3) x < 0) :
    Split.B.IsApo m (restore ε x) := by
  have he := sq_pos_of_ne_zero hε
  rw [restore, ContinuousLinearMap.comp_apply]
  refine ⟨(Split.B.unshrink_mem_dom h.1 he).2 h.remote, hs, ?_⟩
  have acc (z : Pt d) : Split.B.accel m z.1 = (Split.B.vec m z).2 := rfl
  rw [real_inner_self_eq_norm_sq, acc, Split.B.vec_unshrink h.1 he h.remote, h.remote_vec]
  exact hl

theorem pass_restore (hε : ε ≠ 0)
    {t : ℝ} (ht : t ∈ (vf m ε (ε ^ 3)).times x) :
    Split.B.Pass m t (restore ε x) (restore ε ((vf m ε (ε ^ 3)).flow t x)) :=
  Split.B.pass_unshrink ((vf m ε (ε ^ 3)).mem_dom ht).1
    (sq_pos_of_ne_zero hε) (remote_pass ht)

theorem spot_flow {t : ℝ} (ht : t ∈ (vf m ε (ε ^ 3)).times x) :
    Spot m ε ((vf m ε (ε ^ 3)).flow t x) :=
  spot_diag ((vf m ε (ε ^ 3)).flow_mem ht)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Lens

/-!
## Launch calibration

We calibrate the binary radius at launch by the energy equation, on a common
epoch cut. The scaled equation is analytic even at zero scale, with strictly
positive derivative at the limiting binary apocenter. This supplies both
an analytic starting state in zoomed variables and the physical bracket
test required by the epoch cut.

The results are local at **every knot on the model band** (`profile`).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Lens

open Triple Two Final NC Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ}

def k (p : Param) : ℝ := Split.B.k p.mass
def κ (p : Param) : ℝ := Split.B.kappa p.mass
def period (p : Param) : ℝ := Kepler.period (k p) (-1 / 2)
def rate (p : Param) : ℝ := κ p / period p

theorem half_neg : (-1 / 2 : ℝ) < 0 := by norm_num

variable {p : Param}

theorem k_pos (h : p.Valid) : 0 < k p := Split.B.k_pos h.2
theorem κ_pos (h : p.Valid) : 0 < κ p := Split.B.kappa_pos h.2
theorem period_pos (h : p.Valid) : 0 < period p := Kepler.period_pos (k_pos h) half_neg
theorem rate_pos (h : p.Valid) : 0 < rate p := div_pos (κ_pos h) (period_pos h)

theorem nc_mass : NCAt Param.mass p := Param.ncAt_mass _

theorem nc_k (h : p.Valid) : NCAt k p := nc_mass.andThen (Split.B.ncAt_k h.2)
theorem nc_κ (h : p.Valid) : NCAt κ p := nc_mass.andThen (Split.B.ncAt_kappa h.2)
theorem nc_period (h : p.Valid) : NCAt period p :=
  Kepler.ncAt_period (nc_k h) (by nc) (k_pos h).ne' half_neg

theorem nc_rate (h : p.Valid) : NCAt rate p :=
  (nc_κ h).div (nc_period h) (period_pos h).ne'

/-! ### Regular inputs and snapshots -/

/-- Parameters (total spin, mass parameters), scale ε and knot. -/
abbrev Arg (d : ℕ) := Param × ℝ × Knot (Center d)

/-- Regular inputs (no condition on ε). -/
structure Clear (a : Arg d) : Prop where
  valid : a.1.Valid
  area : |Center.area d a.2.2.2.1| < a.1.1
  regular : Regular (rate a.1) a.2.2.1 a.2.2.2.2

/-- Port represented by the knot, still in block units. -/
def localPort (b : Bool) (a : Arg d) :=
  toReduced (κ a.1) (rate a.1) b 1 a.2.2

/-- Same data on physical epoch cut. -/
def loc (b : Bool) (a : Arg d) : Loc d :=
  packed a.1 (toReduced (κ a.1) (rate a.1) b a.2.1 a.2.2)

def snap (b : Bool) (a : Arg d) (r : ℝ) :=
  snapshot a.1.1 a.2.1 (localPort b a) r

variable {a : Arg d} {r : ℝ}

theorem snap_eq (b : Bool) (a : Arg d) (r : ℝ) :
    snap b a r =
      let n := ray a.1 a.2.2.2.1
      let x := localPort b a
      ((x.2.1 • n.1.1, r • n.2.1),
        x.2.2 • n.1.1 + (a.2.1 / x.2.1) • n.1.2, r⁻¹ • n.2.2) := by
  simp only [snap, snapshot, ray, localPort, toReduced]

namespace Clear

theorem eventually (h : Clear a) : ∀ᶠ x in 𝓝 a, Clear x := by
  have ae : NCAt (fun a : Arg d => Center.area d a.2.2.2.1) a := by nc
  have g : ContinuousAt
      (fun a : Arg d => (rate a.1, a.2.2.1, a.2.2.2.2)) a :=
    ((nc_rate h.valid).continuousAt.comp continuousAt_fst).prodMk
      (continuousAt_snd.snd.fst.prodMk continuousAt_snd.snd.snd.snd)
  filter_upwards [
      continuousAt_fst (Param.isOpen_valid.mem_nhds h.valid),
      ae.continuousAt.abs.eventually_lt continuousAt_fst.fst h.area,
      g.eventually h.regular.eventually] with z hz hx hy
  exact ⟨hz, hx, hy⟩

theorem xpos (h : Clear a) (b : Bool) : 0 < (localPort b a).2.1 :=
  div_pos (h.regular.radius_pos (κ_pos h.valid)) (pow_pos zero_lt_one _)

theorem adm (h : Clear a) (b : Bool) : EpochCut.Admissible a.1.1 (localPort b a) :=
  ⟨h.xpos b, h.area⟩

private theorem reducedOK (h : Clear a) : Geographic.ReducedOK a.1.1 a.2.2.2.1 :=
  fun _ => h.area.trans_le (le_abs_self _)

theorem nc_port (h : Clear a) (b : Bool) : NCAt (localPort b) a := by
  have h1 : NCAt Prod.fst a := by nc
  have h2 : NCAt (fun a : Arg d => ((1 : ℝ), a.2.2)) a := by nc
  exact ((h1.andThen (nc_κ h.valid)).pair ((h1.andThen (nc_rate h.valid)).pair h2)).andThen
    (h.regular.ncAt_toReduced _ b zero_lt_one)

theorem rays (hd : d = 2 ∨ d = 3) (h : Clear a) :
    Geographic.IsRays (ray a.1 a.2.2.2.1) :=
  (Geographic.geoOK_reduced hd h.reducedOK 0).1

theorem nc_ray (h : Clear a) :
    NCAt (fun a : Arg d => ray a.1 a.2.2.2.1) a :=
  NCAt.Geographic_reduced (by nc) (by nc) (by nc) h.reducedOK

theorem nc_snap (h : Clear a) (b : Bool) (hr : 0 < r) :
    NCAt (fun a => snap b a.1 a.2) (a, r) := by
  have h1 : NCAt Prod.fst (a, r) := by nc
  have x := h1.andThen (h.nc_port b)
  have n := h1.andThen h.nc_ray
  have R : NCAt Prod.snd (a, r) := by nc
  simp only [snap_eq]
  exact ((x.snd.fst.smul n.fst.fst).pair (R.smul n.snd.fst)).pair
    (((x.snd.snd.smul n.fst.fst).add
      ((h1.snd.fst.div x.snd.fst (h.xpos b).ne').smul n.fst.snd)).pair
      ((R.inv hr.ne').smul n.snd.snd))

variable (hd : d = 2 ∨ d = 3)
include hd

theorem inner_norm (h : Clear a) (b : Bool) (hr : 0 < r) :
    ‖(snap b a r).1.2‖ = r := by
  rw [snap_eq]
  change ‖r • (ray a.1 a.2.2.2.1).2.1‖ = _
  rw [norm_smul, (h.rays hd).2.1, Real.norm_of_nonneg hr.le, mul_one]

theorem signal_zero (h : Clear a) (b : Bool) (r : ℝ) :
    signal (snap b a r) = 0 := by
  let n := ray a.1 a.2.2.2.1
  rw [snap_eq]
  change ⟪r • n.2.1, r⁻¹ • n.2.2⟫ = _
  rw [real_inner_smul_left, real_inner_smul_right, (h.rays hd).2.2, mul_zero, mul_zero]

theorem spot (h : Clear a) (b : Bool) (hr : 0 < r) (h0 : a.2.1 = 0) :
    Spot a.1.mass a.2.1 (snap b a r) := by
  rw [h0]
  exact spot_zero h.valid.2
    (by rw [snap_eq]; exact (smul_ne_zero (h.xpos b).ne'
      (norm_ne_zero_iff.mp ((h.rays hd).1.1.symm ▸ one_ne_zero))))
    (norm_ne_zero_iff.mp ((h.inner_norm hd b hr).symm ▸ hr.ne'))

theorem read_snap (epoch : EpochCut.API d) (h : Clear a)
    (b : Bool) (hr : 0 < r) :
    EpochCut.Readable 0 (snap b a r) ∧
    EpochCut.readLon 0 (snap b a r) = 0 ∧
    EpochCut.read 0 (snap b a r) = localPort b a := by
  have ht := epoch.trial (h.adm b) hr
  exact ⟨snapshot_readable ht.readable, ht.lon,
    (snapshot_read _ (h.xpos b) (h.rays hd).1).trans ht.read_eq⟩

end Clear

/-! ### Selecting a bracket at ε = 0

At this limit all the relevant radial tests are scalar. -/

/-- Energy offset from -1/2 in the Kepler limit. -/
def cost (k L r : ℝ) := (L ^ 2 / 2) * r⁻¹ ^ 2 - k * r⁻¹ + 1 / 2

/-- Apocentric slope in the Kepler limit (derivative of the signal). -/
def test (k L r : ℝ) := (L ^ 2 * r⁻¹ - k) * r⁻¹

private theorem cost_deriv (k L : ℝ) (hr : r ≠ 0) :
    HasDerivAt (cost k L) (-(test k L r) * r⁻¹) r := by
  have h := (hasDerivAt_id' r).inv hr
  have g := (((h.pow 2).const_mul (L ^ 2 / 2)).sub (h.const_mul k)).add_const (1 / 2)
  refine (show -(test k L r) * r⁻¹ = _ from ?_) ▸ g
  unfold test
  dsimp only [Pi.inv_apply]
  ring

private theorem test_cont (k L : ℝ) (hr : r ≠ 0) : ContinuousAt (test k L) r :=
  ((continuousAt_const.mul (continuousAt_id.inv₀ hr)).sub continuousAt_const).mul
    (continuousAt_id.inv₀ hr)

private theorem scalar_solution {k L : ℝ} (hk : 0 < k)
    (hg : 0 < Real.sqrt (1 + 2 * (-1 / 2) * L ^ 2 / k ^ 2)) :
    let γ := Real.sqrt (1 + 2 * (-1 / 2) * L ^ 2 / k ^ 2)
    let r := k * (1 + γ) / (-2 * (-1 / 2))
    0 < r ∧ cost k L r = 0 ∧ test k L r < 0 := by
  intro γ
  rw [show (-2 : ℝ) * (-1 / 2) = 1 by norm_num, div_one]
  intro r
  have hr : 0 < r := mul_pos hk (add_pos one_pos hg)
  have hs : γ ^ 2 = 1 + 2 * (-1 / 2) * L ^ 2 / k ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp hg).le
  field_simp at hs
  have h : L ^ 2 = r * (k * (1 - γ)) := by
    dsimp only [r]
    linear_combination hs
  have hh : L ^ 2 * r⁻¹ = k * (1 - γ) := by rw [h, mul_comm r, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
  refine ⟨hr, ?_, ?_⟩
  · unfold cost
    field_simp
    rw [h]
    dsimp only [r]
    ring
  · rw [test, hh, mul_sub, mul_one, sub_right_comm, sub_self, zero_sub]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos hk hg)) (inv_pos.mpr hr)

private theorem scalar_bracket {k L r : ℝ} (hr : 0 < r)
    (he : cost k L r = 0) (hs : test k L r < 0) :
    ∃ lo hi, 0 < lo ∧ r ∈ Set.Ioo lo hi ∧ cost k L lo < 0 ∧
      0 < cost k L hi ∧ ∀ t ∈ Set.Icc lo hi, test k L t < 0 := by
  have hn : ∀ᶠ t in 𝓝 r, 0 < t ∧ test k L t < 0 :=
    (eventually_gt_nhds hr).and ((test_cont _ _ hr.ne').eventually (eventually_lt_nhds hs))
  rcases Metric.nhds_basis_closedBall.mem_iff.mp hn with ⟨ε, hp, h⟩
  rw [Real.closedBall_eq_Icc] at h
  have mono : StrictMonoOn (cost k L) (Set.Icc (r - ε) (r + ε)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun t ht => (cost_deriv _ _ (h ht).1.ne').continuousAt.continuousWithinAt) ?_
    intro t ht
    rcases h (interior_subset ht) with ⟨ht0, hst⟩
    rw [(cost_deriv _ _ ht0.ne').deriv]
    exact mul_pos (neg_pos.mpr hst) (inv_pos.mpr ht0)

  have hl := sub_lt_self r hp
  have hh := lt_add_of_pos_right r hp
  have hr' : r ∈ Set.Icc (r - ε) (r + ε) := ⟨hl.le, hh.le⟩
  have hlo := Set.left_mem_Icc.mpr (hl.trans hh).le
  have hhi := Set.right_mem_Icc.mpr (hl.trans hh).le
  exact ⟨_, _, (h hlo).1, ⟨hl, hh⟩, (mono hlo hr' hl).trans_eq he,
    he ▸ mono hr' hhi hh, fun _ ht => (h ht).2⟩

/-- Base choices. Further constructions use the cut bracket
and the limiting apocenter for local solves (never as NC oracles). -/
structure Rig (d : ℕ) where
  p : Param
  z : Center d
  cut : EpochCut

namespace Rig

variable (D : Rig d)

/-- Base input. -/
def Base (a : Arg d) : Prop :=
  a.1 = D.p ∧ a.2.1 = 0 ∧ a.2.2 ∈ profile (rate D.p) D.z

def L := ‖(ray D.p D.z).2.2‖

def ap := apo D.p D.z

def loss (b : Bool) (x : Arg d × ℝ) :=
  energy x.1.1.mass x.1.2.1 (snap b x.1 x.2) + 1 / 2

/-- Calibrated radius. -/
def cal (b : Bool) (a : Arg d) :=
  rootNear (fun r => loss b (a, r)) D.ap

def launch (b : Bool) (a : Arg d) :=
  snap b a (D.cal b a)

/-- Valid bracket. -/
structure Valid : Prop where
  dim : d = 2 ∨ d = 3
  profile : Profile D.p D.z
  split : D.cut.split = .B
  lo_pos : 0 < D.cut.lo
  mem : D.ap ∈ Set.Ioo D.cut.lo D.cut.hi
  at_ap : cost (k D.p) D.L D.ap = 0
  left : cost (k D.p) D.L D.cut.lo < 0
  right : 0 < cost (k D.p) D.L D.cut.hi
  slope : ∀ r ∈ Set.Icc D.cut.lo D.cut.hi, test (k D.p) D.L r < 0

theorem exists_valid {z : Center d} (hd : d = 2 ∨ d = 3)
    (h : Profile p z) : ∃ c, (Rig.mk p z c).Valid := by
  have hs := scalar_solution (k_pos h.valid) h.ecc
  rcases scalar_bracket hs.1 hs.2.1 hs.2.2 with ⟨lo, hi, hpos, hmem, hl, hr, ht⟩
  refine ⟨⟨.B, lo, hi⟩, hd, h, rfl, hpos, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [ap, apo, Kepler.apo, Kepler.gamma, L]
  · exact hmem
  · exact hs.2.1
  · exact hl
  · exact hr
  · exact ht

/-- At and near the root. -/
structure LaunchOK (D : Rig d) (b : Bool) (a : Arg d) : Prop where
  clear : Clear a
  pos : 0 < D.cal b a
  mem : D.cal b a ∈ Set.Ioo D.cut.lo D.cut.hi
  energy : Lens.energy a.1.mass a.2.1 (D.launch b a) = -1 / 2
  spot : Spot a.1.mass a.2.1 (D.launch b a)

variable {D}

namespace Base

theorem par (ha : D.Base a) : a.1 = D.p := ha.1
theorem zero (ha : D.Base a) : a.2.1 = 0 := ha.2.1
theorem z (ha : D.Base a) : a.2.2.2.1 = D.z := ha.2.2.2.1

end Base

namespace Valid

variable (h : D.Valid)
include h

theorem pos : 0 < D.ap := h.lo_pos.trans h.mem.1
theorem params : D.p.Valid := h.profile.valid

theorem clear (ha : D.Base a) : Clear a :=
  ⟨ha.par.symm ▸ h.params,
    by rw [ha.par, ha.z]; exact h.profile.area,
    by rw [ha.par]; exact Regular.of_profile (rate_pos h.params) ha.2.2⟩

omit h in
private theorem speed (ha : D.Base a) (b : Bool) (hr : 0 < r) :
    ‖(snap b a r).2.2‖ = r⁻¹ * D.L := by
  rw [snap_eq]
  change ‖r⁻¹ • (ray a.1 a.2.2.2.1).2.2‖ = _
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, ha.par, ha.z]
  rfl

private theorem loss_eq (ha : D.Base a) (b : Bool) (hr : 0 < r) :
    loss b (a, r) = cost (k D.p) D.L r := by
  dsimp only [loss]
  rw [ha.zero, ha.par, energy_zero, Kepler.energy,
    (h.clear ha).inner_norm h.dim b hr, speed ha b hr]
  unfold cost k
  ring

private theorem test_eq (ha : D.Base a) (b : Bool) (hr : 0 < r) :
    Lens.slope a.1.mass a.2.1 (a.2.1 ^ 3) (snap b a r) = test (k D.p) D.L r := by
  rw [ha.zero, zero_pow (by decide : 3 ≠ 0), ha.par, slope_zero,
    (h.clear ha).inner_norm h.dim b hr, speed ha b hr]
  unfold test k
  ring

private theorem nc_loss (ha : D.Base a) (b : Bool) (hr : 0 < r) :
    NCAt (loss b) (a, r) := by
  have hc := h.clear ha
  have hp : NCAt Prod.fst (a, r) := by nc
  have hm : NCAt (fun x : Arg d × ℝ => x.1.1.mass) (a, r) :=
    hp.fst.andThen nc_mass
  unfold loss
  exact (nc_energy hm hp.snd.fst (hc.nc_snap b hr)
    (hc.spot h.dim b hr ha.zero)).add (by nc)

private theorem calibrate (ha : D.Base a) (b : Bool) :
    D.cal b a = D.ap ∧ NCAt (D.cal b) a ∧
    ∀ᶠ x in 𝓝 a, loss b (x, D.cal b x) = 0 := by
  have hd : (fderiv ℝ (fun r => loss b (a, r)) D.ap).IsInvertible := by
    apply fderiv_isInvertible_real
    have heq : (fun r => loss b (a, r)) =ᶠ[𝓝 D.ap] cost (k D.p) D.L :=
      (eventually_gt_nhds h.pos).mono fun _ hr => h.loss_eq ha b hr
    have hn := h.slope _ (Set.Ioo_subset_Icc_self h.mem)
    rw [heq.deriv_eq, (cost_deriv _ _ h.pos.ne').deriv]
    exact (mul_pos (neg_pos.mpr hn) (inv_pos.mpr h.pos)).ne'
  have ho := (h.nc_loss ha b h.pos).implicit_near
    ((h.loss_eq ha b h.pos).trans h.at_ap) hd tendsto_const_nhds
  exact ⟨ho.1, ho.2.1, ho.2.2.1⟩

theorem cal_eq (ha : D.Base a) (b : Bool) :
    D.cal b a = D.ap := (h.calibrate ha b).1

theorem nc_launch (ha : D.Base a) (b : Bool) : NCAt (D.launch b) a := by
  have hp : 0 < D.cal b a := (h.cal_eq ha b).symm ▸ h.pos
  have hx : NCAt (fun a => (a, D.cal b a)) a :=
    NCAt.pair (by nc) (h.calibrate ha b).2.1
  exact hx.andThen ((h.clear ha).nc_snap b hp)

theorem eventually_launch (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, D.LaunchOK b x := by
  have hc := h.clear ha
  rcases h.calibrate ha b with ⟨hr, hn, he⟩
  have hmem : D.cal b a ∈ Set.Ioo D.cut.lo D.cut.hi := hr.symm ▸ h.mem
  have hs : Spot a.1.mass a.2.1 (D.launch b a) :=
    hc.spot h.dim b (h.lo_pos.trans hmem.1) ha.zero
  have g : ContinuousAt (fun a => (a.1.mass, a.2.1, D.launch b a)) a :=
    (nc_mass.continuousAt.comp continuousAt_fst).prodMk
      (continuousAt_snd.fst.prodMk (h.nc_launch ha b).continuousAt)
  filter_upwards [hc.eventually,
    hn.continuousAt (isOpen_Ioo.mem_nhds hmem), he,
    g.eventually hs.eventually] with x hc hm he hs
  refine ⟨hc, h.lo_pos.trans hm.1, hm, ?_, hs⟩
  rw [neg_div]
  exact eq_neg_of_add_eq_zero_left he

theorem launch_ok (ha : D.Base a) (b : Bool) :
    D.LaunchOK b a :=
  (h.eventually_launch ha b).self_of_nhds

theorem slope_neg (ha : D.Base a) (b : Bool) :
    Lens.slope a.1.mass a.2.1 0 (D.launch b a) < 0 := by
  have hl := h.launch_ok ha b
  have he : a.2.1 ^ 3 = 0 := by rw [ha.zero]; exact zero_pow (by decide)
  rw [← he, launch, h.test_eq ha b hl.pos, he]
  exact h.slope _ (Set.Ioo_subset_Icc_self hl.mem)

/-! ### Physical bracket portability -/

private theorem eventually_bracket (ha : D.Base a) (b : Bool) :
    ∀ᶠ a in 𝓝 a, ∀ r ∈ Set.Icc D.cut.lo D.cut.hi,
      Spot a.1.mass a.2.1 (snap b a r) ∧
      Lens.slope a.1.mass a.2.1 (a.2.1 ^ 3) (snap b a r) < 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  have hp := h.lo_pos.trans_le hr.1
  have hs := (h.clear ha).spot h.dim b hp ha.zero
  have ua : NCAt Prod.fst (a, r) := by nc
  have um := ua.fst.andThen nc_mass
  have ue := ua.snd.fst
  have us := (h.clear ha).nc_snap b hp
  have v := (nc_slope um ue (ue.pow 3) us hs).continuousAt
  have vn := (h.test_eq ha b hp).trans_lt (h.slope r hr)
  exact ((um.pair (ue.pair us)).continuousAt.eventually hs.eventually).and
    (v.eventually (eventually_lt_nhds vn))

private theorem eventually_signs (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 a, loss b (x, D.cut.lo) < 0 ∧ 0 < loss b (x, D.cut.hi) := by
  have l := h.lo_pos
  have r := h.pos.trans h.mem.2
  refine Eventually.and ?_ ?_
  · exact (continuousAt_id.prodMk continuousAt_const).eventually
      ((h.nc_loss ha b l).continuousAt.eventually
        (eventually_lt_nhds ((h.loss_eq ha b l).trans_lt h.left)))
  · exact (continuousAt_id.prodMk continuousAt_const).eventually
      ((h.nc_loss ha b r).continuousAt.eventually
        (eventually_gt_nhds (h.right.trans_eq (h.loss_eq ha b r).symm)))

open EpochCut

omit h in
theorem vars_eq (hd : d = 2 ∨ d = 3) (b : Bool) (a : Arg d) :
    vars (-1 / 2, loc b a) =
      (a.1.mass, -1 / 2, a.1.1, restorePort a.2.1 (localPort b a)) := by
  dsimp only [vars, loc, packed]
  rw [pcRead_write hd, localPort, restorePort_toReduced]

private theorem raw_eq (b : Bool) (a : Arg d) (r : ℝ) :
    raw (vars (-1 / 2, loc b a)) r = restore a.2.1 (snap b a r) := by
  rw [vars_eq h.dim, snap, restore_snapshot]
  rfl

private theorem energy_eq (b : Bool) (hc : Clear a) (he : a.2.1 ≠ 0) (r : ℝ) :
    D.cut.energy (vars (-1 / 2, loc b a)) r =
      Lens.energy a.1.mass a.2.1 (snap b a r) := by
  rw [EpochCut.energy, h.split, h.raw_eq]
  exact H_restore hc.valid.2 he _

theorem eventually_at (ha : D.Base a) (b : Bool) :
    ∀ᶠ a in 𝓝 a, a.2.1 ≠ 0 → D.cut.At (loc b a) := by
  filter_upwards [(h.clear ha).eventually, h.eventually_bracket ha b,
    h.eventually_signs ha b] with x hc ht hs
  intro he
  refine ⟨hc.valid.2, ?_, h.lo_pos, h.mem.1.trans h.mem.2, ?_, ?_, ?_⟩
  · rw [vars_eq h.dim]
    exact ⟨div_pos (hc.xpos b) (sq_pos_of_ne_zero he), hc.area⟩
  · intro r hr
    rw [h.raw_eq, h.split]
    exact (ht r hr).1.apo_restore he (hc.signal_zero h.dim b r) (ht r hr).2
  · rw [h.energy_eq b hc he, neg_div]
    change _ < -(1 / 2 : ℝ)
    rw [← zero_sub, lt_sub_iff_add_lt]
    exact hs.1
  · rw [h.energy_eq b hc he, neg_div]
    change -(1 / 2 : ℝ) < _
    rw [← zero_sub, sub_lt_iff_lt_add]
    exact hs.2

theorem eventually_restore (epoch : EpochCut.API d) (ha : D.Base a) (b : Bool) :
    ∀ᶠ a in 𝓝 a, a.2.1 ≠ 0 →
      D.cut.pt (-1 / 2, loc b a) = restore a.2.1 (D.launch b a) := by
  filter_upwards [h.eventually_at ha b, h.eventually_launch ha b] with x hc hz
  intro he
  have u := epoch.regular (hc he)
  have w := (h.energy_eq b hz.clear he _).trans hz.energy
  rw [pt, decode, u.unique ⟨hz.mem, w⟩, h.raw_eq]
  rfl

end Valid

/-! ### Axis calculation

On either axis, the motion from launch is explicit up to the
signed inner period. Its final state is exactly the same snapshot
with the clock advanced. -/

def innerEnergy (p : Param) (x : Pt d) :=
  Kepler.energy (k p) x.1.2 x.2.2

def cycle (D : Rig d) (b : Bool) (a : Arg d) :=
  Kepler.period (k a.1) (innerEnergy a.1 (D.launch b a))

def signed (D : Rig d) (b : Bool) (a : Arg d) := orient b (D.cycle b a)

/-- Clock translation. -/
def shift (a : Arg d) (δ : ℝ) : Arg d :=
  (a.1, a.2.1, advance a.2.2 δ)

theorem shift_zero (a : Arg d) : shift a 0 = a := by
  rw [shift, advance_zero]

variable {b : Bool}

theorem LaunchOK.innerEnergy (h : D.LaunchOK b a) (he : a.2.1 = 0) :
    innerEnergy a.1 (D.launch b a) = -1 / 2 := by
  rw [← h.energy, he, energy_zero]; rfl

theorem LaunchOK.cycle (h : D.LaunchOK b a) (he : a.2.1 = 0) :
    D.cycle b a = period a.1 := by rw [Rig.cycle, h.innerEnergy he]; rfl

structure AxisReady (D : Rig d) (b : Bool) (a : Arg d) : Prop where
  ok : D.LaunchOK b a
  bound : innerEnergy a.1 (D.launch b a) < 0
  nonzero : (D.launch b a).2.2 ≠ 0

namespace Valid

variable (h : D.Valid)
include h

private theorem nc_inner (ha : D.Base a) (b : Bool) :
    NCAt (fun a => innerEnergy a.1 (D.launch b a)) a := by
  have hp : NCAt Prod.fst a := by nc
  have hx := h.nc_launch ha b
  exact Kepler.ncAt_energy (hp.andThen (nc_k (h.clear ha).valid)) hx.fst.snd hx.snd.snd
    (h.launch_ok ha b).spot.2.2.1

private theorem axis_ready (ha : D.Base a) (b : Bool) :
    D.AxisReady b a := by
  have hl := h.launch_ok ha b
  refine ⟨hl, (hl.innerEnergy ha.zero).trans_lt half_neg, norm_ne_zero_iff.mp ?_⟩
  rw [launch, speed ha b hl.pos, L, ray, Geographic.norm_reduced_snd_snd h.dim,
    ← Geographic.norm_stereo_snd h.dim]
  exact (mul_pos (inv_pos.mpr hl.pos) h.profile.spin).ne'

private theorem eventually_axis_ready (ha : D.Base a) (b : Bool) :
    ∀ᶠ a in 𝓝 a, D.AxisReady b a := by
  have hv := h.axis_ready ha b
  filter_upwards [h.eventually_launch ha b,
      (h.nc_inner ha b).continuousAt.eventually (eventually_lt_nhds hv.bound),
      (h.nc_launch ha b).continuousAt.snd.snd.eventually_ne hv.nonzero]
    with a hc hb hn
  exact ⟨hc, hb, hn⟩

theorem continuousAt_signed (ha : D.Base a) (b : Bool) :
    ContinuousAt (D.signed b) a := by
  have hp : NCAt Prod.fst a := by nc
  have hv := (h.clear ha).valid
  have nc : NCAt (D.cycle b) a :=
    Kepler.ncAt_period (hp.andThen (nc_k hv)) (h.nc_inner ha b)
      (k_pos hv).ne' (h.axis_ready ha b).bound
  cases b
  · exact nc.continuousAt.neg
  · exact nc.continuousAt

theorem signed_eq (ha : D.Base a) (b : Bool) :
    D.signed b a = orient b (period D.p) := by
  rw [signed, (h.launch_ok ha b).cycle ha.zero, ha.par]

end Valid

/-! We will move on the axes with small δ, so the shifted clocks stay clear. -/

open Set

theorem continuous_shift :
    Continuous (Function.uncurry (shift (d := d))) :=
  continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk
    ((continuous_fst.snd.snd.fst.add continuous_snd).prodMk continuous_fst.snd.snd.snd))

private theorem shift_interval (hc : Clear a) :
    ∀ᶠ x in 𝓝 (a, (0 : ℝ)), ∀ t ∈ uIcc 0 x.2, Clear (shift x.1 t) := by
  have h : ∀ᶠ x in 𝓝 (a, (0 : ℝ)), Clear (shift x.1 x.2) :=
    continuous_shift.continuousAt.eventually
      (by simpa only [Function.uncurry, shift_zero] using hc.eventually)
  rw [nhds_prod_eq] at h ⊢
  obtain ⟨s, hs, u, hu, hsu⟩ := mem_prod_iff.mp h
  rcases mem_nhds_iff_exists_Ioo_subset.mp hu with ⟨l, r, h0, hi⟩
  refine mem_of_superset (prod_mem_prod hs (isOpen_Ioo.mem_nhds h0)) ?_
  rintro ⟨y, z⟩ ⟨hy, hz⟩ t ht
  exact @hsu (y, t) ⟨hy, hi (ordConnected_Ioo.uIcc_subset h0 hz ht)⟩

private def weave (f g : V d × V d) : Pt d :=
  ((f.1, g.1), (f.2, g.2))

private theorem weave_deriv {f g : ℝ → V d × V d} {u v} {t : ℝ}
    (hf : HasDerivAt f u t) (hg : HasDerivAt g v t) :
    HasDerivAt (fun s => weave (f s) (g s)) (weave u v) t :=
  ((pair_deriv hf).1.prodMk (pair_deriv hg).1).prodMk
    ((pair_deriv hf).2.prodMk (pair_deriv hg).2)

private theorem solves {f g : ℝ → V d × V d} {t δ : ℝ}
    (hm : a.1.Valid) (hu : a.2.1 = 0 ∨ δ = 0)
    (hx : ∀ s ∈ uIcc 0 t, (f s).1 ≠ 0)
    (hf : ∀ s ∈ uIcc 0 t, HasDerivAt f
      (δ • (f s).2, δ • Kepler.force (κ a.1) (f s).1) s)
    (hd : ∀ s, (g s).1 ≠ 0 ∧ HasDerivAt g (Kepler.vec (k a.1) (g s)) s) :
    (vf a.1.mass a.2.1 δ).SolvesOn (fun s => weave (f s) (g s)) (uIcc 0 t) := by
  refine ⟨fun s hs => pure_mem hm.2 (x := weave (f s) (g s)) (hx s hs) (hd s).1 hu, ?_⟩
  intro s hs
  change HasDerivWithinAt _ (vec a.1.mass a.2.1 δ _) _ _
  rw [pure_vec hm.2 (x := weave (f s) (g s)) (hx s hs) hu]
  exact (weave_deriv (hf s hs) (hd s).2).hasDerivWithinAt

private def track (b : Bool) (a : Arg d) (δ t : ℝ) :=
  flyer (κ a.1) (rate a.1) a.1.1 b a.2.1
    (advance a.2.2 (drift b δ (period a.1) * t))

private theorem weave_track (D : Rig d) (b : Bool) (a : Arg d) (δ t : ℝ) :
    weave (track b a δ t) ((D.launch b a).1.2, (D.launch b a).2.2) =
      snap b (shift a (drift b δ (period a.1) * t)) (D.cal b a) := by
  dsimp only [track, flyer, weave, launch, shift, advance, snap, snapshot, localPort, toReduced]
  rfl

private theorem map_interval {s t : ℝ} (h : s ∈ uIcc 0 t) (v : ℝ) :
    v * s ∈ uIcc 0 (v * t) := by
  rcases le_total 0 v with hv | hv
  · have g := (show Monotone (v * ·) from fun _ _ h =>
      mul_le_mul_of_nonneg_left h hv).mapsTo_uIcc h
    rwa [mul_zero] at g
  · have g := (show Antitone (v * ·) from fun _ _ h =>
      mul_le_mul_of_nonpos_left h hv).mapsTo_uIcc h
    rwa [mul_zero] at g

private theorem nonzero_wedge {x : Pt d} (hx : signal x = 0)
    (hy : x.1.2 ≠ 0) (hz : x.2.2 ≠ 0) :
    wedge x.1.2 x.2.2 ≠ 0 := by
  unfold signal at hx
  have h : ‖wedge x.1.2 x.2.2‖ ^ 2 ≠ 0 := by
    rw [norm_wedge_sq, hx, zero_pow two_ne_zero, sub_zero]
    exact mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hz))
  exact fun he => h (by rw [he, norm_zero, zero_pow two_ne_zero])

def field (a : Arg d) (δ : ℝ) : VF (Pt d) :=
  vf a.1.mass a.2.1 δ

private theorem periodic_orient {X : Type} {f : ℝ → X} {p : ℝ}
    (h : Function.Periodic f p) (b : Bool) : f (orient b p) = f 0 := by
  cases b
  · exact ((h (-p)).symm.trans (congrArg f (neg_add_cancel p)))
  · exact (congrArg f (zero_add p).symm).trans (h 0)

/-- Exact period return (with clock translation) for either model axis. -/
theorem Valid.axis (h : D.Valid) (ha : D.Base a) (b : Bool) :
    ∀ᶠ x in 𝓝 (a, (0 : ℝ)), x.1.2.1 = 0 ∨ x.2 = 0 →
      let a := x.1
      let δ := x.2
      let t := D.signed b a
      t ∈ (field a δ).times (D.launch b a) ∧
      (field a δ).flow t (D.launch b a) = snap b (shift a δ) (D.cal b a) := by
  filter_upwards [continuousAt_fst.eventually (h.eventually_axis_ready ha b),
    shift_interval (h.clear ha)]
  rintro ⟨x, δ⟩ hr hi hu
  change D.AxisReady b x at hr
  change ∀ t ∈ uIcc 0 δ, Clear (shift x t) at hi
  change x.2.1 = 0 ∨ δ = 0 at hu
  let t := D.signed b x
  have hk := k_pos hr.ok.clear.valid
  have hp := period_pos hr.ok.clear.valid
  have hw := nonzero_wedge (x := D.launch b x) (hr.ok.clear.signal_zero h.dim b _)
    hr.ok.spot.2.2.1 hr.nonzero
  rcases Kepler.exists_periodic hk hw hr.bound with ⟨g, hg, hp', hd⟩

  have ht : drift b δ (period x.1) * t = δ := by
    rcases hu with h | rfl
    · dsimp only [t, signed]
      rw [hr.ok.cycle h, drift_period b δ hp.ne']
    · rw [drift_zero, zero_mul]
  have reg (s) (hs : s ∈ uIcc 0 t) :=
    hi (drift b δ (period x.1) * s)
      (by simpa only [ht] using map_interval hs (drift b δ (period x.1)))
  let f := track b x δ
  have hn := (hr.ok.clear.rays h.dim).1.1
  have hκ := κ_pos hr.ok.clear.valid
  have hx (s) (hs : s ∈ uIcc 0 t) : (f s).1 ≠ 0 :=
    flyer_ne_zero (c := rate x.1) (j := x.1.1)
      (y := advance x.2.2 (drift b δ (period x.1) * s))
      hκ hn (reg s hs).regular b x.2.1
  have sol : (field x δ).SolvesOn (fun s => weave (f s) (g s)) (uIcc 0 t) := by
    refine solves (a := x) hr.ok.clear.valid hu hx ?_ hd
    intro s hs
    dsimp only [f, track, rate]
    exact hasDerivAt_flyer (y := x.2.2) (j := x.1.1)
      (b := b) (δ := δ) hκ hp hn (reg s hs).regular hu
  have ini : weave (f 0) (g 0) = D.launch b x := by
    rw [hg, weave_track, mul_zero, shift_zero]; rfl
  rcases sol.flow_end ini with ⟨ht', he⟩
  have per : g t = g 0 := periodic_orient hp' b
  exact ⟨ht', he.trans (by rw [per, hg, weave_track, ht])⟩

end Rig

end OAI.MathematicalPhysics.NewtonianGravity.Three.Parabolic.Lens
