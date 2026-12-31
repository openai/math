module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalInv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Lift
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Flow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Hamilton
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRaySymbol
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorDensity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorNaturality
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcLocalSolve
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpaceSlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcSymShort

/-!
# Mixed phase construction on a short slab

Internal to PhaseAPI and later Section modules.

We recover the foot (space coordinate at the seam) as a local root of
`step`. The mixed variables (`Pair`) are endpoint event and initial spatial
covector. We first work over ordinary reals (section `Local`):
* `root_of_solution`: nearest-foot definition gives a germ of
  roots and `CAt ⊤` if a root is known, nondegenerate and unique under
  suitable ball hypotheses.
* `Root.valid`: identities from contact and from changing to ray-adapted
  coordinates in the d'Alembertian. For a fixed seam frequency, coords
  are final time + foot (`back`); inverse `go`.

Now asymptotic arguments. For short slabs we find the root by contraction
(`Short.recover`). The first-order estimates and high estimates share
the same argument (`Reg`): `Slides` for the foot by implicit symbol bounds,
`Soft` for the phase gradient by the identities.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam

set_option autoImplicit false

open scoped Accelerate
set_option synthInstance.maxSize 512

open Filter Topology

open scoped Dominance EvRW VPrice

abbrev Pair := X 4 × X 3
abbrev Args := ℝ × ℝ × Ray.Phase 3

section Local
open Extensions
open scoped Est

variable (G : X 4 → Mat 4) (s : ℝ)

def joint (q : Args) := Ray.flow G 0 q.1 q.2.1 q.2.2

def args (s : ℝ) (q : Pair × X 3) : Args :=
  (s, q.1.1 0, q.2, q.1.2)

/-- Miss distance vector: spatial endpoint of the ray minus target position. -/
def step (q : Pair × X 3) : X 3 :=
  (joint G (args s q)).1 - X.tail q.1.1

/-- Derivative of `step` varying the seam position. -/
def Dy (q : Pair) (y : X 3) : X 3 →L[ℝ] X 3 :=
  fderiv ℝ (fun y => step G s (q, y)) y

def reaches (q : Pair) (y : X 3) : Prop :=
  Ray.Flows G 0 s (q.1 0) (y, q.2) ∧ endpt G s (y, q.2) (q.1 0) = q.1

/-- The data for the phase identities, at a smooth point of the mixed chart.

At finite order this propagates to a neighborhood. In particular we use
order one in a neighborhood to compute higher derivatives at a smooth point. -/
structure Root (q : Pair) (k : ℕ∞) : Prop where
  one : 1 ≤ k
  reach : ∀ᶠ v in 𝓝 q, reaches G s v (foot G s v)
  smooth : CAt k (foot G s) q
  reg : CAt k (joint G) (args s (q, foot G s q))

variable {G s} {q : Pair} {y : X 3} {k : ℕ∞}

/-! ## Recovering a smooth foot from a unique local root -/

lemma step_zero_iff :
    step G s (q, y) = 0 ↔ endpt G s (y, q.2) (q.1 0) = q.1 := by
  rw [step, sub_eq_zero]
  change _ ↔ X.cons _ (joint G (args s (q, y))).1 = _
  exact ⟨fun e => by rw [e, X.cons_tail], fun h => by simpa using congrArg X.tail h⟩

lemma foot_eq (hy : reaches G s q y)
    (hu : ∀ z, dist z (X.tail q.1) ≤ dist y (X.tail q.1) → reaches G s q z → z = y) :
    foot G s q = y := by
  have ex : ∃ z, reaches G s q z ∧ ∀ v, reaches G s q v →
      dist z (X.tail q.1) ≤ dist v (X.tail q.1) :=
    ⟨y, hy, fun v hv => le_of_not_gt fun lt => lt.ne (by rw [hu v lt.le hv])⟩
  obtain ⟨hz, h⟩ := Classical.epsilon_spec ex
  exact hu _ (h _ hy) hz

lemma args_reg {r : Pair × X 3} : CAt k (args s) r := by unfold args; est

lemma step_reg (hj : CAt k (joint G) (args s (q, y))) :
    CAt k (step G s) (q, y) :=
  (hj.chain args_reg).fst.sub (by change CAt _ _ _; est)

/-- Pass from a root to the chart. Require uniqueness and ray regularity
on a compact position ball over the **single** target pair `q`. We need this
compactness argument because `foot` uses a canonical nearest-position rule
rather than a chosen local branch, and we don't assume a neighborhood margin
in the slab: e.g., the entire propagation slab might be just a singleton in time. -/
theorem root_of_solution (hy : reaches G s q y) {r : ℝ} (hyr : dist y (X.tail q.1) < r)
    (hl : ∀ z ∈ Metric.closedBall (X.tail q.1) r,
      CAt ⊤ (joint G) (args s (q, z)) ∧ (step G s (q, z) = 0 → z = y))
    (hd : (Dy G s q y).IsInvertible) :
    foot G s q = y ∧ Root G s q ⊤ := by
  have hj := (hl y hyr.le).1
  obtain ⟨f, hfc, fe, sol, local_unique⟩ := (step_reg hj).implicit_solution le_top hd
  rw [step_zero_iff.mpr hy.2] at sol local_unique
  let C := Metric.closedBall (X.tail q.1) r
  -- Uniqueness (IFT near y, nonvanishing elsewhere), uniform on C.
  have uniq : ∀ᶠ v in 𝓝 q, ∀ z ∈ C, step G s (v, z) = 0 → z = f v := by
    apply (isCompact_closedBall ..).eventually_forall_of_forall_eventually
    intro z hz
    by_cases hs : step G s (q, z) = 0
    · rw [(hl z hz).2 hs]
      exact local_unique.mono fun _ h e => (h.mp e).symm
    · exact ((step_reg (hl z hz).1).continuousAt.eventually_ne hs).mono fun _ h e => (h e).elim
  have ht : ContinuousAt (fun v : Pair => X.tail v.1) q :=
    (show CAt ⊤ _ _ from by est).continuousAt
  -- The IFT solution and any nearer competitor stay in C.
  have hl' : ∀ᶠ v in 𝓝 q, dist (f v) (X.tail v.1) + dist (X.tail v.1) (X.tail q.1) < r :=
    ((hfc.continuousAt.dist ht).add (ht.dist continuousAt_const)).eventually
      (gt_mem_nhds (by simpa [fe]))
  have harg : Tendsto (fun v => args s (v, f v)) (𝓝 q) (𝓝 (args s (q, y))) := by
    rw [← fe]
    exact (args_reg (k := ⊤)).continuousAt.tendsto.comp (continuousAt_id.prodMk hfc.continuousAt)
  have hr : ∀ᶠ v in 𝓝 q, reaches G s v (f v) := by
    filter_upwards [sol, harg.eventually hy.1.eventually] with v hv h
    exact ⟨h, step_zero_iff.mp hv⟩
  have he : foot G s =ᶠ[𝓝 q] f := by
    filter_upwards [uniq, hl', hr] with v hv hl hr
    apply foot_eq hr
    intro z hd hz
    have hc : z ∈ C := (dist_triangle z (X.tail v.1) _).trans
      ((add_le_add_left hd _).trans hl.le)
    exact hv z hc (step_zero_iff.mpr hz.2)
  have f0 := he.self_of_nhds.trans fe
  refine ⟨f0, le_top, ?_, hfc.congr_of_eventuallyEq he, f0.symm ▸ hj⟩
  filter_upwards [he, hr] with v e h
  rwa [e]

/-! ## The phase differential -/

/-- Spatial momentum at endpoint. -/
def tip (G : X 4 → Mat 4) (s : ℝ) (q : Pair) : X 3 :=
  (joint G (args s (q, foot G s q))).2

namespace Root
variable (h : Root G s q k)
include h

lemma flows : Ray.Flows G 0 s (q.1 0) (foot G s q, q.2) :=
  h.reach.self_of_nhds.1

lemma event : endpt G s (foot G s q, q.2) (q.1 0) = q.1 :=
  h.reach.self_of_nhds.2

/-- Contact gives both generating-function identities at once. -/
theorem phaseD (v : Pair) :
    fderiv ℝ (φ G s) q v = foot G s q ⬝ᵥ v.2 + Ray.cov (G q.1) 0 (tip G s q) ⬝ᵥ v.1 := by
  have df := h.smooth.diff h.one
  have e := Ray.contact_slice differentiableAt_fst (df.prodMk differentiableAt_snd)
    h.flows (h.reach.mono fun _ r => sub_eq_zero.mp (step_zero_iff.mpr r.2)) v
  rw [hasFDerivAt_fst.fderiv] at e
  unfold φ
  rw [fderiv_dot df differentiableAt_snd, hasFDerivAt_snd.fderiv, dotProduct_comm _ q.2]
  exact congrArg (_ + ·) e.symm

lemma smooth_φ : CAt k (φ G s) q := by
  unfold φ; have := h.smooth; est

lemma dp (i : Fin 3) :
    pd (.inr i) (φ G s) q = foot G s q i := by
  rw [pd, h.phaseD]
  change _ ⬝ᵥ Pi.single i 1 + _ ⬝ᵥ 0 = _
  simp

lemma d₁ (i : Fin 4) :
    pd (.inl i) (φ G s) q = Ray.cov (G q.1) 0 (tip G s q) i := by
  rw [pd, h.phaseD]
  change _ ⬝ᵥ 0 + _ ⬝ᵥ Pi.single i 1 = _
  simp

lemma cov_eq : cov G s q.2 q.1 = Ray.cov (G q.1) 0 (tip G s q) := by
  funext i
  exact (fderiv_left (h.smooth_φ.diff h.one) (axis _ i)).trans (h.d₁ i)

lemma vel_eq : vel G s q.2 q.1 = Ray.vel (G q.1) 0 (tip G s q) := by
  rw [vel, h.cov_eq]; rfl

lemma metric : TemporalAt 2 G q.1 := by
  rw [← h.event]; exact h.flows.good.metric

lemma rad : 0 < Ray.radicand (G q.1) 0 (tip G s q) := by
  rw [← h.event]; exact h.flows.good.rad

lemma null : (G q.1).inv.bil (cov G s q.2 q.1) (cov G s q.2 q.1) = 0 := by
  rw [h.cov_eq, Ray.inv_bil_cov h.metric.temporal h.rad.le, neg_zero]

lemma future : 0 < vel G s q.2 q.1 0 := by
  rw [h.vel_eq]
  exact Ray.vel_pos h.metric.temporal h.rad

lemma deriv_endpt :
    HasDerivAt (endpt G s (foot G s q, q.2))
      ((vel G s q.2 q.1 0)⁻¹ • vel G s q.2 q.1) (q.1 0) := by
  have hv : vel G s q.2 q.1 =
      Ray.velocity G 0 (q.1 0) (joint G (args s (q, foot G s q))) := by
    rw [h.vel_eq]
    change _ = Ray.vel (G (endpt G s (foot G s q, q.2) (q.1 0))) 0 (tip G s q)
    rw [h.event]
  rw [hv]
  unfold joint args
  rw [← h.flows.good.tick_eq, ← h.flows.good.base]
  exact (hasDerivAt_id' _).xcons h.flows.hasDerivAt.fst

theorem germ : ∀ᶠ v in 𝓝 q, Root G s v 1 := by
  have ht : Tendsto (fun u => args s (u, foot G s u)) (𝓝 q) (𝓝 (args s (q, foot G s q))) :=
    (args_reg (k := k)).continuousAt.tendsto.comp (continuousAt_id.prodMk h.smooth.continuousAt)
  filter_upwards [h.reach.eventually_nhds, (h.smooth.lower h.one).eventually (by simp),
    ht.eventually ((h.reg.lower h.one).eventually (by simp))] with v h1 h2 h3
  exact ⟨le_rfl, h1, h2, h3⟩

end Root

/-! ## Ray-adapted coordinates

Fix seam spatial momentum `p`. Coordinates in `X 4`: time and seam spatial
position (label) of the ray arriving at this event. The map `go` from
these coordinates to spacetime is explicit by flow; `back` is its right
inverse given by the phase construction.
-/

def go (G : X 4 → Mat 4) (s : ℝ) (p : X 3) (w : X 4) : X 4 :=
  endpt G s (X.tail w, p) (w 0)

def label (G : X 4 → Mat 4) (s : ℝ) (p : X 3) (x : X 4) : X 3 :=
  foot G s (x, p)

def back (G : X 4 → Mat 4) (s : ℝ) (p : X 3) (x : X 4) : X 4 :=
  X.cons (x 0) (label G s p x)

lemma det_row (A : Mat 4) (h : ∀ i : Fin 3, A 0 i.succ = 0) :
    A.det = A 0 0 * (show Mat 3 from fun i j => A i.succ j.succ).det := by
  unfold Mat.det
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Mat.toMatrix_apply, h, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    Fin.succAbove_zero, Fin.val_zero, pow_zero, one_mul]
  rfl

namespace Root
variable {x : X 4} {p : X 3} (h : Root G s (x, p) k)
include h

lemma plane_smooth : CAt k (plane G s p) x :=
  h.smooth_φ.left

lemma label_reg : CAt k (label G s p) x :=
  h.smooth.left

lemma back_reg : CAt k (back G s p) x := by
  unfold back; have := h.label_reg; est

lemma back_mv (v : X 4) :
    (jac (back G s p) x).mv v = X.cons (v 0) (fderiv ℝ (label G s p) x v) := by
  let A := Axes.coord (E := X 4) (0 : Fin 4)
  rw [jac_mv]
  change fderiv ℝ (fun y => X.cons (A y) (label G s p y)) x v = _
  rw [X.fderiv_cons A.differentiableAt (h.label_reg.diff h.one), A.fderiv]
  rfl

lemma J_apply (i j : Fin 3) :
    J G s p x i j = pd j.succ (label G s p) x i := by
  obtain ⟨t, a, rfl⟩ : ∃ t a, x = X.cons t a := ⟨_, _, (X.cons_tail x).symm⟩
  exact congrFun (pd_slice j (h.label_reg.diff h.one)) i

/-- Spatial variation of the mixed endpoint identity. -/
lemma dy_J (v : X 3) :
    Dy G s (x, p) (foot G s (x, p)) ((J G s p x).mv v) = v := by
  obtain ⟨t, a, rfl⟩ : ∃ t a, x = X.cons t a := ⟨_, _, (X.cons_tail x).symm⟩
  let x := X.cons t a
  let l := label G s p ∘ X.cons t
  let f := step G s ∘ fun y => ((x, p), y)
  have dl : DifferentiableAt ℝ l a := h.label_reg.slice.diff h.one
  have df : DifferentiableAt ℝ f (l a) := (step_reg h.reg).right.diff h.one
  have u : ContinuousAt (X.cons t) a := continuousAt_const.xcons continuousAt_id
  have e : f ∘ l =ᶠ[𝓝 a] fun y => y - a :=
    ((u.prodMk continuousAt_const).eventually h.reach).mono
      fun _ r => congrArg (· - a) (sub_eq_zero.mp (step_zero_iff.mpr r.2))
  have d := (df.hasFDerivAt.comp a dl.hasFDerivAt).unique
    (((hasFDerivAt_id a).sub_const a).congr_of_eventuallyEq e)
  rw [J, jac_mv]
  exact DFunLike.congr_fun d v

lemma back_det : (jac (back G s p) x).det = (J G s p x).det := by
  have h0 i : jac (back G s p) x 0 i = if 0 = i then 1 else 0 := by
    rw [← Mat.mv_axis_apply (jac _ _), h.back_mv, X.cons_zero]
    exact Axes.coord_axis (E := X 4) _ _
  rw [det_row _ (fun i => by rw [h0, ite_eq_right (Ne.symm i.succ_ne_zero)]),
    h0, ite_eq_left rfl, one_mul]
  congr 1
  funext i j
  rw [← Mat.mv_axis_apply (jac _ _), h.back_mv, X.cons_succ]
  exact (h.J_apply i j).symm

lemma go_back : go G s p ∘ back G s p =ᶠ[𝓝 x] id :=
  ((continuousAt_id.prodMk continuousAt_const).eventually h.reach).mono fun _ h => h.2

lemma eq : go G s p (back G s p x) = x := h.go_back.self_of_nhds

lemma go_reg : CAt k (go G s p) (back G s p x) := by
  have hj : CAt k (joint G) (s, back G s p x 0, X.tail (back G s p x), p) := h.reg
  change CAt k (fun w => X.cons (w 0) (joint G (s, w 0, X.tail w, p)).1) _
  est

lemma jac_inv :
    (jac (go G s p) (back G s p x)).mm (jac (back G s p) x) = Mat.one 4 := by
  rw [← jac_comp (h.go_reg.diff h.one) (h.back_reg.diff h.one), jac_congr h.go_back, jac_id]

lemma go_ne : (jac (go G s p) (back G s p x)).det ≠ 0 :=
  Mat.det_ne_of_right_inv h.jac_inv

lemma axisD :
    (jac (go G s p) (back G s p x)).mv (axis _ 0) =
    (vel G s p x 0)⁻¹ • vel G s p x := by
  rw [jac_mv]
  have d : DifferentiableAt ℝ (go G s p) (X.cons (x 0) (label G s p x)) :=
    h.go_reg.diff h.one
  exact d.along_time.unique h.deriv_endpt

/-- In ray coordinates the raised null vector has only a time component. -/
lemma axial :
    (jac (back G s p) x).mv (vel G s p x) = vel G s p x 0 • axis _ 0 := by
  apply Mat.mv_injective h.go_ne
  rw [← Mat.mm_mv, h.jac_inv, Mat.one_mv, Mat.mv_smul, h.axisD,
    smul_inv_smul₀ h.future.ne']

lemma trans : fderiv ℝ (label G s p) x (vel G s p x) = 0 := by
  have h' := congrArg X.tail h.axial
  rwa [h.back_mv, X.tail_cons, X.tail_smul, ← X.cons_one_zero, X.tail_cons, smul_zero] at h'

/-- Transport germ identities to ray coordinates by surjectivity on neighborhoods. -/
lemma back_open : map (back G s p) (𝓝 x) = 𝓝 (back G s p x) := by
  apply ((h.back_reg.lower h.one).hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
  rw [← jac_clm]
  apply LinearMap.range_eq_top.mpr
  exact Mat.mv_surjective (Mat.det_ne_of_left_inv h.jac_inv)

/-! ## Scalar transport via divergence in the ray coordinates

Change coordinates in the wave operator using metric identities; now
`√|det g| □_g` (in ray coordinates) applied to the phase is just a
time derivative of `mass` (in the same coordinates). To establish the required
density identity in a germ, we push a germ through `back` using `back_open`.
-/

lemma pulled_mass (hj : 0 < (J G s p x).det) :
    (pullMetric (go G s p) G (back G s p x)).dens * vel G s p x 0 = mass G s p x := by
  have hd := congrArg Mat.det h.jac_inv
  rw [Mat.det_mm, h.back_det, Mat.det_one] at hd
  have hd' : (jac (go G s p) (back G s p x)).det = (J G s p x).det⁻¹ :=
    eq_inv_of_mul_eq_one_left hd
  rw [pullMetric, h.eq, Mat.dens_pull, hd', abs_of_pos (inv_pos.mpr hj), mass]
  unfold Mat.dens
  ring

lemma pulled_density (hj : 0 < (J G s p x).det) (i : Fin 4) :
    (pullMetric (go G s p) G (back G s p x)).dens *
        gradVec (pullMetric (go G s p) G) (plane G s p ∘ go G s p) (back G s p x) i =
      if i = 0 then mass G s p x else 0 := by
  rw [gradVec_pull _ _ (h.go_reg.diff h.one) h.go_ne, pullVector, h.eq,
    Mat.inv_eq_right_inv h.jac_inv, show gradVec G (plane G s p) x = vel G s p x from rfl,
    h.axial, Pi.smul_apply, smul_eq_mul, ← mul_assoc, h.pulled_mass hj]
  · change _ * (Pi.single 0 1 : X 4) i = _
    simp [Pi.single_apply]
  · rw [h.eq]; exact h.plane_smooth.diff h.one

lemma germ' : ∀ᶠ y in 𝓝 x, Root G s (y, p) 1 :=
  (continuousAt_id.prodMk continuousAt_const).eventually h.germ

end Root

namespace Root
variable {x : X 4} {p : X 3} (h : Root G s (x, p) ⊤)
include h

lemma smooth_det : CAt ⊤ (fun y => (J G s p y).det) x := by
  apply (jac_reg (h.back_reg.lower le_top)).det.congr_of_eventuallyEq
  exact h.germ'.mono fun _ hy => hy.back_det.symm

variable (hg : CAt ⊤ G x) (hj : 0 < (J G s p x).det)
include hg hj

lemma smooth_mass : CAt ⊤ (mass G s p) x := by
  have hd := h.metric.metricAt.det
  have hv : CAt ⊤ (vel G s p) x := by
    apply (hg.matInv hd).mv
    unfold cov
    have := h.plane_smooth
    est
  exact ((hg.dens hd).mul (contDiffAt_pi.mp hv 0)).div h.smooth_det hj.ne'

lemma mass_transport :
    fderiv ℝ (mass G s p) x (vel G s p x) = mass G s p x * box G (plane G s p) x := by
  let F := go G s p
  let H := pullMetric F G
  let f := plane G s p
  let m := mass G s p
  let w := back G s p x
  have eq : F w = x := h.eq
  have hF : CAt 2 F w := h.go_reg.lower le_top
  have hG : MetricAt 1 G (F w) := eq.symm ▸ h.metric.metricAt.lower (by decide)
  have hf : CAt 2 f (F w) := by rw [eq]; exact h.plane_smooth.lower le_top
  have term (i : Fin 4) : pd i (fun v => (H v).dens * gradVec H (f ∘ F) v i) w =
      if i = 0 then pd i (m ∘ F) w else 0 := by
    have he : (fun v => (H v).dens * gradVec H (f ∘ F) v i) =ᶠ[𝓝 w]
        (if i = 0 then m ∘ F else fun _ => 0) := by
      rw [← h.back_open]
      apply eventually_map.mpr
      filter_upwards [h.germ', h.smooth_det.continuousAt.eventually (lt_mem_nhds hj)]
        with y hy hj
      refine (hy.pulled_density hj i).trans ?_
      split
      · change _ = m (go G s p _); rw [hy.eq]
      · rfl
    rw [pd, he.fderiv_eq]
    split
    · rfl
    · rw [fderiv_fun_const]; rfl
  have hb := dens_box (hG.pull hF h.go_ne) (hf.chain hF)
  change (H w).dens * box (pullMetric F G) (f ∘ F) w = ∑ i, pd i
    (fun v => (H v).dens * gradVec H (f ∘ F) v i) w at hb
  rw [box_pull hG hf hF h.go_ne, eq] at hb
  simp only [term, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb
  have hm : DifferentiableAt ℝ m (F w) := by rw [eq]; exact (h.smooth_mass hg hj).diff le_top
  have hax : fderiv ℝ F w (axis _ 0) = (vel G s p x 0)⁻¹ • vel G s p x := by
    rw [← jac_mv]; exact h.axisD
  rw [pd, fderiv_comp w hm (hF.diff (by decide)), ContinuousLinearMap.comp_apply, eq, hax,
    map_smul, smul_eq_mul] at hb
  rw [← h.pulled_mass hj, mul_right_comm]
  rw [show (H w).dens * box G f x = _ from hb, inv_mul_eq_div,
    div_mul_cancel₀ _ h.future.ne']

theorem valid : Valid G s p x :=
  ⟨h.flows, h.event, h.smooth, h.smooth_φ, h.plane_smooth, h.dp, h.cov_eq, h.null,
   h.future, h.trans, hj, h.smooth_mass hg hj,
   div_pos (mul_pos (Mat.dens_pos h.metric.metricAt.det) h.future) hj, h.mass_transport hg hj⟩

end Root

end Local

/-! ## Dilation

Changing the momentum by a constant positive factor does not affect where
a ray goes. In particular the canonical choice of foot is insensitive to
the change, and we can exploit it to estimate `Dy` via the flow at rescaled
frequency.
-/

section
variable {G : X 4 → Mat 4} {s t a : ℝ} {x : X 4} {p y : X 3}

theorem endpt_dil {z : Ray.Phase 3} (h : Ray.Flows G 0 s t z) (ha : 0 < a) :
    endpt G s (Ray.dil a z) t = endpt G s z t := by
  rw [endpt, h.flow_dil ha]; rfl

lemma reaches.smul (h : reaches G s (x, p) y) (ha : 0 < a) :
    reaches G s (x, a • p) y :=
  ⟨h.1.to_dil ha, (endpt_dil h.1 ha).trans h.2⟩

theorem foot_smul (ha : 0 < a) : foot G s (x, a • p) = foot G s (x, p) := by
  have e : reaches G s (x, a • p) = reaches G s (x, p) := by
    funext z
    apply propext
    exact ⟨fun h => by simpa [ha.ne'] using h.smul (inv_pos.mpr ha), fun h => h.smul ha⟩
  change Classical.epsilon (fun y => reaches G s (x, a • p) y ∧ ∀ z, reaches G s (x, a • p) z →
    dist y (X.tail x) ≤ dist z (X.tail x)) = _
  rw [e]
  rfl

theorem plane_smul (ha : 0 < a) : plane G s (a • p) x = a * plane G s p x := by
  simp only [plane, φ, foot_smul ha, dotProduct_smul, smul_eq_mul]

lemma dy_bound (h : Ray.Flows G 0 s (x 0) (y, p)) (ha : 0 < a) :
    ‖Dy G s (x, p) y - .id ℝ _‖ ≤
    ‖fderiv ℝ (Ray.flow G 0 s (x 0)) (y, a • p) - .id ℝ _‖ := by
  have hdil : Ray.Flows G 0 s (x 0) (y, a • p) := h.to_dil ha
  have hd := (hdil.differentiableAt.hasFDerivAt.comp y
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (a • p))).fst.sub_const (X.tail x)
  have he : (fun w => step G s ((x, p), w)) =ᶠ[𝓝 y]
      fun w => (Ray.flow G 0 s (x 0) (w, a • p)).1 - X.tail x := by
    have t : ContinuousAt (fun w => (s, x 0, w, p)) y := by fun_prop
    filter_upwards [t.eventually h.eventually] with w hw
    change _ = (Ray.flow G 0 s (x 0) (Ray.dil a (w, p))).1 - _
    rw [hw.flow_dil ha]
    rfl
  rw [Dy, (hd.congr_of_eventuallyEq he).fderiv]
  set L := fderiv ℝ (Ray.flow G 0 s (x 0)) (y, a • p) - .id ℝ _
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  change ‖(L (v, 0)).1‖ ≤ _
  vprice +splitProd only

end

/-! ## Recovery on short slabs

We now work with asymptotic quantities. Any displacement proportional
to a time difference (up to R-subpower factors) is tiny compared with the
spatial radius. Flow thus remains spatially interior (`Near`) for such starts.
For fixed mixed endpoint, the shooting map `step` on interior positions is
C¹ close enough to identity + translation: its derivative `Dy` differs from
identity by at most R-subpower × time span, regardless of nonzero momentum size.
Use step-correction contraction to shoot to the target.
-/

derive_ev Near, Core

variable {R K : Scale} {b : ℋ Slab} {s t : ℋ ℝ}
variable {x : ℋ (X 4)} {y p y' : ℋ (X 3)} {z : ℋ (Ray.Phase 3)}

namespace Short
open scoped Price
variable (h : Short R b)
include h

lemma pos : Ev (0 < b.r) := (Ev.and_iff.mp h.radius).1

lemma space (hy : Near b y) : Ev (dist y b.x ≤ b.r) := by
  obtain ⟨a, ha, he⟩ := hy
  evt [he, h.pos] with he hr
  price only [he, hr, ha]

lemma zone (hx : Core b x) : Ev (x ∈ b.zone) :=
  hx.1.and (h.space hx.2)

omit h in
lemma near_ball (hy : Near b y) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℋ (X 3), Ev (dist z y ≤ c * b.r) → Near b z := by
  obtain ⟨a, ha, he⟩ := hy
  refine ⟨(1 - a) / 2, by price, fun z hz => ⟨(a + 1) / 2, by price, ?_⟩⟩
  evt [hz, he]
  vprice only [hz, he]

lemma near_segment (hy : Near b y) (hy' : Near b y') {v : ℋ (X 3)}
    (hv : Ev (v ∈ _root_.segment ℝ y y')) : Near b v := by
  obtain ⟨a, ha, he⟩ := hy
  obtain ⟨d, hd, hf⟩ := hy'
  refine ⟨max a d, max_lt ha hd, ?_⟩
  evt [he, hf, hv, h.pos] with he hf hv hr
  exact (convex_closedBall b.x (max a d * b.r)).segment_subset
    (he.trans (by gcongr; exact le_max_left ..))
    (hf.trans (by gcongr; exact le_max_right ..)) hv

section Times
variable (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
include hs ht

lemma small : Ev (|t - s| * R.val ≤ b.r) := by
  evt [hs, ht, h.duration] with hs ht d
  exact d t ht s hs

lemma dur_bd : R.Bd (-1) (t - s) := by
  dominance only [h.small hs ht, (Ev.and_iff.mp h.radius).2, h.pos]

lemma dur_tiny {c : ℝ} (hc : 0 < c) (hd : R.g.Dom (y' - y) (t - s)) :
    Ev (dist y' y < c * b.r) := by
  simp only [dist_eq_norm]
  dominance only [hc, hd, h.small hs ht, h.pos]

lemma near_of_dur (hy : Near b y) (hd : R.g.Dom (y' - y) (t - s)) : Near b y' := by
  obtain ⟨c, hc, hb⟩ := near_ball hy
  exact hb _ ((h.dur_tiny hs ht hc hd).mono fun e => e.le)

lemma flows (hz : Near b z.1) (hp : Ev (z.2 ≠ 0)) :
    Ev (Ray.Flows b.g 0 s t z) :=
  (h.segment hs ht hz hp).mono fun h => h.flows

lemma dur_cv {E : Type} [NormedAddCommGroup E] {v : ℋ E} {w : E}
    (hv : R.g.Dom (v - w) (t - s)) : Cv v w :=
  cv_const.perturb_bd (Scale.of_dom_bd hv (h.dur_bd hs ht)) (by norm_num)

end Times

variable (hs : Ev (s ∈ b.I))
include hs

section End
variable (hx : Core b x) (hp : Ev (p ≠ 0))
include hx hp

lemma joint_reg (hy : Near b y) :
    Ev (CAt ⊤ (joint b.g) (args s ((x, p), y))) :=
  h.flow_smooth hs hx.1 (z := (y, p)) hy hp

lemma dy_low (hy : Near b y) :
    R.g.Dom (Dy b.g s (x, p) y - .id ℝ _) (x 0 - s) := by
  let z : ℋ (Ray.Phase 3) := (y, ‖p‖⁻¹ • p)
  have hz : R.Mag 0 z.2 := by
    dsimp only [z]
    dominance only [hp]
  apply (h.flow_low hs hx.1 (z := z) hy hz).2.mono_left
  evt [h.flows hs hx.1 (z := (y, p)) hy hp, hp] with hf hp
  exact dy_bound hf (by positivity)

lemma dy_inv (hy : Near b y) : Ev ((Dy b.g s (x, p) y).IsInvertible) :=
  -- `Dy` converges to identity; invertibility is open.
  h.dur_cv hs hx.1 (h.dy_low hs hx hp hy) (ContinuousLinearEquiv.refl ℝ (X 3)).nhds

lemma dy_err (hy : Near b y) (v : ℋ (X 3)) :
    R.g.Dom (v - Dy b.g s (x, p) y v) ((x 0 - s) * ‖v‖) := by
  have hd : R.g.Dom (ContinuousLinearMap.id ℝ (X 3) - Dy b.g s (x, p) y) (x 0 - s) := by
    simpa only [neg_sub] using (h.dy_low hs hx hp hy).neg
  exact hd.eval .self_norm

lemma dy_lower (hy : Near b y) (v : ℋ (X 3)) :
    R.g.Dom v ‖Dy b.g s (x, p) y v‖ := by
  have hd : R.Bd (-1) (x 0 - s) := h.dur_bd hs hx.1
  dominance only [h.dy_err hs hx hp hy v, hd]

lemma contract (hy : Near b y) (hy' : Near b y') :
    Ev (dist (y - step b.g s ((x, p), y)) (y' - step b.g s ((x, p), y')) ≤
      1 / 2 * dist y y') := by
  let T : ℋ (X 3 → X 3) := fun v => v - step b.g s ((x, p), v)
  have lip : R.g.Dom (T y - T y') ((x 0 - s) * ‖y - y'‖) := by
    apply Gauge.dom_segment'
    intro z hz
    have hn := h.near_segment hy' hy hz
    have hd : Ev (HasFDerivAt T (.id ℝ _ - Dy b.g s (x, p) z) z) := by
      evt [h.joint_reg hs hx hp hn] with hr
      apply (hasFDerivAt_id z).sub
      exact ((step_reg hr).right.diff le_top).hasFDerivAt
    refine ⟨hd.mono fun h => h.differentiableAt, ?_⟩
    evrw [hd.mono fun h => h.fderiv]
    exact h.dy_err hs hx hp hn _
  change Ev (dist (T y) (T y') ≤ _)
  simp only [dist_eq_norm]
  have hd : R.Bd (-1) (x 0 - s) := h.dur_bd hs hx.1
  dominance only [lip, hd]

lemma unique (hy : Near b y) (hy' : Near b y')
    (ey : Ev (step b.g s ((x, p), y) = 0))
    (ey' : Ev (step b.g s ((x, p), y') = 0)) :
    Ev (y = y') := by
  evt [h.contract hs hx hp hy hy', ey, ey'] with hc ey ey'
  rw [ey, ey', sub_zero, sub_zero] at hc
  vprice only [hc]

/-- The canonical foot solves the problem, in the full smooth mixed-chart
sense, at arbitrary nonzero frequency. -/
theorem recover :
    Ev (Root b.g s (x, p) ⊤) ∧
    R.g.Dom (foot b.g s (x, p) - X.tail x) (x 0 - s) ∧
    Near b (foot b.g s (x, p)) := by
  -- Root by contraction.
  let T : ℋ (X 3 → X 3) := fun v => v - step b.g s ((x, p), v)
  have h0 : R.g.Dom (T (X.tail x) - X.tail x) (x 0 - s) := by
    dsimp only [T]
    simp_rw [sub_sub_cancel_left]
    exact (h.flow_move hs hx.1 (z := (X.tail x, p)) hx.2 hp).1.neg
  have near {v : ℋ (X 3)} := h.near_of_dur hs hx.1 hx.2 (y' := v)
  obtain ⟨z, hd, he⟩ := Gauge.dom_fixed_point (T := T) h0
    (fun _ _ hz hw => h.contract hs hx hp (near hz) (near hw))
  have hz := near hd
  have ez : Ev (step b.g s ((x, p), z) = 0) := by simpa [T] using he

  -- Install smoothness via ordinary implicit function.
  obtain ⟨c, hc, ball⟩ := near_ball hx.2
  have hl : Ev (∀ v ∈ Metric.closedBall (X.tail x) (c * b.r),
      CAt ⊤ (joint b.g) (args s ((x, p), v)) ∧
      (step b.g s ((x, p), v) = 0 → v = z)) := by
    refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
    have hn := ball v hv
    exact (h.joint_reg hs hx hp hn).and (Ev.imp_iff.mpr fun e => h.unique hs hx hp hn hz e ez)
  have hr : Ev (foot b.g s (x, p) = z ∧ Root b.g s (x, p) ⊤) := by
    evt [hl, ez, h.flows hs hx.1 (z := (z, p)) hz hp, h.dur_tiny hs hx.1 hc hd,
      h.dy_inv hs hx hp hz] with hl ez hf hd inv
    exact root_of_solution ⟨hf, step_zero_iff.mp ez⟩ hd hl inv
  obtain ⟨hf, hr⟩ := Ev.and_iff.mp hr
  evrw [hf]
  exact ⟨hr, hd, hz⟩

lemma root : Ev (Root b.g s (x, p) ⊤) :=
  (h.recover hs hx hp).1

lemma recover_unique (hy : Near b y)
    (ey : Ev (step b.g s ((x, p), y) = 0)) :
    Ev (foot b.g s (x, p) = y) :=
  h.unique hs hx hp (h.recover hs hx hp).2.2 hy
    ((h.root hs hx hp).mono fun hr => step_zero_iff.mpr hr.event) ey

end End

variable {q : ℋ Pair} (hq : (mixed K b).has q)
include hq

lemma root_pair : Ev (Root b.g s q ⊤) :=
  h.root hs hq.1 hq.2.lo.ne_zero

lemma near_pair : Near b (foot b.g s q) :=
  (h.recover hs hq.1 hq.2.lo.ne_zero).2.2

end Short

/-! ## Scale-local calculus helpers

For a cost c per derivative, we say a function slides when derivative n ≥ 1
costs c^(n-1). Use this both for low order 1 and through all fixed orders.
This is a specialization of Drift (closed under composition).
-/

section
variable {E F H : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ι : Type} [Axes E ι] {k : ℕ∞} {σ : ℝ}
    {u : ℋ E} {f : ℋ (E → F)}

def pitch (K : Scale) (σ : ℝ) : ℋ ℝ := K.val ^ max σ 0

lemma pitch_ne (K : Scale) (σ : ℝ) : Ev (pitch K σ ≠ 0) := by
  unfold pitch; dominance only

lemma pitch_inv (K : Scale) (σ : ℝ) : K.g.Dom (pitch K σ)⁻¹ 1 := by
  unfold pitch; dominance only

/-- Derivatives 1 through k, cost c^(n-1), c = pitch = K^(σ₊).
Isotropic "one free derivative". -/
abbrev Slides (K : Scale) (k : ℕ∞) (σ : ℝ) (f : ℋ (E → F)) (u : ℋ E) :=
  K.g.Drift k f u (fun _ => pitch K σ) (pitch K σ)⁻¹

lemma slides_id : Slides K k σ (fun y => y) u :=
  Gauge.Drift.of_linear (.id ℝ E) fun _ => by dominance only [pitch_ne K σ]

@[elab_without_expected_type]
lemma chain {κ : Type} [Axes F κ] [Fintype κ] {g : ℋ (F → H)}
    (hf : Slides K k σ f u) (hg : Slides K k σ g (f u)) :
    Slides K k σ (fun y => g (f y)) u :=
  hg.comp hf.fits_inv

lemma slides_one (hr : Ev (CAt 1 f u)) (hd : K.g.Dom (fderiv ℝ f u) 1) :
    Slides K 1 0 f u := by
  apply Gauge.Drift.build1 (.of_ev hr)
  intro i
  simp only [pitch, max_self, Real.rpow_zero, inv_one, mul_one]
  exact hd.clm (ContinuousLinearMap.apply ℝ F (axis E i))

lemma lip_one [Fintype ι] {v : ℋ E}
    (h : ∀ z : ℋ E, Ev (z ∈ segment ℝ u v) → Slides K 1 0 f z) :
    K.g.Dom (f u - f v) ‖u - v‖ := by
  suffices K.g.Dom (f u - f v) (1 * ‖u - v‖) from by simpa
  apply Gauge.dom_segment
  intro z hz
  have hd := h z (by evt [hz]; rwa [segment_symm])
  exact ⟨hd.uc.diff le_rfl, fun i => by simpa [pitch] using hd.p1 le_rfl i⟩

/-- Also bound the value, i.e., every derivative costs c^((n-1)₊).
This too is closed under composition. To apply the algebraic operations
we'll need, use the two-point symbol calculus `Twin`: pair with one's own
value, gaining c⁻¹ on the difference. -/
structure Soft (K : Scale) (k : ℕ∞) (σ : ℝ) (f : ℋ (E → F)) (u : ℋ E) : Prop where
  val : K.g.Dom (f u) 1
  slides : Slides K k σ f u

namespace Soft

lemma clm (h : Soft K k σ f u) (L : F →L[ℝ] H) : Soft K k σ (fun y => L (f y)) u :=
  ⟨h.val.clm L, h.slides.clm L⟩

lemma congr (h : Soft K k σ f u) {g : ℋ (E → F)} (he : Ev (g =ᶠ[𝓝 u] f)) :
    Soft K k σ g u :=
  ⟨h.val.congr (he.mono fun e => e.self_of_nhds.symm), h.slides.congr he⟩

@[elab_without_expected_type]
lemma compose {κ : Type} [Axes F κ] [Fintype κ] {g : ℋ (F → H)}
    (hf : Slides K k σ f u) (hg : Soft K k σ g (f u)) :
    Soft K k σ (fun y => g (f y)) u :=
  ⟨hg.val, chain hf hg.slides⟩

lemma twin (h : Soft K k σ f u) :
    K.g.Twin k f (fun _ => f u) u (fun _ => pitch K σ) (pitch K σ)⁻¹ :=
  h.slides.twin h.val (pitch_inv K σ)

lemma of_twin (h : K.g.Twin k f (fun _ => f u) u (fun _ => pitch K σ) (pitch K σ)⁻¹) :
    Soft K k σ f u :=
  ⟨h.left.val, h.drift⟩

lemma sym (h : Soft K k σ f u) :
    K.g.Sym k f u (fun _ => pitch K σ) 1 :=
  h.twin.left

end Soft

variable (d : View K E)

lemma band_posPart (n : ℕ) : d.Band n σ 0 f ↔ d.Band n (max σ 0) 0 f := by
  simp only [View.Band, max_assoc, max_self]

lemma soft_band :
    d.bare.Band 1 σ 0 f ↔ ∀ u : ℋ E, d.has u → Soft K ⊤ σ f u := by
  rw [band_posPart, View.band_one_bare (le_max_right ..)]
  have h [Cur] : K.val ^ (-(max σ 0)) = (pitch K σ)⁻¹ := Real.rpow_neg K.pos.le _
  simp only [Scale.Bd.zero_iff, zero_sub, h]
  exact ⟨fun h u hu => ⟨(h u hu).1, (h u hu).2⟩, fun h u hu => ⟨(h u hu).val, (h u hu).slides⟩⟩

lemma soft_low (h : ∀ u : ℋ E, d.has u → Soft K 1 0 f u) :
    d.bare.Low 1 0 f := by
  intro u hu
  simpa [View.bare, View.weigh, pitch] using (h u hu).sym

lemma band_two (h : ∀ u : ℋ E, d.has u →
    Ev (CAt ⊤ f u) ∧ K.g.Dom (f u) 1 ∧ ∀ i : ι, Soft K ⊤ σ (pd i f) u) :
    d.bare.Band 2 σ 0 f := by
  apply View.Band.intro (d := d.bare) (fun u hu => .of_ev (h u hu).1)
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    simpa [pds_nil, View.bd_bare, Scale.Bd.zero_iff] using fun u hu => (h u hu).2.1
  | append_singleton w i =>
    simpa [pds_snoc] using ((soft_band d).mpr fun u hu => (h u hu).2.2 i).jet w

end

/-! ## Estimates, low and high together -/

namespace Short
variable (h : Short R b) (hk : R.Lift K)
include h

lemma temporal_zone (hx : Ev (x ∈ b.zone)) :
    Ev (TemporalAt ⊤ b.g x) := by
  evt [h.temporal, hx] with ht hx
  exact ht _ hx

include hk

lemma metric_basic (hx : Ev (x ∈ b.zone)) :
    K.g.Adm (b.g x) ∧ K.g.Dom (fderiv ℝ b.g x) 1 := by
  obtain ⟨a, d, _⟩ := Ray.dom_of_size (h.temporal_zone hx)
    (Scale.Bd.zero_iff.mp (hk.bd (h.size _ hx)))
  exact ⟨a, d⟩

lemma adm (hx : Core b x) : K.g.Adm (b.g x) :=
  (h.metric_basic hk (h.zone hx)).1

/-- Magnitude persists at scale K. Compare at R before lifting, so that the
gain in duration is a genuine power. -/
lemma flow_mag_lift (hs : Ev (s ∈ b.I)) (ht : Ev (t ∈ b.I))
    (hz : Near b z.1) (hp : K.Mag 0 z.2) : K.Mag 0 (Ray.flow b.g 0 s t z).2 := by
  have hd := h.dur_bd hs ht
  have hm := (h.flow_move hs ht hz hp.lo.ne_zero).2
  have he : R.g.Dom (Ray.flow b.g 0 s t z).2 ‖z.2‖ := by dominance only [hm, hd]
  have hf : R.g.Dom z.2 ‖(Ray.flow b.g 0 s t z).2‖ := by dominance only [hm, hd]
  dominance only [hp, hk.dom he, hk.dom hf]

/-- Low estimates at K-unit momentum by homogeneity. We need the transfer
since the flow bounds in `flow_low` are at R-unit. Same rescaling idea as
in the high-order `flow_band`. -/
lemma flow_slides {q : ℋ Args} (hq : (starts K b).has q) : Slides K 1 0 b.flow q := by
  obtain ⟨hs, ht, hy, hp⟩ := hq
  let a : ℋ ℝ := ‖q.2.2.2‖⁻¹
  have ha : Ev (0 < a) := by
    evt [hp.lo.ne_zero] with hp
    exact inv_pos.mpr (norm_pos_iff.mpr hp)
  let N : ℋ (Args → Args) := fun v => (v.1, v.2.1, Ray.dil a v.2.2)
  have hm : R.Mag 0 (N q).2.2.2 := by
    change R.Mag 0 (‖q.2.2.2‖⁻¹ • q.2.2.2)
    dominance only [hp.lo.ne_zero]
  have hn : Slides K 1 0 b.flow (N q) := by
    apply slides_one
    · exact (h.flow_smooth hs ht (z := (N q).2.2) hy hm.lo.ne_zero).mono fun h => h.lower le_top
    · exact Scale.Bd.zero_iff.mp (hk.bd (h.flow_low hs ht (z := (N q).2.2) hy hm).1)
  have dil {f : ℋ (Args → Ray.Phase 3)} (hf : Slides K 1 0 f q)
      (u : ℋ ℝ) (hu : K.g.Dom u 1) :
      Slides K 1 0 (fun v => Ray.dil u (f v)) q := by
    have hL : K.g.Dom (u • ContinuousLinearMap.id ℝ (X 3)) 1 := by dominance only [hu]
    exact hf.fst.prodMk ((hf.snd.map hL).mono (by dominance only))

  have hsN : Slides K 1 0 N q := by
    have hi : Slides K 1 0 (fun v => v) q := slides_id
    exact hi.fst.prodMk (hi.snd.fst.prodMk (dil hi.snd.snd a (by unfold a; dominance only [hp])))
  apply (dil (chain hsN hn) a⁻¹ (by unfold a; dominance only [hp])).congr
  evt [h.flows hs ht (z := q.2.2) hy hp.lo.ne_zero, ha] with hq ha
  filter_upwards [hq.eventually] with v hv
  dsimp only [Slab.flow, N]
  rw [hv.flow_dil ha, Ray.dil, Ray.dil, inv_smul_smul₀ ha.ne']

end Short

/-- Common hypotheses for both low and rich estimates. -/
structure Reg (R K : Scale) (b : ℋ Slab) (k : ℕ∞) (σ : ℝ) : Prop extends Short R b where
  lift : R.Lift K
  metric {x : ℋ (X 4)} : Core b x → Soft K k σ b.g x
  flow {q : ℋ Args} : (starts K b).has q → Slides K k σ b.flow q

lemma Short.lo_reg (h : Short R b) (hk : Ev (R.val ≤ K.val)) : Reg R K b 1 0 := by
  have lift := Scale.Lift.of_le hk
  refine ⟨h, lift, ?_, h.flow_slides lift⟩
  intro x hx
  obtain ⟨a, d⟩ := h.metric_basic lift (h.zone hx)
  exact ⟨a.bd, slides_one ((h.temporal_zone (h.zone hx)).mono fun g => g.smooth.lower le_top) d⟩

variable {σ : ℝ}

lemma Rich.hi_reg (h : Rich R K σ b) : Reg R K b ⊤ σ := by
  refine ⟨h.toShort, .of_le h.r_le_k, ?_, ?_⟩
  · intro x hx
    exact (soft_band (.of K b.zone)).mp (h.band.lower (show 1 ≤ 2 by decide)) x (h.zone hx)
  · intro q hq
    exact ((soft_band (starts K b)).mp h.flow_band q hq).slides

namespace Reg

variable {k : ℕ∞} (h : Reg R K b k σ)
variable (hs : Ev (s ∈ b.I)) {q : ℋ Pair} (hq : (mixed K b).has q)
include h hs hq

lemma carried :
    Slides K k σ (fun r => joint b.g (args s r)) (q, foot b.g s q) := by
  have hi : Slides K k σ (fun r => r) (q, foot b.g s q) := slides_id
  have ha : Slides K k σ (args s) (q, foot b.g s q) :=
    (Gauge.Drift.const s).prodMk
      ((hi.fst.fst.apply 0).prodMk (hi.snd.prodMk hi.fst.snd))
  exact chain ha (h.flow ⟨hs, hq.1.1, h.near_pair hs hq, hq.2⟩)

/-- Implicit function argument for symbols. In particular, the loss of c per
higher derivative isn't exacerbated by solving for the foot. -/
theorem foot_slides : Slides K k σ (foot b.g s) q := by
  apply Gauge.Drift.implicit (g := step b.g s) _ (pitch_ne _ _)
  · exact .of_ev ((h.root_pair hs hq).mono fun hr => hr.smooth.lower le_top)
  · evt [h.root_pair hs hq] with hr
    exact hr.reach.mono fun _ hy => step_zero_iff.mpr hy.2
  · exact fun v => h.lift.dom (h.dy_lower hs hq.1 hq.2.lo.ne_zero (h.near_pair hs hq) v)
  · have hi : Slides K k σ (fun r => r) (q, foot b.g s q) := slides_id
    have hd := (h.carried hs hq).fst.sub (hi.fst.fst.clm (X.tailL 3))
    exact hd.cost (fun i => by cases i <;> exact .refl)

lemma tip_mag : K.Mag 0 (tip b.g s q) :=
  h.flow_mag_lift h.lift hs hq.1.1 (z := (foot b.g s q, q.2)) (h.near_pair hs hq) hq.2

/-- Apply the algebraic null momentum/velocity formulas to the flow
momenta (flow after foot). -/
lemma pair_soft :
    Soft K k σ (fun u : Pair => cov b.g s u.2 u.1) q ∧
    Soft K k σ (fun u : Pair => vel b.g s u.2 u.1) q := by
  have hm := h.tip_mag hs hq
  have hlo : K.g.Dom (1 : ℋ ℝ) ‖tip b.g s q‖ := by dominance only [hm]
  have hi : Slides K k σ (fun v => v) q := slides_id
  have ht : Soft K k σ (tip b.g s) q :=
    ⟨Scale.Bd.zero_iff.mp hm.bd,
      chain (hi.prodMk (h.foot_slides hs hq)) (h.carried hs hq).snd⟩
  have ha := h.adm h.lift hq.1
  have hg : Soft K k σ (fun u : Pair => b.g u.1) q :=
    Soft.compose hi.fst (h.metric hq.1)
  constructor
  · apply (Soft.of_twin (hg.twin.cov ha ha ht.twin hlo hlo)).congr
    exact (h.root_pair hs hq).mono fun hr => hr.germ.mono fun _ hv => hv.cov_eq
  · apply (Soft.of_twin (hg.twin.vel ha ha ht.twin hlo hlo)).congr
    exact (h.root_pair hs hq).mono fun hr => hr.germ.mono fun _ hv => hv.vel_eq

omit hq in
/-- Also at fixed seam momentum (spacetime derivatives only). -/
lemma fixed (hp : K.Mag 0 p) (hx : Core b x) :
    Slides K k σ (label b.g s p) x ∧
    Soft K k σ (cov b.g s p) x ∧ Soft K k σ (vel b.g s p) x := by
  have hi : Slides K k σ (fun v => (v, p)) x :=
    slides_id.prodMk (.const p)
  have hq : (mixed K b).has (x, p) := ⟨hx, hp⟩
  obtain ⟨hc, hv⟩ := h.pair_soft hs hq
  exact ⟨chain hi (h.foot_slides hs hq), Soft.compose hi hc, Soft.compose hi hv⟩

end Reg

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Seam
