module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box.WallExitNews
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Static cut criterion

Companion to "Recovering news from two cuts", ADa2: vanishing of news on
the static part. Through a box's initial static cut this is already in
`Calibration.news_zero` (static zero convention; see Arc for an exact
Bondi-chart formula). Here we give also a criterion **within** the calibrated
range after that cut: use the metric restriction to static outgoing sheets,
including with a conformal gauge change.

As usual "static" refers to an identified static region in the calibrated
frame (e.g., in Long, when using a static wedge in which the cuts of that
frame are the Schwarzschild cuts). This isn't a rigidity assertion or a
theorem about equivalence of calibrations under chart changes.

Key result: `Calibration.news_zero_of_static`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions

open _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise Topology

variable (b : Box)

/-- A metric test from the outgoing sheet of a static cut.

Read near angle `x` on the unit sphere. `f (tx z y)` is a radial plot from
the cut, z increasing into the physical side, y the angular label with
homogeneous convention. In static Bondi coordinates, take

    (u, z, dir y)                           (z inverse areal radius)

and `a` the length scale ratio (box/Bondi) squared divided by y·y.
Indeed in Bondi scale the metric restricted to this sheet is exactly
round in angle (zero on the radial direction). Thus the metric condition
transfers just using the scale ratio as a positive function. One may also
rescale z freely by a positive constant to meet `normalize`: its LHS with
z inverse areal radius is strictly positive at Scri. Only require the metric
identity to one side.

This takes the identification as data (`boundary` through an angular
neighborhood in the calibration). -/
structure StaticPlot (u : ℝ) (x : V 3) (f : V 4 → V 4) (a : V 4 → ℝ) : Prop where
  run : b.Runs u x
  boundary : b.cut u =ᶠ[𝓝 x] f ∘ tx 0
  cd : ContDiffAt ℝ 2 f (tx 0 x)
  factor : DifferentiableAt ℝ a (tx 0 x)
  metric : Coord.IsMetricAt 1 b.c.g (f (tx 0 x))
  normalize : b.scale u x * fderiv ℝ b.c.Ω (f (tx 0 x)) (pd 0 f (tx 0 x)) = 1
  shape : ∀ᶠ p in 𝓝 (tx 0 x), 0 ≤ p 0 →
    let G i j := bil (b.c.g (f p)) (pd i f p) (pd j f p)
    let n := dir (sp p)
    (∀ i, G 0 i = 0) ∧
      ∀ i j : Fin 3, G i.succ j.succ = a p * ((1 - Matrix.vecMulVec n n) i j)

/-- Static criterion, per angle. Either through the initial cut of the box,
or by accumulation of static cuts in the calibrated frame. -/
def StaticAt (u : ℝ) (x : V 3) : Prop :=
  u ≤ b.early ∨ (b.Runs u x ∧ ∃ᶠ v in 𝓝[≠] u, ∃ f a, b.StaticPlot v x f a)

variable {b} {k : ℕ∞ω} {u : ℝ} {x : V 3} {f : V 4 → V 4} {a : V 4 → ℝ}

/-- The transverse null second form has vanishing tracefree part: Koszul on
the outgoing sheet reduces to differentiating the angular block in z.
All derivatives available even with one-sided identity. -/
private theorem radial [SecondAPI] (h : b.Calibration k) (hx : rad x = 1)
    (e : b.StaticPlot u x f a) : b.shear (tx u x) = 0 := by
  let p := tx 0 x
  have zero : 0 ≤ p 0 := le_rfl
  have dt : Tendsto (tx 0) (𝓝 x) (𝓝 p) :=
    (continuous_const.tx continuous_id').continuousAt
  have df : DifferentiableAt ℝ f p := e.cd.differentiableAt (by decide)
  have dcol (i) : DifferentiableAt ℝ (pd i f) p :=
    (e.cd.pd (m := 1) i le_rfl).differentiableAt (by decide)

  -- Angular columns on the cut.
  have col (i : Fin 3) : pd i (b.cut u) =ᶠ[𝓝 x] (fun y => pd i.succ f (tx 0 y)) := by
    refine (e.boundary.pd i).trans ?_
    filter_upwards [dt.eventually (e.cd.eventually (by decide))] with y dy
    exact pd_tx_right (dy.differentiableAt (by decide)) i

  -- Radial direction indeed transverse.
  have Gzero := (e.shape.self_of_nhds zero).1
  have pos_eq : b.cut u x = f p := e.boundary.self_of_nhds
  have trans : pd 0 f p = b.transverse u x := by
    rw [← h.transverse_iff hx e.run]
    unfold IsTransverse
    simp only [pos_eq]
    exact ⟨Gzero _, fun i => (col i).self_of_nhds.symm ▸ Gzero _, e.normalize⟩

  let G i j q := bil (b.c.g (f q)) (pd i f q) (pd j f q)
  have dG (i j) : DifferentiableAt ℝ (G i j) p :=
    ((e.metric.contDiffAt.differentiableAt (by decide)).comp p df).bil (dcol i) (dcol j)

  -- Koszul.
  let A i j l := bil (b.c.g (f p)) (pd i f p) (Coord.acc b.c.g f p j l)
  have flip (i j l) : A i j l = A i l j := by
    unfold A
    rw [Coord.acc_symm e.metric e.cd]
  have conn (i j l) : pd i (G j l) p = A l i j + A j i l := by
    unfold G
    rw [Coord.pd_bil_along e.metric df (dcol j) (dcol l), bil_comm e.metric.isSymm]
    rfl
  have mixed (i j : Fin 3) : pd i.succ (G 0 j.succ) p = 0 := by
    have z : (fun y => G 0 j.succ (tx 0 y)) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [dt.eventually e.shape] with y hy
      exact (hy le_rfl).1 _
    exact (pd_tx_right (dG ..) i).symm.trans (z.pd_eq.trans (pd_const _))
  have koszul (i j : Fin 3) :
      pd 0 (G i.succ j.succ) p = -(2 * A 0 i.succ j.succ) := by
    have kij := mixed i j
    have kji := mixed j i
    rw [conn, flip _ _ 0] at kij kji
    rw [flip 0] at kji
    rw [conn]
    linarith only [kij, kji]

  -- Angular block is pure scale, including its z derivative.
  let P : Mat 3 3 := 1 - Matrix.vecMulVec x x
  have radial_deriv (i j : Fin 3) :
      pd 0 (G i.succ j.succ) p = pd 0 a p * P i j := by
    have chart : (fun z => G i.succ j.succ (tx z x)) =ᶠ[𝓝[≥] 0]
        fun z => a (tx z x) * P i j := by
      have t : Tendsto (fun z => tx z x) (𝓝[≥] 0) (𝓝 p) :=
        (continuous_id'.tx continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
      filter_upwards [t.eventually e.shape, self_mem_nhdsWithin] with z eq pos
      simpa only [sp_tx, dir_eq hx] using (eq pos).2 i j
    exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici _)
      (hasDerivAt_tx_left (dG ..)).hasDerivWithinAt
      (((hasDerivAt_tx_left e.factor).mul_const (P i j)).hasDerivWithinAt
        |>.congr_of_eventuallyEq_of_mem chart Set.self_mem_Ici)

  -- Transfer to the cut.
  have cut_acc (i j : Fin 3) :
      Coord.acc b.c.g (b.cut u) x i j = Coord.acc b.c.g f p i.succ j.succ := by
    unfold Coord.acc Coord.along
    rw [pos_eq, (col j).pd_eq, pd_tx_right (dcol _),
      (col i).self_of_nhds, (col j).self_of_nhds]

  have value : Coord.second b.c.g (b.cut u) x (b.transverse u x) =
      (pd 0 a p / 2) • P := by
    ext i j
    change -bil _ _ _ = pd 0 a p / 2 * P i j
    rw [← trans, cut_acc, pos_eq]
    change -A 0 i.succ j.succ = _
    linarith only [radial_deriv i j, koszul i j]
  have tr : P.trace = 2 := by
    norm_num [P, Matrix.trace_vecMulVec, ← rad_sq x, hx]
  simp only [shear, tx_zero, sp_tx, dir_eq hx, ite_eq_right (not_lt.mpr e.run.1)]
  rw [value, Matrix.trace_smul, tr, smul_eq_mul, mul_div_cancel_right₀ _ (by norm_num)]
  exact (congrArg (_ • ·) (sub_self _)).trans (smul_zero _)

/-- News vanishing: also at ends of calibrated static portions. Use in any
of the box calibrations (past, window, fold) to recover news itself from news
differences, as in the two-cut results. -/
theorem Calibration.news_zero_of_static [SecondAPI] (h : b.Calibration k)
    (hx : rad x = 1) (e : b.StaticAt u x) : b.news (tx u x) = 0 := by
  have hn : x ≠ 0 := by
    intro z
    simp [z] at hx
  rcases e with e | ⟨run, near⟩
  · exact h.news_zero hn e
  have zeros : ∃ᶠ v in 𝓝[≠] u, b.shear (tx v x) = 0 :=
    near.mono (by rintro _ ⟨_, _, p⟩; exact radial h hx p)
  have d := hasDerivAt_tx_left ((h.regularity hn (.inr run)).1.differentiableAt (by simp))
  have yu : b.shear (tx u x) = 0 :=
    isClosed_singleton.mem_of_frequently_of_tendsto zeros
      (d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact isClosed_singleton.mem_of_frequently_of_tendsto
    (zeros.mono (by intro v y; simp [slope_def_module, y, yu]))
    d.tendsto_slope

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Box
