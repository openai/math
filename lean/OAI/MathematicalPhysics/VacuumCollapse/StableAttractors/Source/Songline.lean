module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Kernel.VelocityTable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Conductor.Flux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Cusp

/-!
# Along-run coupling

In a moving frame the kernel's formal total derivative is true
time differentiation, and its quadratic stand-in gives the right
aligned wave coefficients. In particular the leading velocity
enforces the indicial law on the **whole** lift column, not just
its gauge projection. Used for Lead, Stability, Quiet.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Cyl ER Filter Topology Kernel

/-! ## Column calculus -/

section
variable {ι : Type} [Fintype ι] {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
  [Module ℝ F]

/-- Apply a matrix given as columns. -/
def col : (ι → E) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] E :=
  Fintype.bilinearCombination ℝ ℝ

variable [DecidableEq ι]

lemma col_single (p : ι → E) (i : ι) : col p (Pi.single i 1) = p i := by
  simp [col]

lemma col_of {p : ι → E} (f : (ι → ℝ) →ₗ[ℝ] E)
    (h : ∀ i, p i = f (Pi.single i 1)) : col p = f := by
  apply (LinearEquiv.piRing ℝ E ι ℝ).injective
  funext i
  rw [LinearEquiv.piRing_apply, LinearEquiv.piRing_apply, col_single, h]

lemma col_post (f : E →ₗ[ℝ] F) (p : ι → E) (x : ι → ℝ) :
    col (fun i => f (p i)) x = f (col p x) := by
  rw [col_of (f.comp (col p)) (by simp [col_single])]
  rfl

lemma col_pre (p : ι → E) (f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (x : ι → ℝ) :
    col (fun i => col p (f (Pi.single i 1))) x = col p (f x) := by
  rw [col_of ((col p).comp f)]
  · rfl
  · exact fun _ => rfl
end

def tt (ω : ℝ) : X 2 →ₗ[ℝ] X 2 where
  toFun := Raw.ttDrift ω
  map_add' _ _ := by funext i; fin_cases i <;> simp [Raw.ttDrift] <;> ring
  map_smul' _ _ := by funext i; fin_cases i <;> simp [Raw.ttDrift] <;> ring

def genL (v : Rates) (b : ℝ) : X 2 →ₗ[ℝ] X 2 :=
  (v.κ * (m v + b)) • LinearMap.id + tt v.ω

section
variable {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}

lemma run_col {p : ℝ → ι → E} {dp : ι → E}
    (hp : HasDerivAt p dp t) {x : ℝ → ι → ℝ} {dx : ι → ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun u => col (p u) (x u)) (col dp (x t) + col (p t) dx) t := by
  change HasDerivAt (fun u => ∑ i, x u i • p u i) ((∑ i, x t i • dp i) + ∑ i, dx i • p t i) t
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => ((Run.here hx).eval i).der.smul ((Run.here hp).eval i).der

lemma run_linear_zero {A : ℝ → (ι → ℝ) →ₗ[ℝ] E} (h : ∀ v, CAt 1 (fun u => A u v) t)
    {f : ℝ → ι → ℝ} {b : ι → ℝ}
    (df : HasDerivAt f b t) (z : f t = 0) :
    HasDerivAt (fun u => A u (f u)) (A t b) t := by
  classical
  have a : CAt 1 (fun u i => A u (Pi.single i 1)) t := contDiffAt_pi.mpr (fun _ => h _)
  have e (u) : col (fun i => A u (Pi.single i 1)) = A u := col_of _ (fun _ => rfl)
  simpa only [e, z, map_zero, zero_add] using run_col a.diff1.hasDerivAt df

lemma passAt (x dx : E) : ∃ f, f t = x ∧ HasDerivAt f dx t :=
  ⟨fun u => x + (u-t) • dx, by simp, by
    simpa using (((hasDerivAt_id' t).sub_const t).smul_const dx).const_add x⟩

end

/-! ## Stage derivatives and agreement of aligned coefficients -/

namespace Conductor
open scoped EO

variable {c : Config} {r : Conductor c} {t : ℝ}

def scene (r : Conductor c) (t : ℝ) : Scene c :=
  ⟨r.f.data, r.g, r.v, t, r.frame t⟩

namespace Runs
variable (h : r.Runs t)
include h

lemma ok : Ok (c.N+3) (r.scene t) :=
  ⟨h.usable.good, h.valid, h.temporal, h.usable.reg, h.usable.data⟩

lemma dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Expr c E} {n : ℕ} (hf : Factors n F)
    (hr : Ok (n+1) (r.scene t))
    {w : ℝ → Voices c} {dw : Voices c} (hw : HasDerivAt w dw t) :
    HasDerivAt (fun u => F (r.scene u) (w u)) ((r.scene t).dt (w t) dw F) t := by
  exact hf.dtAlong hr (.here ((hasDerivAt_id' t).prodMk (h.motion.self_of_nhds.prodMk hw)))

lemma mu : (r.scene t).mu = r.mu t := by
  have d : HasDerivAt r.pose (r.scene t).z1.1 t := h.motion.self_of_nhds.fst
  have dc : HasDerivAt (fun u => (r.pose u).center) ((r.pose t).dt (r.scene t).z1.1 focus) t :=
    ((Run.here d).map ((center_reg h.valid).diff le_top)).der
  have de : HasDerivAt r.event _ t := ((Run.here (hasDerivAt_id' _)).cons (.here dc)).der
  rw [Conductor.mu, de.deriv]
  rfl

lemma stamp : PoseStamp.of r.pose t = (r.scene t).stamp := by
  have d : ∀ᶠ u in 𝓝 t, deriv r.pose u = (r.scene u).z1.1 :=
    h.motion.mono fun _ hu => HasDerivAt.deriv hu.fst
  have v : HasDerivAt (fun u => (r.scene u).z1) (r.scene t).z2 t :=
    h.dt Factors.z1 (h.ok.lower (by enat_omega)) (hasDerivAt_const _ 0)
  have a : HasDerivAt (deriv r.pose) (r.scene t).z2.1 t :=
    HasDerivAt.congr_of_eventuallyEq v.fst d
  exact Prod.ext rfl (Prod.ext d.self_of_nhds a.deriv)

lemma aligned (x : X 3) : r.aligned (X.cons t x) = (r.scene t).aligned x := by
  rw [aligned_eq]
  have q : CAt 2 r.pose t := (h.frame_reg.lower (by enat_omega)).fst
  unfold Conductor.aligned Wave.LinearEq.align Conductor.phi
  rw [PoseStamp.snap_of x q h.valid, h.stamp]
  simp only [chart, X.cons_zero, X.tail_cons]
  rfl

lemma mix_R (p : Column) (i : Fin 2) : mix (r.scene t).R p i = r.axialE t (p i) := by
  change mix (indicial r.v ((r.scene t).aligned focus)) _ _ = _
  rw [← h.aligned]
  rfl

lemma right (n : Node c) (p : Column) (i : Fin 2) :
    (r.scene t).right n p i =
      (r.shift t + r.v.κ * n.word.gain r.v) • p i + col p (tt r.v.ω (Pi.single i 1)) := by
  change col p ((r.v.κ * (m r.v + n.word.gain r.v)) • Pi.single i 1 +
    tt r.v.ω (Pi.single i 1)) + (r.scene t).mu • p i = _
  rw [h.mu, map_add, map_smul, col_single, shift, mul_add, add_smul, add_smul, add_smul]
  abel

end Runs

/-! ## Transport, including the leading column -/

/-- Prescribed column derivative (once-transported column minus input drift). -/
def target (r : Conductor c) (t : ℝ) (w : Voices c) (n : Node c) : Column :=
  table c (r.scene t) w n - (r.scene t).right n ((r.scene t).C w n)

/-- Natural column derivative at homogeneous level, including right input drift. -/
def drift (r : Conductor c) (t : ℝ) (g : ℝ) (p : Column) : Column := fun i =>
  r.shiftedE t (p i) - (r.v.κ*g) • p i - col p (tt r.v.ω (Pi.single i 1))

lemma drift_col (r : Conductor c) (t g : ℝ) (p : Column) (x : X 2) :
    col (r.drift t g p) x =
      r.shiftedE t (col p x) - (r.v.κ*g) • col p x - col p (tt r.v.ω x) := by
  let f : X 2 →ₗ[ℝ] Ten ℝ :=
    (r.shiftedE t).toLinearMap.comp (col p) - (r.v.κ*g) • col p - (col p).comp (tt r.v.ω)
  rw [col_of f]
  · rfl
  · simp [drift, f, col_single]

def gaugeL (r : Conductor c) (t : ℝ) := (Raw.symJ_linear (r.metric t) (r.cov t)).mk' _
def lorenzL (r : Conductor c) (t : ℝ) := (Raw.symC_linear (invTen (r.metric t)) (r.cov t)).mk' _
def projectL (r : Conductor c) (t : ℝ) := (Frame.project_linear (r.frame t) (r.metric t)).mk' _

def base (r : Conductor c) (t : ℝ) (w : Voices c) : Column := (r.scene t).C w (root c)

lemma base_eq (r : Conductor c) (t : ℝ) (w : Voices c) :
    r.base t w = Source.column (r.metric t) (r.frame t, w) (root c) := by rw [column_eq]; rfl

lemma base_sub (r : Conductor c) (t : ℝ) (w v : Voices c) (i : Fin 2) :
    r.base t w i - r.base t v i = r.gaugeL t (w.lead i - v.lead i) := by
  rw [base_eq, base_eq, column_root, column_root, map_sub]
  dsimp only [lead]
  rw [add_sub_add_left_eq_sub]
  rfl

def baseFixed (r : Conductor c) (t : ℝ) (w : Voices c) : Column :=
  (r.scene t).dt w 0 (fun s u => s.C u (root c))

namespace Runs
open scoped Est
variable (h : r.Runs t)
include h

lemma target_eq (w : Voices c) (n : Node c) :
    r.target t w n =
      r.drift t (n.word.gain r.v) ((r.scene t).C w n) -
      (r.scene t).d⁻¹ • parentTerm (table c) (r.scene t) w n := by
  unfold target
  conv_lhs => rw [table_eq]
  apply funext; intro i
  dsimp only [step, Pi.sub_apply, Pi.smul_apply]
  rw [h.mix_R, h.right, add_smul, drift, shiftedE]
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply]
  abel

lemma target_root (w : Voices c) :
    r.target t w (root c) = r.drift t 0 (r.base t w) := by
  rw [h.target_eq]
  change r.drift t 0 (r.base t w) - _ • (0 : Column) = _
  rw [smul_zero, sub_zero]

lemma base_fixed (w : Voices c) :
    HasDerivAt (fun u => r.base u w) (r.baseFixed t w) t :=
  h.dt (n := 0) (C_note.eval (root c)).1 (h.ok.lower (by enat_omega)) (hasDerivAt_const ..)

lemma base_lorenz (w : Voices c) (x : X 2) :
    r.lorenzL t (col (r.base t w) x) = 0 := by
  rw [base_eq]
  exact symC_liftColumn (s := (r.frame t, w)) h.valid h.temporal x

lemma base_project (w : Voices c) (x : X 2) :
    r.projectL t (col (r.base t w) x) = x := by
  rw [base_eq]
  exact project_liftColumn (s := (r.frame t, w)) h.valid h.temporal x

lemma lorenz_reg (v : Ten ℝ) : CAt 1 (fun u => r.lorenzL u v) t :=
  RootCalc.symC (RootCalc.inv (h.metric_reg.lower (by enat_omega)) h.temporal)
    h.cov_reg contDiffAt_const

lemma project_reg (v : Ten ℝ) : CAt 1 (fun u => r.projectL u v) t := by
  have p : CAt 1 (fun u => (r.frame u, r.metric u, v)) t := by
    have := h.frame_reg; have := h.metric_reg; est
  exact p.thenPost ((Frame.smooth_project h.valid h.temporal v).lower le_top)

/-- At fixed voices, the discrepancy with the prescribed derivative is pure gauge.

Thus it equals gauge symbol × leading velocity: that velocity was defined to be
the gauge readout on exactly this discrepancy. -/
lemma discrepancy (w : Voices c) (i : Fin 2) :
    r.target t w (root c) i - r.baseFixed t w i =
      r.gaugeL t ((Kernel.velocity (r.scene t) w).lead i) := by
  let D := r.target t w (root c) i - r.baseFixed t w i
  let e : X 2 := Pi.single i 1
  let v := tt r.v.ω e
  obtain ⟨x, xe, dx⟩ := passAt (t := t) e v
  let z := col (r.base t w) e
  obtain ⟨y, yc, dy⟩ := passAt (t := t) z (r.shiftedE t z)
  -- Difference between true axial motion y and the fixed-voices lift of polarization x
  have d : HasDerivAt (fun u => y u - col (r.base u w) (x u)) D t := by
    refine (dy.sub (run_col (h.base_fixed w) dx)).congr_deriv ?_
    unfold D z v e
    rw [xe, col_single, col_single, h.target_root, drift, mul_zero, zero_smul]
    abel
  have hit : y t - col (r.base t w) (x t) = 0 := by rw [yc, xe]; exact sub_self z

  have dy : HasDerivAt y (r.shiftedE t (y t) + (0:ℝ) • y t) t := by rwa [yc, zero_smul, add_zero]
  have yl : r.lorenz t (y t) = 0 := by rw [yc]; exact h.base_lorenz ..
  have yp : r.project t (y t) = e := by rw [yc]; exact h.base_project ..
  have dl := h.lorenz_deriv dy
  rw [yl, map_zero, smul_zero, add_zero] at dl
  have dp := h.project_deriv dy yl
  rw [yp, zero_smul, add_zero] at dp
  have l : r.lorenzL t D = 0 := by
    apply (run_linear_zero h.lorenz_reg d hit).unique
    exact dl.congr_of_eventuallyEq (h.eventually.mono fun _ hu => by
      dsimp only
      rw [map_sub, hu.base_lorenz, sub_zero]
      rfl)
  have p : r.projectL t D = 0 := by
    apply (run_linear_zero h.project_reg d hit).unique
    rw [← sub_self v]
    exact (dp.sub dx).congr_of_eventuallyEq (h.eventually.mono fun _ hu => by
      dsimp only
      rw [map_sub, hu.base_project]
      rfl)
  exact Frame.is_gauge h.valid h.temporal l p

lemma gauge_reg (y : X 4) : CAt 1 (fun u => r.gaugeL u y) t :=
  RootCalc.symJ (h.metric_reg.lower (by enat_omega)) h.cov_reg contDiffAt_const

/-- Leading velocity enforces exact column transport. -/
lemma base_deriv {w : ℝ → Voices c}
    (hw : HasDerivAt w (Kernel.velocity (r.scene t) (w t)) t) :
    HasDerivAt (fun u => r.base u (w u)) (r.drift t 0 (r.base t (w t))) t := by
  rw [← h.target_root]
  apply hasDerivAt_pi.mpr
  intro i
  have dy : HasDerivAt (fun u => (w u).lead i) ((Kernel.velocity (r.scene t) (w t)).lead i) t :=
    hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hw _
  have d := run_linear_zero h.gauge_reg (dy.sub_const ((w t).lead i)) (sub_self _)
  simp_rw [← base_sub] at d
  rw [← h.discrepancy] at d
  simpa only [sub_add_cancel, Pi.add_def] using
    d.add (hasDerivAt_pi.mp (h.base_fixed (w t)) i)

/-- At the prescribed velocity every column realizes its target derivative. -/
lemma column_deriv {w : ℝ → Voices c}
    (hw : HasDerivAt w (Kernel.velocity (r.scene t) (w t)) t) (n : Node c) :
    HasDerivAt (fun u => (r.scene u).C (w u) n) (r.target t (w t) n) t := by
  by_cases hr : n = root c
  · subst n
    rw [h.target_root]
    exact h.base_deriv hw
  let p : Twig c := ⟨n, hr⟩
  have e (u) : (r.scene u).C (w u) n = (w u).high p := by
    rw [Scene.C, Kernel.column, dite_eq_right hr]
  rw [funext e]
  change HasDerivAt _ ((Kernel.velocity (r.scene t) (w t)).high p) t
  exact hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mpr fun _ => hasDerivAt_pi.mp hw _

end Runs

def voices (r : Conductor c) (t : ℝ) := (r.s t).2

lemma voice_eq (r : Conductor c) (t : ℝ) (w : Voices c) :
    voiceVel r.f r.g r.v t (r.frame t, w) = Kernel.velocity (r.scene t) w := by rfl

lemma Plays.voices (h : r.Plays t) :
    HasDerivAt r.voices (Kernel.velocity (r.scene t) (r.voices t)) t :=
  h.slots.snd

end Conductor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source
