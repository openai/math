module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Mat
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Rank tests for affine holonomy

The connection curvature and its vertical derivatives yield a sequence
of matrices in the Lie algebra. Lie-spanning at a point is detected by
nonvanishing of one of our tests, the volumes of 5-tuples of Lie words in
that sequence. Here we prove this algebraic statement, as well as covariance
and regularity of the tests; in particular they inherit sectorial
quasianalyticity.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol

open Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator

section Jets

/-!
## Curvature jet calculations

* `rate`: Maurer-Cartan form. `vel` is rate in the first coordinate.
* Vertical derivatives (`jet`).
* Tangency, calculus, gauge covariance.
-/

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M N : Plane → Mat} {z : Plane}

section Rate

/-- Logarithmic derivative as a linear map. -/
def rate (f : E → Mat) (x : E) : E →L[ℝ] Mat :=
  ContinuousLinearMap.mul ℝ Mat (f x)⁻¹ ∘L (fderiv ℝ f x)

variable {f g : E → Mat} {x : E}

lemma rate_apply (f : E → Mat) (x v : E) :
    rate f x v = (f x)⁻¹ * (fderiv ℝ f x) v := rfl

lemma vel_rate (M : Plane → Mat) (z : Plane) :
    vel M z = rate M z (1, 0) := rfl

lemma rate_congr (h : f =ᶠ[𝓝 x] g) : rate f x = rate g x := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [rate_apply, rate_apply, h.self_of_nhds, h.fderiv_eq]

lemma rate_comp {f : F → Mat} {u : E → F} {v : E} {w : F}
    (hf : DifferentiableAt ℝ f (u x)) (hu : Dx x v u w) :
    rate (f ∘ u) x v = rate f (u x) w :=
  congrArg ((f (u x))⁻¹ * ·) ((Dx.fderiv hf _).comp hu).eq

lemma rate_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (uf : UnitMat (f x)) (ug : UnitMat (g x)) (v : E) :
    rate (fun y => f y * g y) x v =
      adj (g x)⁻¹ (rate f x v) + rate g x v := by
  have he : fderiv ℝ (fun y => f y * g y) x v =
      fderiv ℝ f x v * g x + f x * fderiv ℝ g x v :=
    ((Dx.fderiv hf v).mul (Dx.fderiv hg v)).eq
  simp only [rate_apply, he, adj_apply, ug.inv_inv, Matrix.mul_inv_rev, mul_add,
    mul_assoc, uf.inv_mul_cancel]

end Rate

/-! ### Differential tangency -/

lemma derivative_constant {x v : E} {f : E → F} {df : F}
    (h : Dx x v f df) (c : F) (he : ∀ᶠ y in 𝓝 x, f y = c) :
    df = 0 :=
  h.eq.symm.trans ((Dx.const x v c).congr_of_eventuallyEq he).eq

private lemma spin_dx_of_Dx {x v : E} {f : E → Mat} {df : Mat}
    (hd : Dx x v f df) (hf : ∀ᶠ y in 𝓝 x, Special (f y)) :
    HasSpin df 0 := by
  apply hasSpin_zero_iff.mpr
  intro i
  exact derivative_constant (hd.clm_comp (elem 2 i)) ((1 : Mat) 2 i)
    (hf.mono fun _ h => h.row i)

lemma tangent {x v : E} {f : E → Mat} {df : Mat}
    (hd : Dx x v f df) (hf : ∀ᶠ y in 𝓝 x, Special (f y)) (hx : f x = 1) :
    df ∈ lieSpace := by
  refine mem_lieSpace_iff.mpr ⟨spin_dx_of_Dx hd hf, ?_⟩
  have d (i j) : Dx x v (fun y => f y i j) (df i j) :=
    hd.clm_comp (elem i j)
  have h := derivative_constant
    (((d 0 0).mul (d 1 1)).sub ((d 0 1).mul (d 1 0))) 1
    (hf.mono fun y hy => (det_lin _).symm.trans hy.lin_det)
  simpa only [hx, Matrix.one_apply, ite_true, ite_false, show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 0 by decide, mul_one, one_mul, zero_mul, mul_zero, add_zero,
    sub_zero] using h

lemma rate_mem {x : E} {f : E → Mat} (hf : ∀ᶠ y in 𝓝 x, Special (f y)) (v : E) :
    rate f x v ∈ lieSpace := by
  by_cases hd : DifferentiableAt ℝ f x
  · have hx := hf.self_of_nhds
    exact tangent ((Dx.fderiv hd v).const_mul (f x)⁻¹)
      (hf.mono fun _ hy => hx.inv.mul hy) hx.unit.inv_mul
  rw [rate_apply, fderiv_zero_of_not_differentiableAt hd, zero_apply, mul_zero]
  exact lieSpace.zero_mem

lemma vel_mem (h : ∀ᶠ y in 𝓝 z, Special (M y)) :
    vel M z ∈ lieSpace :=
  rate_mem h _

/-! ### Vertical derivatives -/

lemma fderiv_mem [FiniteDimensional ℝ F] {x : E} {f : E → F} {D : Submodule ℝ F}
    (h : ∀ᶠ y in 𝓝 x, f y ∈ D) (v : E) :
    fderiv ℝ f x v ∈ D := by
  by_cases hd : DifferentiableAt ℝ f x
  · let : IsClosed (D : Set F) := D.closed_of_finiteDimensional
    apply (Submodule.Quotient.mk_eq_zero D).mp
    exact derivative_constant ((Dx.fderiv hd v).clm_comp D.mkQL) 0
      (h.mono fun _ hy => (Submodule.Quotient.mk_eq_zero D).mpr hy)
  rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]
  exact D.zero_mem

lemma jet_mem_of_vel {D : Submodule ℝ Mat}
    (h : ∀ᶠ y in 𝓝 z, vel M y ∈ D) (n : ℕ) :
    jet M n z ∈ D := by
  induction n generalizing z with
  | zero => exact fderiv_mem h _
  | succ n ih =>
    exact fderiv_mem (f := jet M n) (h.eventually_nhds.mono fun _ hy => ih hy) _

lemma jet_mem (h : ∀ᶠ y in 𝓝 z, Special (M y)) (n : ℕ) :
    jet M n z ∈ lieSpace :=
  jet_mem_of_vel (h.eventually_nhds.mono fun _ hy => vel_mem hy) n

lemma vel_congr (h : M =ᶠ[𝓝 z] N) : vel M z = vel N z :=
  DFunLike.congr_fun (rate_congr h) _

lemma dy_congr {f g : Plane → F} (h : f =ᶠ[𝓝 z] g) : dy f z = dy g z :=
  DFunLike.congr_fun h.fderiv_eq _

lemma jet_congr (h : M =ᶠ[𝓝 z] N) (n : ℕ) :
    jet M n z = jet N n z := by
  induction n generalizing z with
  | zero =>
    rw [jet, jet]
    exact dy_congr (h.eventuallyEq_nhds.mono fun _ hy => vel_congr hy)
  | succ n ih =>
    rw [jet, jet]
    exact dy_congr (h.eventuallyEq_nhds.mono fun _ hy => ih hy)

/-! ### Regularity -/

variable {m n : ℕ∞ω}

lemma contDiff_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {p : E × F} {f : E → F → G}
    (h : ContDiffAt ℝ n (Function.uncurry f) p) (hm : m + 1 ≤ n) (v : F) :
    ContDiffAt ℝ m (fun x : E × F => fderiv ℝ (f x.1) x.2 v) p := by
  have h' : ContDiffAt ℝ n
      (Function.uncurry (fun x : E × F => f x.1)) (p, p.2) :=
    h.comp (f := fun x => (x.1.1, x.2)) (p, p.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  exact (h'.fderiv (g := Prod.snd) contDiffAt_snd hm).clm_apply contDiffAt_const

section Param

variable {p : E × Plane} {M : E → Plane → Mat}

lemma contDiff_vel_param (hm : m + 1 ≤ m)
    (h : ContDiffAt ℝ m (Function.uncurry M) p) (hu : UnitMat (M p.1 p.2)) :
    ContDiffAt ℝ m (fun x => vel (M x.1) x.2) p := by
  unfold vel dx
  exact (UnitMat.contDiff_inv (f := Function.uncurry M) (x := p) hu h).mul
    (contDiff_partial h hm (1, 0))

lemma contDiff_jet_param (hm : m + 1 ≤ m)
    (h : ContDiffAt ℝ m (Function.uncurry M) p) (hu : UnitMat (M p.1 p.2)) (k : ℕ) :
    ContDiffAt ℝ m (fun x => jet (M x.1) k x.2) p := by
  induction k with
  | zero =>
    simp only [jet, dy]
    exact contDiff_partial (f := fun t => vel (M t)) (contDiff_vel_param hm h hu) hm _
  | succ k ih =>
    simp only [jet, dy]
    exact contDiff_partial (f := fun t => jet (M t) k) ih hm _

end Param

lemma contDiff_vel (hm : m + 1 ≤ m)
    (h : ContDiffAt ℝ m M z) (hu : UnitMat (M z)) :
    ContDiffAt ℝ m (vel M) z :=
  (contDiff_vel_param (M := fun _ : Plane => M) (p := (z, z)) hm
    (h.comp (f := Prod.snd) (z, z) contDiffAt_snd) hu).comp
      (f := fun x => (x, x)) z (contDiffAt_id.prodMk contDiffAt_id)

lemma contDiff_jet (hm : m + 1 ≤ m)
    (h : ContDiffAt ℝ m M z) (hu : UnitMat (M z)) (k : ℕ) :
    ContDiffAt ℝ m (jet M k) z :=
  (contDiff_jet_param (M := fun _ : Plane => M) (p := (z, z)) hm
    (h.comp (f := Prod.snd) (z, z) contDiffAt_snd) hu k).comp
      (f := fun x => (x, x)) z (contDiffAt_id.prodMk contDiffAt_id)

lemma analytic_vel (h : AnalyticAt ℝ M z) (hu : UnitMat (M z)) :
    AnalyticAt ℝ (vel M) z :=
  (contDiff_vel le_top h.contDiffAt hu).analyticAt

lemma analytic_jet (h : AnalyticAt ℝ M z) (hu : UnitMat (M z)) (k : ℕ) :
    AnalyticAt ℝ (jet M k) z :=
  (contDiff_jet le_top h.contDiffAt hu k).analyticAt

/-- Smooth, unit-valued at the point in question. Convenient to have
smoothness assumptions just at one point, not necessarily uniformly nearby. -/
structure Nice (M : Plane → Mat) (z : Plane) : Prop where
  smooth : ContDiffAt ℝ ∞ M z
  unit : UnitMat (M z)

lemma diff_eventually {f : E → F} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)).mono
    fun _ hy => hy.differentiableAt one_ne_zero

namespace Nice

lemma smooth_vel (h : Nice M z) : ContDiffAt ℝ ∞ (vel M) z :=
  contDiff_vel (by simp) h.smooth h.unit

lemma smooth_jet (h : Nice M z) (k : ℕ) : ContDiffAt ℝ ∞ (jet M k) z :=
  contDiff_jet (by simp) h.smooth h.unit k

lemma diff (h : Nice M z) : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ M y :=
  diff_eventually h.smooth

lemma units (h : Nice M z) : ∀ᶠ y in 𝓝 z, UnitMat (M y) :=
  h.smooth.continuousAt.eventually h.unit.eventually

end Nice

/-! ### Gauge covariance -/

private lemma vert_dy {f g : Plane → F} (L : F →L[ℝ] F) (d : F)
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z)
    (he : ∀ᶠ y in 𝓝 z.2, g (z.1, y) = L (f (z.1, y)) + d) :
    ∀ᶠ y in 𝓝 z.2, dy g (z.1, y) = L (dy f (z.1, y)) := by
  have ht : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually (diff_eventually hf), ht.eventually (diff_eventually hg),
    he.eventually_nhds] with y hf hg he
  have hv := (Dx.const y 1 z.1).prodMk (Dx.id y 1)
  have h := (((Dx.fderiv hf _).comp hv).clm_comp L).add_const d
  exact ((Dx.fderiv hg _).comp hv).eq.symm.trans (h.congr_of_eventuallyEq he).eq

lemma jet_of_vert_vel (hM : Nice M z) (hN : Nice N z) (L : Mat →L[ℝ] Mat) (d : Mat)
    (he : ∀ᶠ y in 𝓝 z.2, vel N (z.1, y) = L (vel M (z.1, y)) + d) (k : ℕ) :
    jet N k z = L (jet M k z) := by
  have : ∀ᶠ y in 𝓝 z.2, jet N k (z.1, y) = L (jet M k (z.1, y)) := by
    induction k with
    | zero =>
      simp only [jet]
      exact vert_dy L d hM.smooth_vel hN.smooth_vel he
    | succ k ih =>
      simp only [jet]
      exact vert_dy L 0 (hM.smooth_jet k) (hN.smooth_jet k)
        (ih.mono fun _ h => h.trans (add_zero _).symm)
  exact this.self_of_nhds

variable {a b : ℝ → Mat}

lemma vel_transform
    (hM : DifferentiableAt ℝ M z)
    (ha : DifferentiableAt ℝ a z.1) (hb : DifferentiableAt ℝ b z.2)
    (uM : UnitMat (M z)) (ua : UnitMat (a z.1)) (ub : UnitMat (b z.2))
    (he : ∀ᶠ u in 𝓝 z, N u = b u.2 * M u * a u.1) :
    vel N z = adj (a z.1)⁻¹ (vel M z) + rate a z.1 1 := by
  have dhb := hb.comp z differentiableAt_snd
  have dha := ha.comp z differentiableAt_fst
  rw [vel_rate, vel_rate, rate_congr he]
  have dh : DifferentiableAt ℝ (fun u => (b ∘ Prod.snd) u * M u) z :=
    ((Dx.fderiv dhb (1, 0)).mul (Dx.fderiv hM _)).diff
  refine (rate_mul dh dha (ub.mul uM) ua (1, 0)).trans ?_
  rw [rate_mul dhb hM ub uM,
    rate_comp hb (Dx.id z (1, 0)).snd, rate_comp ha (Dx.id z (1, 0)).fst]
  simp only [map_zero, zero_add, Function.comp_apply]

/-- Change of frames: right factor at the first vertex, left factor at
the second. -/
structure Change (M N : Plane → Mat) (a b : ℝ → Mat) (z : Plane) : Prop where
  first : ContDiffAt ℝ ∞ a z.1
  second : ContDiffAt ℝ ∞ b z.2
  unit_first : UnitMat (a z.1)
  unit_second : UnitMat (b z.2)
  eq : ∀ᶠ u in 𝓝 z, N u = b u.2 * M u * a u.1

lemma Change.nice (h : Change M N a b z) (hM : Nice M z) : Nice N z where
  smooth := (((h.second.comp z contDiffAt_snd).mul hM.smooth).mul
    (h.first.comp z contDiffAt_fst)).congr_of_eventuallyEq h.eq
  unit := h.eq.self_of_nhds.symm ▸ ((h.unit_second.mul hM.unit).mul h.unit_first)

lemma Change.jet_eq (h : Change M N a b z) (hM : Nice M z) (k : ℕ) :
    jet N k z = adj (a z.1)⁻¹ (jet M k z) := by
  refine jet_of_vert_vel hM (h.nice hM) _ (rate a z.1 1) ?_ k
  have ht : Tendsto (fun y => (z.1, y)) (𝓝 z.2) (𝓝 z) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [ht.eventually hM.diff, diff_eventually h.second, ht.eventually hM.units,
    h.second.continuousAt.eventually h.unit_second.eventually,
    ht.eventually h.eq.eventually_nhds]
    with y hd hb um ub he
  exact vel_transform hd (h.first.differentiableAt (by simp)) hb um h.unit_first ub he

end Jets

/-! ## Rank tests -/

open LieCoords (entry compose compose_entry compose_mem entry_compose)

/-- Formal Lie words. -/
inductive Probe where
  | leaf (n : ℕ)
  | bracket (u v : Probe)

def Probe.eval (v : ℕ → Mat) : Probe → Mat
  | .leaf n => v n
  | .bracket p q => eval v p * eval v q - eval v q * eval v p

abbrev Test := Fin 5 → Probe

/-- Columns in Lie coordinates. -/
def cols (v : Fin 5 → Mat) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j => entry (v j) i

section
variable {n : Type} [Fintype n] [DecidableEq n]

-- Keep kernel from unfolding large determinants in defeq.
opaque detData : { d : (Matrix n n ℝ) → ℝ // d = Matrix.det } := ⟨_, rfl⟩

def det' : Matrix n n ℝ → ℝ := detData.val

lemma det'_eq : det' (n := n) = Matrix.det := detData.property

end

def vol (v : Fin 5 → Mat) : ℝ := det' (cols v)

def score (τ : Test) (v : ℕ → Mat) : ℝ :=
  vol (fun j => (τ j).eval v)

/-- Rank test, using an opaque wrapper around the determinant. -/
def assay (τ : Test) (M : Plane → Mat) (z : Plane) : ℝ :=
  score τ (fun n => jet M n z)

private lemma analytic_det {n : Type} [Fintype n] [DecidableEq n] (M : n → n → ℝ) :
    AnalyticAt ℝ (fun v => det' (Matrix.of v)) M := by
  rw [det'_eq]
  have c : Continuous (fun v : n → n → ℝ => (Matrix.of v).det) :=
    (show Continuous (Matrix.of : (n → n → ℝ) ≃ _) from continuous_id).matrix_det
  let D : ContinuousMultilinearMap ℝ (fun _ : n => n → ℝ) ℝ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap, c⟩
  exact D.analyticAt

lemma analytic_vol (v : Fin 5 → Mat) : AnalyticAt ℝ vol v := by
  let L : (Fin 5 → Mat) →ₗ[ℝ] (Fin 5 → Fin 5 → ℝ) :=
    LinearMap.pi fun i => LinearMap.pi fun j =>
      LinearMap.proj i ∘ₗ entry ∘ₗ LinearMap.proj j
  exact (analytic_det _).comp (L.toContinuousLinearMap.analyticAt v)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ∞ω}

lemma contDiff_eval {x : E} {v : E → ℕ → Mat}
    (hv : ∀ k, ContDiffAt ℝ n (fun y => v y k) x) (u : Probe) :
    ContDiffAt ℝ n (fun y => u.eval (v y)) x := by
  induction u with
  | leaf k => exact hv k
  | bracket u w ih jh =>
      simp only [Probe.eval]
      exact (ih.mul jh).sub (jh.mul ih)

lemma contDiff_score {x : E} {v : E → ℕ → Mat}
    (hv : ∀ k, ContDiffAt ℝ n (fun y => v y k) x) (τ : Test) :
    ContDiffAt ℝ n (fun y => score τ (v y)) x :=
  (analytic_vol _).contDiffAt.comp x (contDiffAt_pi.mpr fun j => contDiff_eval hv (τ j))

lemma contDiff_assay {M : E → Plane → Mat} {p : E × Plane}
    (hn : n + 1 ≤ n) (h : ContDiffAt ℝ n (Function.uncurry M) p)
    (hu : UnitMat (M p.1 p.2)) (τ : Test) :
    ContDiffAt ℝ n (fun x => assay τ (M x.1) x.2) p :=
  contDiff_score (x := p) (v := fun x k => jet (M x.1) k x.2) (contDiff_jet_param hn h hu) τ

variable {M N : Plane → Mat} {z : Plane}

lemma assay_congr (he : M =ᶠ[𝓝 z] N) (τ : Test) :
    assay τ M z = assay τ N z :=
  congrArg (score τ) (funext (jet_congr he))

lemma qa_prod :
    qaNhds z = (𝓝[≥] (0 : ℝ)) ×ˢ 𝓝 z := by
  rw [← nhdsWithin_univ z, ← nhdsWithin_prod_eq]
  unfold qaNhds
  rw [Set.prod_univ]
  rfl

lemma assay_qa {m : ℕ} {Q : ℝ → Plane → Mat}
    (h : QA m (Function.uncurry Q) z) (hu : UnitMat (Q 0 z)) (τ : Test) :
    QA m (fun p => assay τ (Q p.1) p.2) z := by
  -- QA factorization; ordinary analytic dependence on the Watson parameter.
  obtain ⟨B, i, j, k, p, g, path, an, he⟩ := h
  have hu' : UnitMat (g (p 0, z)) := by
    have := he.self_of_nhdsWithin (show 0 ≤ (0 : ℝ) from le_rfl)
    exact (show Q 0 z = g (p 0, z) from this) ▸ hu
  refine ⟨B, i, j, k, p, fun x => assay τ (Function.curry g x.1) x.2, path,
    (contDiff_assay (M := Function.curry g) (p := (p 0, z))
      le_top an.contDiffAt hu' τ).analyticAt, ?_⟩
  rw [qa_prod] at he ⊢
  obtain ⟨r, hr, s, hs, he⟩ := eventually_prod_iff.mp he
  refine eventually_prod_iff.mpr ⟨_, hr, _, hs.eventually_nhds, ?_⟩
  exact fun {t} ht {_} hz => assay_congr (hz.mono fun _ hy => he ht hy) τ

/-! ### Detecting Lie span -/

variable {D : Submodule ℝ Mat} {v w : ℕ → Mat}

lemma eval_mem (hD : LieClosed D) (h : ∀ n, v n ∈ D) (u : Probe) :
    u.eval v ∈ D := by
  induction u with
  | leaf n => exact h n
  | bracket p q ih jh => exact hD ih jh

private lemma lieClosed_eval (v : ℕ → Mat) :
    LieClosed (Submodule.span ℝ (range (Probe.eval v))) := by
  let D := Submodule.span ℝ (range (Probe.eval v))
  let mul := LinearMap.mul ℝ Mat
  let bracket := mul - mul.flip
  intro a b ha hb
  change b ∈ D.comap (bracket a)
  refine Submodule.span_le.mpr ?_ hb
  rintro _ ⟨q, rfl⟩
  change a ∈ D.comap (bracket.flip (q.eval v))
  refine Submodule.span_le.mpr ?_ ha
  rintro _ ⟨p, rfl⟩
  exact show (Probe.bracket p q).eval v ∈ D from Submodule.subset_span (mem_range_self _)

private lemma det'_ne {n : Type} [Fintype n] [DecidableEq n] (a : Matrix n n ℝ) :
    det' a ≠ 0 ↔ Submodule.span ℝ (range a.col) = ⊤ := by
  rw [det'_eq, ← isUnit_iff_ne_zero, ← a.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit, ← a.range_mulVecLin, LinearMap.range_eq_top]
  rfl

private lemma vol_ne (v : Fin 5 → Mat) :
    vol v ≠ 0 ↔ Submodule.span ℝ (range (entry ∘ v)) = ⊤ :=
  det'_ne (cols v)

lemma spans_of_score_ne (τ : Test) (he : score τ v ≠ 0) : Spans v := by
  intro D hD hL h
  have hC : ⊤ ≤ D.comap compose := by
    rw [← (vol_ne _).mp he]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    have hj := eval_mem hL h (τ j)
    change compose (entry _) ∈ D
    rwa [compose_entry (hD hj)]
  intro a ha
  rw [← compose_entry ha]
  exact hC (x := entry a) trivial

private lemma select_five (w : Probe → Fin 5 → ℝ)
    (h : Submodule.span ℝ (range w) = ⊤) :
    ∃ τ : Test, Submodule.span ℝ (range (w ∘ τ)) = ⊤ := by
  obtain ⟨b, hb, he, li⟩ := exists_linearIndependent ℝ (range w)
  let B := Module.Basis.mk li (by rw [Subtype.range_val, he, h])
  let e := (Pi.basisFun ℝ (Fin 5)).indexEquiv B
  choose τ hτ using (fun i => hb (e i).property)
  exact ⟨τ, by rw [show w ∘ τ = Subtype.val ∘ e from funext hτ, e.surjective.range_comp,
    Subtype.range_val, he, h]⟩

lemma Spans.exists_score (h : Spans v) (hm : ∀ n, v n ∈ lieSpace) :
    ∃ τ : Test, score τ v ≠ 0 := by
  have hs : lieSpace ≤ Submodule.span ℝ (range (Probe.eval v)) := by
    refine h _ (Submodule.span_le.mpr ?_) (lieClosed_eval _) fun n =>
      Submodule.subset_span ⟨.leaf n, rfl⟩
    rintro _ ⟨p, rfl⟩
    exact eval_mem lieClosed_lieSpace hm p
  have he : Submodule.span ℝ (range (entry ∘ Probe.eval v)) = ⊤ := by
    rw [range_comp, ← Submodule.map_span]
    exact top_unique fun j _ => ⟨_, hs (compose_mem j), entry_compose j⟩
  obtain ⟨τ, hτ⟩ := select_five _ he
  exact ⟨τ, (vol_ne _).mpr hτ⟩

/-- The tests are separately homogeneous in each jet. -/
lemma score_ne_of_smul (τ : Test) (h : ∀ n, ∃ c : ℝ, v n = c • w n)
    (hv : score τ v ≠ 0) :
    score τ w ≠ 0 := by
  have hp (p : Probe) : ∃ c : ℝ, p.eval v = c • p.eval w := by
    induction p with
    | leaf n => exact h n
    | bracket p q ih jh =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, hd⟩ := jh
      refine ⟨c * d, ?_⟩
      rw [Probe.eval, Probe.eval, hc, hd, smul_mul_assoc, mul_smul_comm,
        mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul, smul_sub]
  unfold score at *
  rw [vol_ne] at hv ⊢
  apply top_unique
  rw [← hv]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  obtain ⟨c, hc⟩ := hp (τ j)
  simp only [Function.comp_apply, hc, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-! ### Covariance -/

variable {g h : Mat} {k : ℝ}
open LinearMap

/-- Adjoint action in Lie coordinates. -/
def adjCoord (g : Mat) : Module.End ℝ (Fin 5 → ℝ) :=
  entry ∘ₗ (adj g).toLinearMap ∘ₗ compose

private lemma coord_entry (g : Mat) {a : Mat} (ha : a ∈ lieSpace) :
    adjCoord g (entry a) = entry (adj g a) := by
  change entry (adj g (compose (entry a))) = _
  rw [compose_entry ha]

/-- Determinant of adjoint. -/
def adjDet (g : Mat) : ℝ := det' (toMatrix' (adjCoord g))

private lemma det'_one {n : Type} [Fintype n] [DecidableEq n] :
    det' (n := n) 1 = 1 := by rw [det'_eq, Matrix.det_one]

private lemma det'_mul {n : Type} [Fintype n] [DecidableEq n] (a b : Matrix n n ℝ) :
    det' (a * b) = det' a * det' b := by rw [det'_eq, Matrix.det_mul]

lemma adjDet_one : adjDet 1 = 1 := by
  have : adjCoord 1 = LinearMap.id := LinearMap.ext fun v => by
    change entry (adj 1 (compose v)) = v
    rw [adj_one, entry_compose]
  rw [adjDet, this, toMatrix'_id, det'_one]

lemma adjDet_mul (hg : UnitMat g) (hs : HasSpin g k) (h : Mat) :
    adjDet (h * g) = adjDet h * adjDet g := by
  have : adjCoord (h * g) = adjCoord h ∘ₗ adjCoord g := LinearMap.ext fun v => by
    change entry (adj (h * g) (compose v)) = adjCoord h (entry (adj g (compose v)))
    rw [adj_mul, coord_entry h (hs.adj_mem hg (compose_mem v))]
  rw [adjDet, this, toMatrix'_comp, det'_mul]
  rfl

lemma adjDet_ne (hg : UnitMat g) (hs : HasSpin g k) :
    adjDet g ≠ 0 :=
  right_ne_zero_of_mul (by rw [← adjDet_mul hg hs g⁻¹, hg.inv_mul, adjDet_one]; exact one_ne_zero)

lemma vol_adj (g : Mat) {v : Fin 5 → Mat} (hv : ∀ j, v j ∈ lieSpace) :
    vol (fun j => adj g (v j)) = adjDet g * vol v := by
  unfold vol adjDet
  rw [← det'_mul]
  apply congrArg det'
  apply Matrix.ext_col
  intro j
  exact ((toMatrix'_mulVec _ (entry (v j))).trans (coord_entry g (hv j))).symm

private lemma eval_adj (hg : UnitMat g) (v : ℕ → Mat) (u : Probe) :
    u.eval (fun n => adj g (v n)) = adj g (u.eval v) := by
  induction u with
  | leaf => rfl
  | bracket p q ih jh => rw [Probe.eval, ih, jh, Probe.eval, hg.adj_bracket]

lemma score_adj (hg : UnitMat g) (hv : ∀ n, v n ∈ lieSpace) (τ : Test) :
    score τ (fun n => adj g (v n)) = adjDet g * score τ v := by
  simp only [score, eval_adj hg]
  exact vol_adj g fun _ => eval_mem lieClosed_lieSpace hv _

lemma Change.assay_eq {a b : ℝ → Mat} (hc : Change M N a b z)
    (h : ContDiffAt ℝ ∞ M z) (hs : ∀ᶠ u in 𝓝 z, Special (M u)) (τ : Test) :
    assay τ N z = adjDet ((a z.1)⁻¹) * assay τ M z := by
  simp only [assay, hc.jet_eq ⟨h, hs.self_of_nhds.unit⟩]
  exact score_adj hc.unit_first.inv (jet_mem hs) τ

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol
