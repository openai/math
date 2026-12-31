module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Smoothness of matrix operations

First the local `CAt` API (operations registered with `est` in `Core`), then
global smoothness facts for the operators themselves. Also includes
relative openness and convexity of the positive-definite cone.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
open scoped Accelerate

open Filter Topology

variable {d e f : ℕ} {k : ℕ∞}

section Smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {A : E → Mat d e}

namespace CAt

theorem mat_iff : CAt k A x ↔ ∀ i j, CAt k (fun y => A y i j) x := by
  simp only [CAt, contDiffAt_pi]

theorem entry (h : CAt k A x) (i j) : CAt k (fun y => A y i j) x :=
  mat_iff.mp h i j

theorem tp (h : CAt k A x) : CAt k (fun y => (A y).tp) x :=
  mat_iff.mpr fun i j => h.entry j i

theorem mm {B : E → Mat e f} (h : CAt k A x) (h' : CAt k B x) :
    CAt k (fun y => (A y).mm (B y)) x :=
  mat_iff.mpr fun i j =>
    ContDiffAt.sum fun l _ => (h.entry i l).mul (h'.entry l j)

theorem mv {v : E → X e} (h : CAt k A x) (h' : CAt k v x) :
    CAt k (fun y => (A y).mv (v y)) x :=
  contDiffAt_pi.mpr fun i =>
    ContDiffAt.sum fun j _ => (h.entry i j).mul (contDiffAt_pi.mp h' j)

theorem bil {u : E → X d} {v : E → X e}
    (h : CAt k A x) (hu : CAt k u x) (hv : CAt k v x) :
    CAt k (fun y => (A y).bil (u y) (v y)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((h.entry i j).mul (contDiffAt_pi.mp hu i)).mul (contDiffAt_pi.mp hv j)

variable {g : E → Mat d}

theorem pull (hg : CAt k g x) (h : CAt k A x) :
    CAt k (fun y => (g y).pull (A y)) x :=
  h.tp.mm (hg.mm h)

theorem tr (h : CAt k g x) :
    CAt k (fun y => (g y).tr) x :=
  ContDiffAt.sum fun i _ => h.entry i i

theorem det (h : CAt k g x) :
    CAt k (fun y => (g y).det) x := by
  simp only [Mat.det, Matrix.det_apply', Mat.toMatrix_apply]
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => h.entry (σ i) i)

theorem matInv (h : CAt k g x) (hne : (g x).det ≠ 0) :
    CAt k (fun y => (g y).inv) x := by
  refine mat_iff.mpr fun i j => ?_
  simp only [Mat.inv, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
    smul_eq_mul, Matrix.adjugate_apply]
  refine (h.det.inv hne).mul ?_
  let B : E → Mat d := fun y a b => (g y).toMatrix.updateRow j (Pi.single i 1) a b
  refine det (g := B) (mat_iff.mpr fun a b => ?_)
  by_cases hj : a = j
  · simp only [B, Matrix.updateRow_apply, ite_eq_left hj]
    exact contDiffAt_const
  · simp only [B, Matrix.updateRow_apply, ite_eq_right hj]
    exact h.entry a b

theorem trace {T : E → Mat d} (hg : CAt k g x) (hne : (g x).det ≠ 0)
    (ht : CAt k T x) : CAt k (fun y => (g y).trace (T y)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ((hg.matInv hne).entry i j).mul (ht.entry i j)

theorem pair {S T : E → Mat d} (hg : CAt k g x) (hne : (g x).det ≠ 0)
    (hs : CAt k S x) (ht : CAt k T x) :
    CAt k (fun y => (g y).pair (S y) (T y)) x :=
  have h := hg.matInv hne
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (((h.entry i a).mul (h.entry j b)).mul (hs.entry i j)).mul (ht.entry a b)

end CAt
end Smooth

namespace Mat

open scoped ContDiff

theorem smooth_det : ContDiff ℝ ∞ (det (d := d)) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.det (k := ⊤) contDiffAt_id

theorem smoothAt_inv {A : Mat d} (h : A.det ≠ 0) : CAt ⊤ Mat.inv A :=
  CAt.matInv (g := id) contDiffAt_id h

theorem continuous_det : Continuous (det (d := d)) := smooth_det.continuous

theorem continuousAt_inv {A : Mat d} (h : A.det ≠ 0) : ContinuousAt Mat.inv A :=
  (smoothAt_inv h).continuousAt

theorem smooth_tp : ContDiff ℝ ∞ (tp (d := d) (e := e)) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.tp (k := ⊤) contDiffAt_id

theorem smooth_mm : ContDiff ℝ ∞ (fun x : Mat d e × Mat e f => x.1.mm x.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.mm (k := ⊤) contDiffAt_fst contDiffAt_snd

theorem smooth_mv : ContDiff ℝ ∞ (fun x : Mat d e × X e => x.1.mv x.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.mv (k := ⊤) contDiffAt_fst contDiffAt_snd

theorem smooth_pull : ContDiff ℝ ∞ (fun x : Mat d × Mat d e => x.1.pull x.2) :=
  contDiff_iff_contDiffAt.mpr fun _ => CAt.pull (k := ⊤) contDiffAt_fst contDiffAt_snd

theorem smooth_bil : ContDiff ℝ ∞ (fun x : Mat d e × X d × X e => x.1.bil x.2.1 x.2.2) :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    CAt.bil (k := ⊤) contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd

theorem isClosed_symm : IsClosed {g : Mat d | g.Symm} := by
  simp only [symm_iff_tp]
  exact isClosed_eq smooth_tp.continuous continuous_id

theorem isOpen_det : IsOpen {g : Mat d | g.det ≠ 0} :=
  isOpen_ne_fun continuous_det continuous_const

namespace PosDef

variable {g : Mat d}

/-- Uniform coercivity, even for nearby not-necessarily-symmetric forms. -/
theorem eventually_bound (h : g.PosDef) :
    ∃ c > (0 : ℝ), ∀ᶠ g' in 𝓝 g, ∀ x : X d, c * ‖x‖^2 ≤ g'.bil x x := by
  -- Get a strict lower bound near `g`, uniform on the unit sphere by compactness.
  have hS : ∀ᶠ p in 𝓝 ((0 : ℝ), g), ∀ x ∈ Metric.sphere 0 1, p.1 < p.2.bil x x := by
    refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun x hx => ?_
    have hb : Continuous (fun z : (ℝ × Mat d) × X d => z.1.2.bil z.2 z.2) :=
      smooth_bil.continuous.comp (f := fun z : (ℝ × Mat d) × X d => (z.1.2, z.2, z.2))
        (continuous_fst.snd.prodMk (continuous_snd.prodMk continuous_snd))
    exact (continuous_fst.fst.tendsto _).eventually_lt (hb.tendsto _)
      (h.pos _ (Metric.ne_of_mem_sphere hx one_ne_zero))
  obtain ⟨c, hc, he⟩ := ((frequently_gt_nhds 0).and_eventually hS.curry_nhds).exists
  refine ⟨c, hc, he.mono fun g' hg' x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  apply (le_div_iff₀ (pow_pos hn 2)).mp
  calc
    c ≤ g'.bil (‖x‖⁻¹ • x) (‖x‖⁻¹ • x) := (hg' _ (by simp [norm_smul, hn.ne'])).le
    _ = g'.bil x x / ‖x‖^2 := by
      rw [bil_smul_left, bil_smul_right, smul_eq_mul, smul_eq_mul,
        div_eq_inv_mul, ← inv_pow, sq, mul_assoc]

theorem eventually (h : g.PosDef) : ∀ᶠ g' in 𝓝 g, g'.Symm → g'.PosDef := by
  obtain ⟨c, hc, he⟩ := h.eventually_bound
  exact he.mono fun g' h' hs =>
    ⟨hs, fun x hx => lt_of_lt_of_le (mul_pos hc (pow_pos (norm_pos_iff.mpr hx) _)) (h' x)⟩

end PosDef

theorem convex_posDef : Convex ℝ {g : Mat d | g.PosDef} :=
  convex_iff_forall_pos.mpr fun _ hg _ hh _ _ ha hb _ =>
    (PosDef.smul hg ha).add (PosDef.smul hh hb)

end Mat

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
