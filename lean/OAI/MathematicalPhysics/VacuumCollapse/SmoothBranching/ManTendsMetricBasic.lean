module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManTendsMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal

/-!
## Convergence of Christoffels and curvature

We include versions with a parameter (e.g., `TendsCAt.riemann_slice`). Symmetry
of the metric isn't needed. We also record implications of scaling and translation
for `Coord.window`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Filter
open scoped ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

open SmoothBranching.Extensions

variable {ι : Type*} {l : Filter ι} {n : ℕ} {k m : ℕ∞ω}

namespace Coord

/-- Compute Christoffels from metric and its partial derivatives. -/
def christAlg (p : Mat n n × (Fin n → Mat n n)) : T3 n :=
  fun i j k => 2⁻¹ * ∑ l, p.1⁻¹ i l * (p.2 j k l + p.2 k j l - p.2 l j k)

lemma contDiffAt_christAlg {p : Mat n n × (Fin n → Mat n n)} (hd : p.1.det ≠ 0) :
    ContDiffAt ℝ k christAlg p := by
  have h i j u : ContDiffAt ℝ k (fun q => q.2 i j u) p :=
    (contDiffAt_pi.mp contDiffAt_id.snd i).matrix_elem j u
  simp only [contDiffAt_pi]
  exact fun i j k => contDiffAt_const.mul (ContDiffAt.sum fun l _ =>
    ((contDiffAt_id.fst.matrix_inv hd).matrix_elem i l).mul
      (((h _ _ _).add (h _ _ _)).sub (h _ _ _)))

/-- Apply tensor of Christoffel shape to two vectors. -/
def applyAlg (p : T3 n × V n × V n) : V n :=
  fun i => ∑ j, ∑ k, p.1 i j k * p.2.1 j * p.2.2 k

lemma contDiff_applyAlg : ContDiff ℝ k (applyAlg (n := n)) := by
  refine contDiff_pi.mpr fun i => ContDiff.sum fun j _ => ContDiff.sum fun u _ => ?_
  exact ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) j) u).mul
    (contDiff_pi.mp contDiff_snd.fst j)).mul (contDiff_pi.mp contDiff_snd.snd u)

end Coord

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma TendsCAt.pd_slice {α F : Type*} [Fintype α] [DecidableEq α]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ι → (α → ℝ) × E → F} {g : (α → ℝ) × E → F} {p}
    (h : TendsCAt m l f g p) (j : α) (hm : k + 1 ≤ m) :
    TendsCAt k l (fun i q => pd j (fun x => f i (x, q.2)) q.1)
      (fun q => pd j (fun x => g (x, q.2)) q.1) p :=
  (h.fderiv1 hm).clm_apply tendsCAt_fixed

lemma TendsCAt.matrix_elem {α β : Type*} [Fintype α] [Fintype β]
    {f : ι → E → Matrix α β ℝ} {g : E → Matrix α β ℝ} {x}
    (h : TendsCAt m l f g x) (i : α) (j : β) :
    TendsCAt m l (fun u x => f u x i j) (fun x => g x i j) x :=
  h.post (contDiffAt_id.matrix_elem i j)

namespace TendsCAt
open Coord

variable {f : ι → V n × E → Mat n n} {g : V n × E → Mat n n} {p : V n × E}
  (h : TendsCAt m l f g p)
include h

lemma christ_slice (hm : k + 1 ≤ m) (hd : (g p).det ≠ 0) :
    TendsCAt k l (fun i q => christ (fun x => f i (x, q.2)) q.1)
      (fun q => christ (fun x => g (x, q.2)) q.1) p := by
  have hg := (h.of_le ((self_le_add_right _ _).trans hm)).prodMk (pi fun j => h.pd_slice j hm)
  exact hg.post (contDiffAt_christAlg hd)

lemma riemannUp_slice (hm : k + 2 ≤ m) (hd : (g p).det ≠ 0) :
    TendsCAt k l (fun i q => riemannUp (fun x => f i (x, q.2)) q.1)
      (fun q => riemannUp (fun x => g (x, q.2)) q.1) p := by
  have hc := h.christ_slice (k := k + 1) (by rwa [add_assoc]) hd
  have c u v w := (((hc.of_le (self_le_add_right _ _)).apply u).apply v).apply w
  have d i u v w := (((hc.pd_slice i le_rfl).apply u).apply v).apply w
  refine pi fun i => pi fun j => pi fun k => pi fun l => ?_
  exact ((d _ _ _ _).sub (d _ _ _ _)).add (sum fun a _ =>
    ((c _ _ _).mul (c _ _ _)).sub ((c _ _ _).mul (c _ _ _)))

lemma riemann_slice (hm : k + 2 ≤ m) (hd : (g p).det ≠ 0) :
    TendsCAt k l (fun i q => riemann (fun x => f i (x, q.2)) q.1)
      (fun q => riemann (fun x => g (x, q.2)) q.1) p := by
  have hu := h.riemannUp_slice hm hd
  refine pi fun i => pi fun j => pi fun k => pi fun l => sum fun a _ => ?_
  exact ((h.of_le ((self_le_add_right _ _).trans hm)).matrix_elem i a).mul
    ((((hu.apply a).apply j).apply k).apply l)

end TendsCAt

end Slice

section
variable {f : ι → V n → Mat n n} {g : V n → Mat n n} {x : V n}

open Coord

lemma TendsCAt.christ (h : TendsCAt m l f g x)
    (hm : k + 1 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => Coord.christ (f i)) (Coord.christ g) x :=
  (tendsCAt_id.prodMk (tendsCAt_fixed (c := (0 : ℝ)))).andThen
    (h.fst'.christ_slice hm hd)

lemma TendsCAt.riemannUp (h : TendsCAt m l f g x)
    (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => Coord.riemannUp (f i)) (Coord.riemannUp g) x :=
  (tendsCAt_id.prodMk (tendsCAt_fixed (c := (0 : ℝ)))).andThen
    (h.fst'.riemannUp_slice hm hd)

lemma TendsCAt.riemann (h : TendsCAt m l f g x)
    (hm : k + 2 ≤ m) (hd : (g x).det ≠ 0) :
    TendsCAt k l (fun i => Coord.riemann (f i)) (Coord.riemann g) x :=
  (tendsCAt_id.prodMk (tendsCAt_fixed (c := (0 : ℝ)))).andThen
    (h.fst'.riemann_slice hm hd)

lemma TendsCAt.christApply (h : TendsCAt m l f g x)
    (hm : k + 1 ≤ m) (hd : (g x).det ≠ 0) (v w : V n) :
    TendsCAt k l (fun i p => Coord.christApply (f i) p.1 p.2.1 p.2.2)
      (fun p => Coord.christApply g p.1 p.2.1 p.2.2) (x, v, w) :=
  ((h.christ hm hd).fst'.prodMk tendsCAt_snd).post contDiff_applyAlg.contDiffAt

namespace Coord.TendsMetricAt
variable (h : TendsMetricAt m l f g x)
include h

lemma christ (hm : k + 1 ≤ m) :
    TendsCAt k l (fun i => Coord.christ (f i)) (Coord.christ g) x :=
  h.tends.christ hm h.metric.det_ne

lemma riemannUp (hm : k + 2 ≤ m) :
    TendsCAt k l (fun i => Coord.riemannUp (f i)) (Coord.riemannUp g) x :=
  h.tends.riemannUp hm h.metric.det_ne

lemma riemann (hm : k + 2 ≤ m) :
    TendsCAt k l (fun i => Coord.riemann (f i)) (Coord.riemann g) x :=
  h.tends.riemann hm h.metric.det_ne

lemma christApply (hm : k + 1 ≤ m) (v w : V n) :
    TendsCAt k l (fun i p => Coord.christApply (f i) p.1 p.2.1 p.2.2)
      (fun p => Coord.christApply g p.1 p.2.1 p.2.2) (x, v, w) :=
  h.tends.christApply hm h.metric.det_ne v w

end Coord.TendsMetricAt
end

namespace Coord

variable (g : V 4 → Mat 4 4) (a : ℝ) {L : ℝ}

private lemma window_eq :
    window g a L = (L ^ 2)⁻¹ • (fun x => g (x + tx a 0)) := by
  funext x
  rw [window, add_comm _ x]
  rfl

lemma christ_window (hL : L ≠ 0) (x : V 4) :
    christ (window g a L) x = christ g (tx a 0 + x) := by
  rw [window_eq, christ_smul (by simp [hL]), christ_comp_add_right, add_comm _ x]

lemma riemann_window (hL : L ≠ 0) (x : V 4) :
    riemann (window g a L) x = (L ^ 2)⁻¹ • riemann g (tx a 0 + x) := by
  rw [window_eq, riemann_smul (by simp [hL]), Pi.smul_apply, riemann_comp_add_right, add_comm _ x]

lemma isMetricAt_window (hL : L ≠ 0) (x : V 4) :
    IsMetricAt k (window g a L) x ↔ IsMetricAt k g (tx a 0 + x) := by
  have hL₂ : (L ^ 2)⁻¹ ≠ 0 := by simp [hL]
  rw [window_eq, add_comm _ x]
  constructor
  · intro h
    have h' := h.smul (inv_ne_zero hL₂)
    rw [inv_smul_smul₀ hL₂] at h'
    rw [← add_neg_cancel_right x (tx a 0)] at h'
    simpa only [neg_add_cancel_right] using h'.comp_add_right
  · exact fun h => h.comp_add_right.smul hL₂

end Coord

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
