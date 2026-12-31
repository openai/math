module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SphereField.ManODESphere
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Light cone transfer in one period

This file is the interface for the local (one block) estimates used in the
angular observation law. The block runs forward from seam `n + 1` to seam `n`
in the E chamber. Its log multiplier at initial angle x is the integral of
`Slab.coeff` along the angular flow on the horizon there.

* Upper: a causal path staying sufficiently close on the pre side has at
  most the height growth predicted by the multiplier, with arbitrarily
  small slack. Moreover the square of its final angular error (relative to
  the horizon flow) is at most a constant times its initial height.

Method: like Al2.4 for the other side, use the quadratic velocity cost in
the sliced Lorentz cone. The proof of the upper bound constructs a barrier,
measuring squared angular error along the path and height, so needs only
monotonicity of temporal functions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Set Filter World
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix

/-!
## Transverse growth along a radial horizon

Polar coordinates and a formula for the instantaneous contact rate, used to
estimate arrival gaps (Ao). We work in the E chamber with the time function
and *unscaled* radial displacement from the actual null graph.

For a block (time `[0,T]`), `Slab` collects metric, graph and angular field;
`Slab.coeff q` at `q = (t,x)` is defined below by differentiating a single
metric coefficient in polar coordinates with moving radial origin. See also
Aj1.1 on the corresponding ellipsoid support derivative.
-/

/-- Coordinates `(t,x,y)` with height `y` **positive on the pre side**. -/
def point (h : RadGraph) (t : ℝ) (x : V 3) (y : ℝ) : V 4 :=
  tx t ((h.r (t, x) - y) • x)

lemma point_neg_gap (h : RadGraph) (p : V 4) :
    point h (p 0) (angle (sp p)) (-h.gap p) = p := by
  unfold point RadGraph.gap RadGraph.base
  rw [neg_sub, sub_sub_cancel, rad_smul_angle, tx_sp]

structure Slab where
  g : V 4 → Mat 4 4
  h : RadGraph
  v : ℝ × V 3 → V 3

namespace Slab

variable (s : Slab)

def P (q : ℝ × V 3) (y : ℝ) : V 4 := point s.h q.1 q.2 y
def Y (p : V 4) : ℝ := -s.h.gap p
def A (p : V 4) : V 3 := angle (sp p)

/-- Coordinate vector for height. -/
def n (q : ℝ × V 3) : V 4 := -tx 0 q.2

/-- Velocity with t-component one, following `v` and keeping y constant.
At y = 0 it will be the generator velocity. -/
def k (q : ℝ × V 3) (y : ℝ) : V 4 :=
  tx 1 ((fderiv ℝ s.h.r q (1, s.v q)) • q.2 + (s.h.r q - y) • s.v q)

/-- Positive factor in `g(k,·) = c dY` at y = 0. -/
def c (q : ℝ × V 3) : ℝ :=
  bil (s.g (s.P q 0)) (s.k q 0) (n q)

def b (q : ℝ × V 3) (y : ℝ) : ℝ :=
  bil (s.g (s.P q y)) (s.k q y) (s.k q y) / (2 * s.c q)

/-- Instantaneous log multiplier (positive sign means growth of height). -/
def coeff (q : ℝ × V 3) : ℝ := -deriv (s.b q) 0

def window (T : ℝ) : Set (ℝ × V 3) := Icc 0 T ×ˢ {x | rad x = 1}

lemma compact_window (T : ℝ) : IsCompact (window T) :=
  isCompact_Icc.prod (isCompact_rad_eq _)

/-- Sliced metric and null radial graph (`k` causal, gap outflow).
Regularity asserted separately. -/
structure Graph (T : ℝ) : Prop where
  sliced (p : V 4) : p 0 ∈ Icc 0 T → sp p ∈ annulus → Sliced (s.g p)
  radius : ∀ q ∈ window T, s.h.r q ∈ Ioo rim stop
  causal : ∀ q ∈ window T, (Cone.ofSlice (s.g (s.P q 0))).causal (s.k q 0)
  outflow : s.h.Outflow s.g (Icc 0 T)

/-- Flow paths from all initial angles, covering the sphere.
We ask paths defined through the endpoints. -/
structure Flow (T : ℝ) (γ : V 3 → ℝ → V 3) : Prop where
  sphere (x) (hx : rad x = 1) : ∀ t ∈ Icc 0 T, ∀ᶠ u in 𝓝 t, rad (γ x u) = 1
  cd (x) (hx : rad x = 1) : ∀ t ∈ Icc 0 T, ContDiffAt ℝ 1 (γ x) t
  deriv (x) (hx : rad x = 1) :
    ∀ t ∈ Icc 0 T, HasDerivAt (γ x) (s.v (t, γ x t)) t
  initial (x) (hx : rad x = 1) : γ x 0 = x
  cover : ∀ q ∈ window T, ∃ x, rad x = 1 ∧ γ x q.1 = q.2

lemma time_P (q : ℝ × V 3) (y : ℝ) : s.P q y 0 = q.1 := rfl
lemma time_k (q : ℝ × V 3) (y : ℝ) : s.k q y 0 = 1 := rfl
lemma time_n (q : ℝ × V 3) : n q 0 = 0 := neg_zero

lemma sp_P (q : ℝ × V 3) (y : ℝ) :
    sp (s.P q y) = (s.h.r q - y) • q.2 :=
  sp_tx ..

variable {s} {T : ℝ} {γ : V 3 → ℝ → V 3} {q : ℝ × V 3}
  {p : V 4} {y : ℝ}

lemma rad_P (hq : rad q.2 = 1) (h : 0 < s.h.r q - y) :
    rad (sp (s.P q y)) = s.h.r q - y := by
  rw [sp_P, rad_smul, abs_of_pos h, hq, mul_one]

lemma sp_ne (hq : rad q.2 = 1) (h : 0 < s.h.r q - y) :
    sp (s.P q y) ≠ 0 :=
  rad_pos_iff.mp ((rad_P hq h).symm ▸ h)

lemma A_P (hq : rad q.2 = 1) (h : 0 < s.h.r q - y) :
    A (s.P q y) = q.2 := by
  rw [A, sp_P, angle_smul h, angle_eq hq]

lemma Y_P (hq : rad q.2 = 1) (h : 0 < s.h.r q - y) :
    s.Y (s.P q y) = y := by
  have hb : RadGraph.base (s.P q y) = q := Prod.ext rfl (A_P hq h)
  rw [Y, RadGraph.gap, rad_P hq h, hb, neg_sub, sub_sub_cancel]

lemma cd_Y (hr : s.h.Reg 2 (Icc 0 T)) (ht : p 0 ∈ Icc 0 T) (hp : sp p ≠ 0) :
    ContDiffAt ℝ 2 s.Y p :=
  (hr.cd_gap ht hp).neg

lemma cd_A (hp : sp p ≠ 0) :
    ContDiffAt ℝ 1 A p :=
  (RadGraph.cd_base hp).snd

lemma fderiv_Y (s : Slab) (p : V 4) :
    fderiv ℝ s.Y p = -fderiv ℝ s.h.gap p :=
  fderiv_fun_neg

lemma dY_n (hr : s.h.Reg 2 (Icc 0 T)) (hq : q ∈ window T)
    (h : 0 < s.h.r q - y) :
    fderiv ℝ s.Y (s.P q y) (n q) = 1 := by
  have hp := sp_ne hq.2 h
  have ha : angle (sp (s.P q y)) = q.2 := A_P hq.2 h
  rw [n, fderiv_Y, neg_apply, map_neg, neg_neg, ← ha]
  exact RadGraph.fderiv_gap_ray hp ((hr.cd_gap hq.1 hp).differentiableAt (by decide))

lemma deriv_P {t : ℝ} {x : ℝ → V 3}
    (hr : DifferentiableAt ℝ s.h.r (t, x t))
    (hx : HasDerivAt x (s.v (t, x t)) t)
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => s.P (u, x u) (f u))
      (s.k (t, x t) (f t) + f' • n (t, x t)) t := by
  have h1 := hasDerivAt_id' t
  have hr' := hr.hasFDerivAt.comp_hasDerivAt t (h1.prodMk hx)
  have h := h1.prodMk ((HasDerivAt.sub hr' hf).smul hx)
  have h' := (txCLE 3).hasFDerivAt.comp_hasDerivAt t h
  refine h'.congr_deriv ?_
  change txCLE 3 (1, _ + (_ - f') • x t) =
    txCLE 3 (1, _) + f' • -txCLE 3 (0, x t)
  rw [← map_neg, ← map_smul, ← map_add]
  congr 1
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, neg_zero, smul_zero, add_zero]
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_neg]
    rw [sub_smul, ← add_sub_assoc, add_comm (_ • _)]
    rfl

lemma Flow.rad_eq (hg : s.Flow T γ) {x} (hx : rad x = 1) {t} (ht : t ∈ Icc 0 T) :
    rad (γ x t) = 1 :=
  (hg.sphere _ hx _ ht).self_of_nhds

lemma Flow.dk (hg : s.Flow T γ) (hr : s.h.Reg 2 (Icc 0 T)) (hq : q ∈ window T)
    (h : 0 < s.h.r q - y) :
    fderiv ℝ s.Y (s.P q y) (s.k q y) = 0 ∧
    fderiv ℝ A (s.P q y) (s.k q y) = s.v q := by
  obtain ⟨t, z⟩ := q
  obtain ⟨x, hx, hxt⟩ := hg.cover _ hq
  change γ x t = z at hxt
  subst z
  let z (u : ℝ) := (u, γ x u)
  have ht : t ∈ Icc 0 T := hq.1
  have hz := hg.rad_eq hx ht
  have hd := hg.deriv _ hx _ ht
  have hs := (hr.cd ht hz).differentiableAt (by decide)
  have hc : ContinuousAt z t := continuousAt_id.prodMk hd.continuousAt
  have hw : ∀ᶠ u in 𝓝 t, 0 < s.h.r (z u) - y :=
    ((hs.continuousAt.comp (f := z) hc).sub_const y).eventually (eventually_gt_nhds h)
  have hp := sp_ne (q := z t) hz h
  have hdP := deriv_P hs hd (hasDerivAt_const t y)
  rw [zero_smul, add_zero] at hdP
  constructor
  · have hdY := ((cd_Y hr ht hp).differentiableAt (by decide)).hasFDerivAt
    refine (hdY.comp_hasDerivAt t hdP).unique ((hasDerivAt_const t y).congr_of_eventuallyEq ?_)
    exact (hw.and (hg.sphere _ hx _ ht)).mono fun _ hu => Y_P hu.2 hu.1
  · have hdA := ((cd_A hp).differentiableAt one_ne_zero).hasFDerivAt
    refine (hdA.comp_hasDerivAt t hdP).unique (hd.congr_of_eventuallyEq ?_)
    exact (hw.and (hg.sphere _ hx _ ht)).mono fun _ hu => A_P hu.2 hu.1

lemma norm_n_le (hq : rad q.2 = 1) : ‖n q‖ ≤ 1 := by
  rw [n, norm_neg]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [tx_zero, norm_zero]
    exact zero_le_one
  · rw [tx_succ]
    exact (norm_le_pi_norm q.2 j).trans ((norm_le_rad _).trans hq.le)

lemma Graph.base_pos (hg : s.Graph T) (hq : q ∈ window T) :
    0 < s.h.r q - 0 := by
  rw [sub_zero]
  exact rim_pos.trans (hg.radius _ hq).1

lemma Graph.mem (hg : s.Graph T) (hq : q ∈ window T)
    (hy : 0 ≤ y) (h : rim < s.h.r q - y) :
    sp (s.P q y) ∈ annulus := by
  rw [mem_annulus, rad_P hq.2 (rim_pos.trans h)]
  exact ⟨h.le, (sub_le_self _ hy).trans (hg.radius _ hq).2.le⟩

lemma Graph.base_mem (hg : s.Graph T) (hq : q ∈ window T) :
    sp (s.P q 0) ∈ annulus :=
  hg.mem hq le_rfl (by rw [sub_zero]; exact (hg.radius _ hq).1)

end Slab

/-! ## Block transfer estimate -/

open Graph Graph.HJ SphereField

/-- Log height multiplier over a model block. -/
def rate (g : V 4 → Mat 4 4) (r : RadGraph) (v : ℝ × V 3 → V 3)
    (T : ℝ) (x : V 3) : ℝ :=
  ∫ t in (0 : ℝ)..T, (Slab.mk g r v).coeff (t, φ v (t, x))

/--
Stationary-limit input, for the model metric `G` and one launch's auxiliary
(not repaired) metric `g`. Along with this input we'll use the graph theorem
on that metric and its convergence conclusions.

Manuscript correspondence:

* `normalized`: Ai2.1 comparison on each fixed window, for a fixed launch
  as seam index tends to infinity. Take the metric normalized in chamber
  units (positive conformal factor including scale drift); the annulus may
  be taken with collars so convergence is on full germs. The comparison
  through fixed orders gives C¹ convergence to the limit station in these
  units. Choose seams aligned with the periods.
* `graph`: the Ac1.1 closed pin horizon at tangency of this limit station.
  This just requires the temporal slicing there and null graph properties.
  The velocity `Slab.k` at y = 0 is that of its generator with unit time
  component.
* Pole rates: Ac1.1 with Aj1.1 gives zero contact exponent at the source
  and `-χ` at the sink. Indeed `Slab.coeff` is the instantaneous rate in
  Aj1.1: in coordinates (t, angle, y), take the causal velocity maximizing
  y' for fixed t' = 1, a regular support point on an ellipsoid. At y = 0
  it is the generator velocity. Differentiate its null equation in y:
  the velocity derivative pairs with that generator to give
  `Slab.c` times d/dy of the maximum, hence the latter derivative is
  `-deriv (Slab.b _ _) 0`. This is independent of conformal factor. We
  use T a sufficiently large multiple of the period.
* `bunch`: the block estimate at the end of Ac1.1 with j = 2. By
  submultiplicativity the product there is as small as desired for long
  blocks. Its normal factor controls the contact multiplier exp(rate),
  since that multiplier describes a quotient line of the lifted normal
  space. Its inverse tangent factor controls (twice in the product) the
  norm of the inverse angular differential. Comparisons of norms here
  are uniform by periodic smooth finite-order graph geometry. Thus the
  derivative inequality holds with 8 replaced by, say, 16. This implies
  the chord inequality as stated for some δ by compactness, C¹ regularity
  and continuity of rate; otherwise take limits of chord directions.
-/
structure Input (m : NSModel) (G g : V 4 → Mat 4 4) (T χ : ℝ) : Prop where
  normalized : ∃ g₀ : V 4 → Mat 4 4,
    (∀ p ∈ chamber (Iic 0), ContDiffAt ℝ 1 g₀ p ∧ ∃ c : ℝ, 0 < c ∧ g₀ p = c • g p) ∧
    TendsCOn 1 atTop (fun n p => g₀ (tx (seam T n + p 0) (sp p))) G (chamber (Icc 0 T))
  graph : (Slab.mk G m.r m.B).Graph T
  rate_src : rate G m.r m.B T m.src = 0
  rate_sink : rate G m.r m.B T m.sink = -(χ * T)
  bunch : ∃ δ > 0, ∀ x, rad x = 1 → ∀ y, rad y = 1 → dist x y ≤ δ →
    8 * Real.exp (rate G m.r m.B T x / 2) * dist x y ≤
      dist (φ m.B (T, x)) (φ m.B (T, y))

/-- One-block estimates and limiting log multiplier. -/
structure Output (m : NSModel) (G g : V 4 → Mat 4 4) (T : ℝ) (h : RadGraph)
    (F : ℕ → V 3 → V 3) (a : ℕ → V 3 → ℝ) : Prop where
  continuous (n) : ContinuousOn (a n) {x | rad x = 1}
  limit (x) (hx : rad x = 1) :
    Tendsto (fun q => a q.1 q.2)
      (atTop ×ˢ 𝓝[{z | rad z = 1}] x) (𝓝 (rate G m.r m.B T x))
  band : ∃ δ > 0, ∀ n x, rad x = 1 → ∀ y ∈ Ioc 0 δ,
    rim < h.r (seam T n, x) - y ∧
    point h (seam T n) x y ∈ chamber (Iic 0) ∧
    -h.gap (point h (seam T n) x y) = y
  upper : ∀ ε > 0, ∃ δ > 0, ∃ C > 0, ∀ (n) (p q : V 4),
    p 0 = seam T (n + 1) → q 0 = seam T n →
    (Lor.ofSlice g).Causal {p ∈ chamber (Iic 0) | -h.gap p ∈ Icc 0 δ} p q →
    -h.gap q ≤ -h.gap p * Real.exp (a n (angle (sp p)) + ε) ∧
    dist (F n (angle (sp p))) (angle (sp q)) ^ 2 ≤ C * -h.gap p

/-- Local chamber block comparison. -/
class API : Prop where
  solve {m : NSModel} {G g : V 4 → Mat 4 4} {T χ o : ℝ} {k : ℕ}
      {h : Horizon} {v : ℝ × V 3 → V 3}
      (hT : 0 < T) (ho : 0 < o) (hk : 2 ≤ k)
      (hi : Input m G g T χ)
      (hg : ∀ p ∈ chamber (Iic 0), Sliced (g p) ∧ ContDiffAt ℝ 1 g p)
      (hb : h.Basic k (Iio o))
      (hn : h.Null g (Iio o))
      (hr : ∀ (t : ℝ) {x}, rad x = 1 →
        TendsCAt k atTop (fun n => shift (seam T n) h.r) m.r.r (t, x))
      (hm : SphereField.Good m.B 1 univ)
      (hv : SphereField.Good v 1 (Iio o))
      (ht : ∀ (t : ℝ) {x}, rad x = 1 →
        TendsCAt 1 atTop (fun n => shift (seam T n) v) m.B (t, x))
      (hf : h.flow = φ v) :
    ∃ a, Output m G g T h.toRadGraph
      (fun n x => (odeC v).flow (seam T (n + 1)) x (seam T n)) a

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Obs.Block
