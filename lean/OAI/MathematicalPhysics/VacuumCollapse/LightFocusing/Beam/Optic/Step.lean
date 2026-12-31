module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Coordinates
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Freq
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear

/-!
# Short-step interface for the optical proof

We use nonstandard analysis internally. `g` is a fixed background on
an open coordinate patch of the slab; `a` the approximating vacuum
metric for infinite inverse wavelength N. See
`SmoothBranching.Ultra.{Base,Budget}`, `SmoothBranching.Stat.Freq`:
`≲` for finite bounds; `≲ₛ` permits losses sub-polynomial in N;
`≺ₛ` gives a power saving.

Given a metric pair locally, a `Corrector` gives estimates for the
modified screen Jacobi system. Coefficients are sub-power and have stable
small-step means. This interface separates the high-frequency kernel
analysis from identifying the means and deducing optical convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic

open scoped Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Ultra.Extensions

open Set Filter
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open SmoothBranching.Ultra SmoothBranching.Stat

def Valid (g : G) (z : State) : Prop :=
  IsFrame (g z.1) z.2

/-- Screen curvature matrix in local coordinates. Jacobi equation x'' = −tidal x. -/
def tidal (g : G) (z : State) : Screen :=
  tidalOf (Coord.riemann g z.1) z.2

/-- With a symmetric trace-free shear correction S,
along a ray and in affine derivatives
the corrected Jacobi momentum y = x' + S x satisfies
x' = y − S x and y' = −force x + S y. -/
def force (g : G) (S : State → Screen) (z : State) : Screen :=
  tidal g z - fderiv ℝ S z (spray g z) + S z * S z

def avg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) : E :=
  ∫ t in (0 : ℝ)..1, f t

/-- Points with standard part in the patch, inside the temporal slab. -/
structure Halo (U : Set (V 3)) (x : Hy X) : Prop where
  time : Ev (x 0 ∈ band)
  near : ∃ z ∈ plank U, Near (𝓝 z) x

def Regular (U : Set (V 3)) (g : G) : Prop :=
  ∀ x ∈ plank U, Coord.IsMetricAt ∞ g x ∧ Sliced (g x)

lemma Halo.of_plank {K U} (hc : IsCompact K) (hu : K ⊆ U) {x : Hy X}
    (hx : Ev (x ∈ plank K)) : Halo U x := by
  obtain ⟨z, hz, h⟩ := (plank_compact hc).exists_near hx
  exact ⟨hx.left, z, plank_mono hu hz, h⟩

lemma regular {Y : Mfd 3} [Pack Y] {g : MetricField Y} (h : OnStage g) (i : Disk Y) :
    Regular (precinct i) (formula g i) :=
  fun _ hz => ⟨h.smooth (precinct_box hz), h.sliced (precinct_box hz)⟩

section
variable [Freq]
open SmoothBranching.Stat.Freq (N)

/-- A local comparison setting; vacuum required of the approximating family. -/
structure Scene (U : Set (V 3)) (g : G) (a : Hy G) : Prop where
  op : IsOpen U
  background : Regular U g
  smooth : Ev (Regular U a)
  vacuum : Ev (∀ x ∈ plank U, Coord.ricci a x = 0)
  close {x : Hy X} : Halo U x → ‖a x - g x‖ ≺ₛ 1

/-- Admissible lengths; either sign, in slice time. -/
structure Short (d : Hy ℝ) : Prop where
  lower : N⁻¹ ≺ₛ d
  upper : d ≲ₛ N ^ (-0.75 : ℝ)

/-- A finite valid state, at a Halo point, with nondegenerate lapse. -/
structure Site (U : Set (V 3)) (a : Hy G) (z : Hy State) : Prop where
  point : Halo U z.1
  valid : Ev (Valid a z)
  finite : ‖z.2‖ ≲ 1
  nondeg : z.2 0 0 ≐ 1

/-- A short ray, parametrized on [0,1]. -/
structure Step (U : Set (V 3)) (a : Hy G) (d : Hy ℝ) (z : Hy (ℝ → State)) : Prop where
  short : Short d
  site (t : Hy ℝ) : Ev (t ∈ band) → Site U a (z t)
  ode : Ev (∀ t ∈ band, HasDerivWithinAt z (d • field a (z t)) band t)

/-- Estimates for the tidal correction S. -/
structure Corrector (U : Set (V 3)) (g : G) (a : Hy G) (S : Hy (State → Screen)) : Prop where
  smooth {z : Hy State} : Site U a z →
    Ev (ContDiffAt ℝ 1 S z ∧ (S z).IsSymm ∧ (S z).trace = 0 ∧
      (fderiv ℝ S z (spray a z)).trace = 0)
  field_bound {z : Hy State} : Site U a z → ‖field a z‖ ≲ₛ 1
  bound {z : Hy State} : Site U a z → ‖S z‖ ≲ₛ 1
  force_bound {z : Hy State} : Site U a z → ‖force a S z‖ ≲ₛ 1
  field_mean {d : Hy ℝ} {z : Hy (ℝ → State)} : Step U a d z →
    ‖avg (fun t => field a (z t) - field g (z t))‖ ≺ₛ 1
  mean {d : Hy ℝ} {z : Hy (ℝ → State)} : Step U a d z →
    ‖avg (S ∘ z)‖ ≺ₛ 1
  stable {d : Hy ℝ} {z y : Hy (ℝ → State)} :
    Step U a d z → Step U a d y → ‖z 0 - y 0‖ ≺ₛ 1 →
      ‖avg (force a S ∘ z) - avg (force a S ∘ y)‖ ≺ₛ 1

end

/-- Assembly interface: from panel-local correctors to all the optical tests. -/
class AgreesAPI : Prop where
  agrees {Y : Mfd 3} [Pack Y] [Freq] {g : MetricField Y} {a : Hy (MetricField Y)} :
    OnStage g → Ev (OnStage a) →
    (∀ i : Disk Y, Scene (precinct i) (formula g i) (formula a i)) →
    (∀ i : Disk Y, ∃ S : Hy (State → Screen),
      Corrector (precinct i) (formula g i) (formula a i) S) →
    ∀ k : ℕ, Ev (Agrees g a Freq.N⁻¹ k)

/-! ## Differential calculus for `Rate` -/

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

variable {E F G' : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G'] [NormedSpace ℝ G']

namespace Rate

variable {s s' : Set ℝ} {f f' v v' : ℝ → E} {g w : ℝ → F} {c d : ℝ → ℝ}

lemma cont (h : Rate s f v) : ContinuousOn f s :=
  fun t ht => (h t ht).continuousWithinAt

lemma mono (h : Rate s f v) (hs : s' ⊆ s) : Rate s' f v :=
  fun t ht => (h t (hs ht)).mono hs

lemma eq (h : Rate s f v) (e : ∀ t ∈ s, v t = v' t) : Rate s f v' :=
  fun t ht => (h t ht).congr_deriv (e t ht)

lemma id : Rate s (fun t => t) (fun _ => 1) :=
  fun _ _ => hasDerivWithinAt_id ..

lemma add (h : Rate s f v) (h' : Rate s f' v') :
    Rate s (fun t => f t + f' t) (fun t => v t + v' t) :=
  fun _ ht => (h _ ht).add (h' _ ht)

lemma sub (h : Rate s f v) (h' : Rate s f' v') :
    Rate s (fun t => f t - f' t) (fun t => v t - v' t) :=
  fun _ ht => (h _ ht).sub (h' _ ht)

lemma neg (h : Rate s f v) : Rate s (fun t => -f t) (fun t => -v t) :=
  fun _ ht => (h _ ht).neg

lemma const_smul (h : Rate s f v) (x : ℝ) :
    Rate s (fun t => x • f t) (fun t => x • v t) :=
  fun _ ht => (h _ ht).const_smul _

lemma smul_const (hc : Rate s c d) (x : E) :
    Rate s (fun t => c t • x) (fun t => d t • x) :=
  fun _ ht => (hc _ ht).smul_const _

lemma line (x : E) : Rate s (fun t => t • x) (fun _ => x) :=
  (id.smul_const x).eq fun _ _ => one_smul ..

lemma sub_const (h : Rate s f v) (x : E) : Rate s (fun t => f t - x) v :=
  fun _ ht => (h _ ht).sub_const _

lemma add_const (h : Rate s f v) (x : E) : Rate s (fun t => f t + x) v :=
  fun _ ht => (h _ ht).add_const _

lemma comp (h : Rate s f v) (hc : Rate s' c d) (hs : MapsTo c s' s) :
    Rate s' (fun t => f (c t)) (fun t => d t • v (c t)) :=
  fun _ ht => (h _ (hs ht)).scomp _ (hc _ ht) hs

lemma prod (h : Rate s f v) (k : Rate s g w) :
    Rate s (fun t => (f t, g t)) (fun t => (v t, w t)) :=
  fun _ ht => (h _ ht).prodMk (k _ ht)

lemma map (h : Rate s f v) {φ : E → F} {L : ℝ → E →L[ℝ] F}
    (hφ : ∀ t ∈ s, HasFDerivAt φ (L t) (f t)) :
    Rate s (fun t => φ (f t)) (fun t => L t (v t)) :=
  fun t ht => (hφ t ht).comp_hasDerivWithinAt _ (h _ ht)

lemma clm (h : Rate s f v) (L : E →L[ℝ] F) :
    Rate s (fun t => L (f t)) (fun t => L (v t)) :=
  h.map (L := fun _ => L) fun _ _ => L.hasFDerivAt

lemma bi (h : Rate s f v) (k : Rate s g w) (L : E →L[ℝ] F →L[ℝ] G') :
    Rate s (fun t => L (f t) (g t)) (fun t => L (v t) (g t) + L (f t) (w t)) :=
  fun _ ht => ((h.clm L) _ ht).clm_apply (k _ ht)

lemma fst {f v : ℝ → E × F} (h : Rate s f v) :
    Rate s (fun t => (f t).1) (fun t => (v t).1) :=
  h.clm (ContinuousLinearMap.fst ℝ E F)

lemma snd {f v : ℝ → E × F} (h : Rate s f v) :
    Rate s (fun t => (f t).2) (fun t => (v t).2) :=
  h.clm (ContinuousLinearMap.snd ℝ E F)

lemma apply {ι : Type*} [Fintype ι] {f v : ℝ → ι → E}
    (h : Rate s f v) (i : ι) :
    Rate s (fun t => f t i) (fun t => v t i) :=
  h.clm (ContinuousLinearMap.proj i)

variable {a b : ℝ}

lemma scalar_mvt (h : Rate s c d) (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s) :
    ∃ t ∈ s, c b - c a = d t * (b - a) := by
  obtain ⟨t, ht, e⟩ := domain_mvt h hs ha hb
  exact ⟨t, hs.segment_subset ha hb ht, e.trans (mul_comm ..)⟩

/-- Mean-value witness. -/
lemma witness (h : Rate s f v) (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s) :
    ∃ t ∈ s, ‖f b - f a‖ ≤ ‖v t‖ * |b - a| := by
  obtain ⟨T, bd, eq⟩ := exists_dual_vector'' ℝ (f b - f a)
  obtain ⟨t, ht, e⟩ := (h.clm T).scalar_mvt hs ha hb
  refine ⟨t, ht, ?_⟩
  rw [← map_sub, eq] at e
  have le : |T (v t)| ≤ ‖v t‖ := (T.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) bd)
  refine e.le.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right le (abs_nonneg _)

lemma stationary (h : Rate s f (fun _ => 0)) (hs : Convex ℝ s) (ha : a ∈ s) (hb : b ∈ s) :
    f b = f a := by
  obtain ⟨_, _, w⟩ := h.witness hs ha hb
  simpa [sub_eq_zero] using w

lemma straight (x : E) (h : Rate s f (fun _ => x)) (hs : Convex ℝ s)
    (ha : a ∈ s) (hb : b ∈ s) : f b - f a = (b - a) • x := by
  rw [sub_smul, sub_eq_sub_iff_sub_eq_sub]
  exact ((h.sub (line x)).eq fun _ _ => sub_self _).stationary hs ha hb

end Rate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
