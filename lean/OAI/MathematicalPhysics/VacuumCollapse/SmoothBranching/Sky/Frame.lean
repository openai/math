module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Round Bondi frames

For A(1–3), C. See “The outer end” of `parts/causal`.

`F.Frame g h P D` (where `F : Sky N`): two metrics on a common ambient manifold; `g` the physical
one on `P`, `h` the rescaled one on the completion `D`. This describes the
extended face, *including across the last cut*. The smaller region (maximal globally
hyperbolic development + ordinary scri), its last cut, visibility and first arrivals
are treated separately.

For the low regularity of the conformal metric, “round Bondi” is specified directly
by the screen metric and gradient field at the boundary (`Frame.round`,
`Frame.normalization`). That is, label the generators by the unit sphere; the
induced metric is exactly that pulled back from the round sphere. Bondi time runs at
unit speed with respect to the conformal gradient of the defining function.
This doesn't require talking about Christoffels on the boundary, and is the convention
in “The outer end”. Here the defining function itself is optical near the face in D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open Function Set Filter
open Topology
open scoped Matrix Matrix.Norms.Elementwise

/-- Data labeling an extended future conformal boundary, across the last cut.
`e` uses an optical label `u` and a point of the round sphere (fixed on each generator).
`top` is the artificial upper endpoint, strictly past the last cut. -/
structure Sky (N : Mfd 4) where
  Ω : N → ℝ
  top : ℝ
  e : ℝ × sph 2 → N
  lapse : ℝ × sph 2 → ℝ

namespace Sky
variable {N : Mfd 4} (F : Sky N)

/-- Extended face labels. -/
def dom : Set (ℝ × sph 2) := {p | p.1 < F.top}

lemma mem_dom (p : ℝ × sph 2) : p ∈ F.dom ↔ p.1 < F.top := Iff.rfl

lemma isOpen_dom : IsOpen F.dom := isOpen_lt continuous_fst continuous_const

/-- Bondi time, choosing its zero at a fixed optical reference time. -/
def bondi (p : ℝ × sph 2) : ℝ :=
  ∫ u in F.top - 1..p.1, F.lapse (u, p.2)

/-- Optical tangent to the generator (leading column of the differential). -/
def generator (p : ℝ × sph 2) : V 4 :=
  (jac (line ×ᵐ sph 2) N F.e p).col 0

/-- The covector `dΩ`. -/
def dΩ (x : N) : V 4 := jac N line F.Ω x 0

/-- `C^{0,1/2}` metric coefficients near `x`, in `C²` coordinates. -/
def HolderHalf (h : Lor N) (x : N) : Prop :=
  ∃ c : OpenPartialHomeomorph N (V 4), IsChart N 2 c ∧ x ∈ c.source ∧
    ∃ C, ∀ᶠ p : V 4 × V 4 in 𝓝 (c x, c x),
      ‖(h.inChart c).mat p.1 - (h.inChart c).mat p.2‖ ≤ C * √‖p.1 - p.2‖

/--
Completion with round Bondi frame on its null boundary.

Here `D` is the physical region `P` with the face attached. `Ω` is a defining
function, positive inside. The rescaled metric `h` agrees with `Ω² g` on `P`,
with same time orientation. For convenience in curve statements the two metrics are
given matching cones on the entire ambient manifold (`same`); `g` has no physical
meaning off `P`.

`bondi` with the sphere label gives genuine coordinates on the face: in the optical
parametrization `e`, it's C¹ with strictly positive time derivative. On each generator
it sends open lower cuts exactly to open lower cuts (`bondi_Iio`).
-/
structure Frame (g h : Lor N) (P D : Set N) : Prop where
  -- Conformal completion
  isOpen : IsOpen P
  sub : P ⊆ D
  dense : D ⊆ closure P
  local_mem : ∀ x ∈ D, ∀ᶠ y in 𝓝 x, (y ∈ D ↔ 0 ≤ F.Ω y) ∧ (y ∈ P ↔ 0 < F.Ω y)
  cd_Ω : ∀ x ∈ D, CdAt N line 2 F.Ω x
  nonzero : ∀ x ∈ D \ P, F.dΩ x ≠ 0
  good : h.GoodOn D
  holder : ∀ x ∈ D \ P, HolderHalf h x
  conformal : ∀ x ∈ P, h.mat x = F.Ω x ^ 2 • g.mat x
  same : g.SameCones h
  optical : ∀ x ∈ D \ P, ∀ᶠ y in 𝓝[D] x, bil (h.mat y)⁻¹ (F.dΩ y) (F.dΩ y) = 0
  -- The face and its round induced metric
  image : F.e '' F.dom = D \ P
  emb : IsEmbedding (F.dom.domRestrict F.e)
  cd_e : ∀ p ∈ F.dom, CdAt (line ×ᵐ sph 2) N 1 F.e p
  inj_jac_e : ∀ p ∈ F.dom, Injective (jac (line ×ᵐ sph 2) N F.e p).mulVec
  round : ∀ p ∈ F.dom, ∀ v w : V 3,
    let J := jac (line ×ᵐ sph 2) N F.e p
    bil (h.mat (F.e p)) (J *ᵥ v) (J *ᵥ w) =
      bil (sph.round p.2) ((vprod 1 2).symm v).2 ((vprod 1 2).symm w).2
  future : ∀ p ∈ F.dom, h.causal (F.e p) (F.generator p)
  -- ∂u e / lapse = grad Ω, ∂u bondi / lapse = 1
  lapse_pos : ∀ p ∈ F.dom, 0 < F.lapse p
  normalization : ∀ p ∈ F.dom,
    h.mat (F.e p) *ᵥ F.generator p = F.lapse p • F.dΩ (F.e p)
  deriv_bondi : ∀ p ∈ F.dom, HasDerivAt (fun u => F.bondi (u, p.2)) (F.lapse p) p.1
  cd_bondi : ∀ p ∈ F.dom, CdAt (line ×ᵐ sph 2) line 1 F.bondi p
  bondi_bounds : ∃ C, 0 < C ∧ ∀ ⦃u v⦄, u ≤ v → v < F.top → ∀ θ,
    F.bondi (v, θ) - F.bondi (u, θ) ∈ Icc (C⁻¹ * (v - u)) (C * (v - u))
  bondi_Iio : ∀ ⦃v⦄, v < F.top → ∀ θ,
    (fun u => F.bondi (u, θ)) '' Iio v = Iio (F.bondi (v, θ))

namespace Frame
variable {F} {g h : Lor N} {P D : Set N}

theorem e_mem (f : F.Frame g h P D) {p} (hp : p ∈ F.dom) :
    F.e p ∈ D \ P := f.image ▸ mem_image_of_mem F.e hp

theorem Ω_pos (f : F.Frame g h P D) {x} (hx : x ∈ P) : 0 < F.Ω x :=
  (f.local_mem _ (f.sub hx)).self_of_nhds.2.mp hx

theorem Ω_eq_zero (f : F.Frame g h P D) {x} (hx : x ∈ D \ P) : F.Ω x = 0 := by
  have ⟨hD, hP⟩ := (f.local_mem _ hx.1).self_of_nhds
  exact le_antisymm (not_lt.mp <| hP.not.mp hx.2) (hD.mp hx.1)

theorem cont_e (f : F.Frame g h P D) :
    ContinuousOn F.e F.dom := continuousOn_iff_continuous_domRestrict.2 f.emb.continuous

theorem inj_e (f : F.Frame g h P D) :
    InjOn F.e F.dom := injOn_iff_injective.mpr f.emb.injective

theorem bondi_cont (f : F.Frame g h P D) :
    ContinuousOn F.bondi F.dom :=
  fun p hp => (f.cd_bondi p hp).1.mono (subset_univ _)

theorem bondi_lt (f : F.Frame g h P D) {u v : ℝ} (hu : u < v) (hv : v < F.top) (θ : sph 2) :
    F.bondi (u, θ) < F.bondi (v, θ) := by
  obtain ⟨_, hC, hg⟩ := f.bondi_bounds
  exact sub_pos.mp <| lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) (sub_pos.mpr hu))
    (hg hu.le hv θ).1

theorem bondi_le (f : F.Frame g h P D) {u v : ℝ} (hu : u ≤ v) (hv : v < F.top) (θ : sph 2) :
    F.bondi (u, θ) ≤ F.bondi (v, θ) := by
  rcases hu.eq_or_lt with rfl | hlt
  · exact le_rfl
  exact (f.bondi_lt hlt hv θ).le

end Frame

/-!
## Edge charts fitting a round Bondi frame

Additional structure of the conformal completion used for rough-boundary arguments
(push-up, first arrivals, exclusions of trapping).

Around every point of the face there is an Edge chart in which `Ω` is the second
coordinate; the face there is given precisely by second coordinate zero.
The other coordinates on the face are `u` and two angular coordinates,
the latter distinguishing the generators.
-/

open Cau

structure Fitted {h : Lor N} (g : Lor N) (P D : Set N) (E : Edge h) : Prop where
  «matches» : E.Matches g P
  Ω : ∀ x ∈ E.chart.source, F.Ω x = E.chart x 1
  mem_D : ∀ x ∈ E.chart.source, x ∈ D ↔ 0 ≤ E.chart x 1
  mem_P : ∀ x ∈ E.chart.source, x ∈ P ↔ 0 < E.chart x 1
  u : ∀ p ∈ F.dom, F.e p ∈ E.chart.source → E.chart (F.e p) 0 = p.1
  angle : ∀ p ∈ F.dom, F.e p ∈ E.chart.source →
    ∀ q ∈ F.dom, F.e q ∈ E.chart.source →
      (p.2 = q.2 ↔ E.chart (F.e p) 2 = E.chart (F.e q) 2 ∧
        E.chart (F.e p) 3 = E.chart (F.e q) 3)

structure Ok (g h : Lor N) (P D : Set N) : Prop extends F.Frame g h P D where
  edge : ∀ x ∈ D \ P, ∃ E : Edge h, x ∈ E.chart.source ∧
    E.chart x 1 = 0 ∧ F.Fitted g P D E

namespace Fitted

theorem mem_face {F : Sky N} {g h : Lor N} {P D : Set N} {E : Edge h} (fit : F.Fitted g P D E)
    {x} (hx : x ∈ E.chart.source) :
    x ∈ D \ P ↔ E.chart x 1 = 0 := by
  rw [Set.mem_sdiff, fit.mem_D _ hx, fit.mem_P _ hx, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end Fitted

end Sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
