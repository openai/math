module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Boxes in the offset group

A small chart calculus to work with cubes around identity, their shifts, and
products. The quadratic law on coordinates suffices for sharp comparisons.
The constant `c` is the density of Haar at identity in such coordinates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Topology Filter Set

structure CubeChart (H : Type) (d : ℕ) where
  coord : H → (Fin d → ℝ)
  atPt : (Fin d → ℝ) → H
  c : ℝ
  pos : 0 < c

namespace CubeChart

variable {H : Type} {d : ℕ} (C : CubeChart H d)

/-- Closed cube, specified by side length. -/
def cube (ℓ : ℝ) : Set H :=
  C.atPt '' {u | ‖u‖ ≤ ℓ / 2}

/-- Nominal mass. -/
def mass (ℓ : ℝ) : ℝ :=
  C.c * ℓ ^ d

lemma mem_cube {ℓ : ℝ} {u : Fin d → ℝ} (hu : ‖u‖ ≤ ℓ / 2) :
    C.atPt u ∈ C.cube ℓ := mem_image_of_mem _ hu

lemma cube_mono {a b : ℝ} (h : a ≤ b) : C.cube a ⊆ C.cube b :=
  image_mono (fun _ hu ↦ le_trans hu (show a / 2 ≤ b / 2 by linarith))

variable [Group H] [TopologicalSpace H]

structure Local : Prop where
  coord_one : C.coord 1 = 0
  forward : Continuous C.coord
  backward : ∀ᶠ u in 𝓝 0, ContinuousAt C.atPt u
  near : ∀ᶠ g in 𝓝 1, C.atPt (C.coord g) = g
  exact : ∀ᶠ u in 𝓝 0, C.coord (C.atPt u) = u
  mul : ∃ B > 0, ∀ᶠ z : H × H in 𝓝 (1, 1),
    ‖C.coord (z.1 * z.2) - (C.coord z.1 + C.coord z.2)‖ ≤
      B * ‖C.coord z.1‖ * ‖C.coord z.2‖

structure OK [MeasurableSpace H] (ν : Measure H) : Prop extends C.Local where
  calibrated : Tendsto (fun ℓ => ν.real (C.cube ℓ) / (ℓ ^ d)) (𝓝[>] 0) (𝓝 C.c)

namespace Local

variable {C} (h : C.Local)

include h

lemma atPt_zero : C.atPt 0 = 1 := by
  simpa [h.coord_one] using h.near.self_of_nhds

lemma one_mem {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 1 ∈ C.cube ℓ := by
  rw [← h.atPt_zero]
  exact C.mem_cube (by rw [norm_zero]; positivity)

lemma tendsto_atPt : Tendsto C.atPt (𝓝 0) (𝓝 1) := by
  simpa [h.atPt_zero] using h.backward.self_of_nhds.tendsto

lemma tendsto_coord : Tendsto C.coord (𝓝 1) (𝓝 0) := by
  simpa [h.coord_one] using h.forward.tendsto 1

lemma near_cube {P : H → Prop} (hP : ∀ᶠ g in 𝓝 1, P g) :
    ∀ᶠ ℓ in 𝓝 0, ∀ g ∈ C.cube ℓ, P g := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp (h.tendsto_atPt.eventually hP)
  filter_upwards [gt_mem_nhds hr] with ℓ hℓ g hg
  obtain ⟨u, hu, rfl⟩ := hg
  apply h
  rw [dist_zero_right]
  exact lt_of_le_of_lt hu (by linarith)

lemma bound :
    ∀ᶠ ℓ in 𝓝 0, ∀ g ∈ C.cube ℓ, ‖C.coord g‖ ≤ ℓ / 2 := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h.exact
  filter_upwards [gt_mem_nhds hr] with ℓ hℓ g hg
  obtain ⟨u, hu, rfl⟩ := hg
  rwa [h (by rw [dist_zero_right]; exact lt_of_le_of_lt hu (by linarith))]

lemma test :
    ∀ᶠ g in 𝓝 1, ∀ ℓ, ‖C.coord g‖ ≤ ℓ / 2 → g ∈ C.cube ℓ := by
  filter_upwards [h.near] with g hg ℓ hℓ using ⟨_, hℓ, hg⟩

variable [IsTopologicalGroup H]


lemma rel : ∃ B > 0, ∀ᶠ z : H × H in 𝓝 (1,1),
    ‖C.coord (z.1⁻¹ * z.2) - (C.coord z.2 - C.coord z.1)‖ ≤
      B * ‖C.coord z.1‖ * ‖C.coord z.2 - C.coord z.1‖ := by
  obtain ⟨B,hB,err⟩ := h.mul
  refine ⟨2*B, by positivity, ?_⟩
  have t : Tendsto (fun z : H × H => (z.1,z.1⁻¹ * z.2)) (𝓝 (1,1)) (𝓝 (1,1)) := by
    have : Continuous (fun z : H × H => (z.1,z.1⁻¹ * z.2)) := by fun_prop
    simpa using this.tendsto (1,1)
  have t' : Tendsto (fun z : H × H => B * ‖C.coord z.1‖) (𝓝 (1,1)) (𝓝 0) := by
    simpa using (h.tendsto_coord.comp (continuous_fst.tendsto (1, (1 : H)))).norm.const_mul B
  filter_upwards [t.eventually err, t'.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
    with z e small
  rw [mul_inv_cancel_left] at e
  generalize C.coord (z.1⁻¹ * z.2) = X, C.coord z.2 = Y, C.coord z.1 = Z at *
  rw [show Y - (Z + X) = -(X - (Y - Z)) by abel, norm_neg] at e
  have hX : ‖X‖ ≤ 2 * ‖Y - Z‖ := by
    linarith [norm_sub_norm_le X (Y-Z), mul_le_mul_of_nonneg_right small.le (norm_nonneg X)]
  exact e.trans ((mul_le_mul_of_nonneg_left hX (by positivity)).trans (by ring_nf; exact le_rfl))

omit [IsTopologicalGroup H] in
lemma near_prod_cube {P : H × H → Prop} (hp : ∀ᶠ z in 𝓝 (1,1), P z) :
    ∀ᶠ z in 𝓝 (0,0), ∀ x ∈ C.cube z.1, ∀ y ∈ C.cube z.2, P (x,y) := by
  rw [nhds_prod_eq] at hp
  obtain ⟨U,hU,V,hV,hp⟩ := mem_prod_iff.mp hp
  filter_upwards [(continuous_fst.tendsto _).eventually (h.near_cube (eventually_mem_set.mpr hU)),
      (continuous_snd.tendsto _).eventually (h.near_cube (eventually_mem_set.mpr hV))]
    with z f g x hx y hy
  exact hp (show (x,y) ∈ U ×ˢ V from ⟨f x hx, g y hy⟩)

open scoped Pointwise

lemma mul_cube :
    ∃ B > 0, ∀ᶠ z in 𝓝 (0,0), C.cube z.1 * C.cube z.2 ⊆ C.cube (z.1 + z.2 + B*z.1*z.2) := by
  obtain ⟨B,hB,r⟩ := h.mul
  refine ⟨B/2, by positivity, ?_⟩
  have t : Tendsto (fun z : H × H => z.1*z.2) (𝓝 (1,1)) (𝓝 1) := by
    simpa using continuous_mul.tendsto ((1 : H), (1 : H))
  filter_upwards [(continuous_fst.tendsto _).eventually h.bound,
    (continuous_snd.tendsto _).eventually h.bound,
    h.near_prod_cube (t.eventually h.test), h.near_prod_cube r] with z f g test err

  rintro _ ⟨x,hx,y,hy,rfl⟩
  apply test x hx y hy
  specialize err x hx y hy
  specialize f x hx
  specialize g y hy
  have : 0 ≤ z.1 := by linarith [norm_nonneg (C.coord x)]
  have step : B*‖C.coord x‖*‖C.coord y‖ ≤ B*(z.1 / 2)*(z.2 / 2) := by gcongr
  linarith [norm_add_le (C.coord x) (C.coord y),
    norm_sub_norm_le (C.coord (x*y)) (C.coord x + C.coord y)]

lemma inv_cube :
    ∃ B > 0, ∀ᶠ ℓ in 𝓝 0, (C.cube ℓ)⁻¹ ⊆ C.cube (ℓ + B*ℓ*ℓ) := by
  obtain ⟨B,hB,r⟩ := h.rel
  refine ⟨B/2, by positivity, ?_⟩
  have t : Tendsto (fun x : H => x⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : H)
  have p : Tendsto (fun x : H => (x,1)) (𝓝 1) (𝓝 ((1:H), (1:H))) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.bound, h.near_cube (t.eventually h.test), h.near_cube (p.eventually r)]
    with ℓ f test err x hx
  specialize f x⁻¹ hx
  specialize err x⁻¹ hx
  rw [mul_one,h.coord_one, zero_sub,norm_neg] at err
  rw [← inv_inv x]
  apply test x⁻¹ hx
  have : 0 ≤ ℓ := by linarith [norm_nonneg (C.coord x⁻¹)]
  have step : B * ‖C.coord x⁻¹‖ * ‖C.coord x⁻¹‖ ≤ B * (ℓ/2) * (ℓ/2) := by gcongr
  linarith [norm_sub_norm_le (C.coord x⁻¹⁻¹) (-C.coord x⁻¹), norm_neg (C.coord x⁻¹)]

end Local
end CubeChart
end OAI.NumberTheory.Langlands
