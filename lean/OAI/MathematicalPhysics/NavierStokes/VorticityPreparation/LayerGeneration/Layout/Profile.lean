module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.VenueForConstruction

/-! # Pricing the triangular geometry

The winding maps in model coordinates are triangular, with
$(β, β, d^2)$ on the diagonal and the remaining freedom a **slope**
in the third column. In our profiles $d$ is the depth **factor**
(square root of winding degree); not the model size (also called
$d$ in `Flat`). Prices target this picture:

* In model units, derivatives cost $d^2$ longitudinally but just
  $β ≤ 1/d$ horizontally. Or, in the flat label system of depth $r$,
  after winding we get frame control at depth $rd$.
* Even across strands we get Lipschitz control for the frame in terms of
  **output** distance, as needed for placement prices. No winding loss!

All such costs are up to affordable factors.

This file: the profile calculus, the profile of a whole Twin stack,
and applications to tying together the two data bodies and pricing replay.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

section

/-- Slope relative to **output** longitude, i.e. the third column
normalized to vertical component one, minus ez. For a profile this
equals the horizontal vector with components given by the tilt
(at vertical input scale $1/d^2$) and zero. -/
def slope (f : R3 → R3) (d : ℝ) (x : R3) :=
  (d ^ 2)⁻¹ • fderiv ℝ f x ez - ez

/-- Baseline estimates for a triangular model-coordinate winding on
aperture s. One local rate at the worse cost $Pd^2$, even off the
aperture. Lipschitz control in reverse (on s, in distance after
embedding by `volumeCoordinates`), cost $Pd$.

By itself, this doesn't need any lower bound on the aperture, periodicity,
or integrality of $d^2$. -/
structure ProfileBase (f : R3 → R3) (s : Set R3) (d β P : ℝ) : Prop
    extends Triangular f s β (d ^ 2) where
  numbers : 1 ≤ d ∧ 0 < β ∧ β * d ≤ 1 ∧ 1 ≤ P
  rate (x) : Rate f x (P * d ^ 2)⁻¹ P
  image : MapsTo f s region
  reverse (x y) : x ∈ s → y ∈ s →
    dist (volumeCoordinates x) (volumeCoordinates y) ≤ P * d *
      dist (volumeCoordinates (f x)) (volumeCoordinates (f y))

/-- With Lipschitz control of the slope too. -/
structure Profile (f : R3 → R3) (s : Set R3) (d β P : ℝ) : Prop extends ProfileBase f s d β P where
  across (x y) : x ∈ s → y ∈ s →
    dist (slope f d x) (slope f d y) ≤ P * dist (volumeCoordinates (f x)) (volumeCoordinates (f y))

variable {f g : R3 → R3} {s t : Set R3} {d e β γ P Q : ℝ}

attribute [scoped trop_rule] norm_ez

namespace ProfileBase
variable (h : ProfileBase f s d β P)
include h

theorem slope_col (x) : fderiv ℝ f x ez = d ^ 2 • (slope f d x + ez) := by
  rw [slope, sub_add_cancel, smul_inv_smul₀ (by bill [h.numbers])]

theorem slope_vert (x) : slope f d x 2 = 0 := by
  simp [slope, h.ez_vert, show d ≠ 0 by bill [h.numbers]]

theorem jac (x) (hx : x ∈ s) (v : R3) :
    fderiv ℝ f x v = zoom β (d ^ 2) v + (d ^ 2 * v 2) • slope f d x := by
  rw [zoom_apply]
  have e := h.jac_put _ hx (hor v) (v 2)
  rw [put_hor, h.slope_col, smul_smul, mul_comm (v 2), add_comm (slope f d x),
    smul_add, ← add_assoc, ← put_smul, ← put_add_right, mul_zero, zero_add] at e
  exact e

theorem slope_post (k : ProfileBase g t e γ Q) (x) (hx : f x ∈ t) :
    slope (g ∘ f) (d * e) x =
      slope g e (f x) + (γ / e ^ 2) • slope f d x := by
  rw [slope, fderiv_comp x (k.diff _) (h.diff _), ContinuousLinearMap.comp_apply,
    h.slope_col, map_smul, map_add, k.horizontal _ hx _ (h.slope_vert _), k.slope_col]
  rw [mul_pow, mul_inv_rev, mul_smul, inv_smul_smul₀ (by bill [h.numbers]), smul_add,
    inv_smul_smul₀ (by bill [k.numbers]), ← add_assoc, add_sub_cancel_right,
    smul_smul, div_eq_inv_mul, add_comm]

theorem slope_norm (x) : ‖slope f d x‖ ≤ 8 * P ^ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul]
  bill [h.numbers, (fderiv ℝ f x).le_opNorm ez, (h.rate x).jac_norm]

theorem mono (hp : P ≤ Q) : ProfileBase f s d β Q where
  numbers := by bill [h.numbers, hp]
  rate x := (h.rate x).shrink (by bill [h.numbers, hp])
  toTriangular := h.toTriangular
  image := h.image
  reverse x y hx hy := (h.reverse x y hx hy).trans (by bill [h.numbers, hp])

/-- Local rate in the two scales. Apply the isotropic estimate only
on verticals, adding the known linear part in horizontal derivatives.
No need for a lower bound on the size of a neighborhood on which this
horizontal rule holds — nor for global affinity on meridians (they
can have multiple components). -/
theorem zoom_rate {x} (hx : s ∈ 𝓝 x) {a b r m : ℝ}
    (hm : 0 < m ∧ m ≤ 1 ∧ 0 < r ∧
      β * |a| * r ≤ m / 8 ∧ P ^ 2 * d ^ 2 * |b| * r ≤ m / 8) :
    Rate (fun y => f (x + zoom a b y)) 0 r m := by
  have outer := (h.rate (x + zoom 0 b 0)).shrink (s := m / (2 * P ^ 2 * d ^ 2)) (B := m / 2)
    (by bill [hm, h.numbers])
  have inner := (Rate.clm (zoom 0 b) 0 hm.2.2.1).const_add x
  have hor := (Rate.clm (zoom a 0) 0 hm.2.2.1).smul β
  refine ((((inner.weaken (by bill [hm, h.numbers])).post outer).add hor).weaken
    (by bill [hm, h.numbers])).congr ?_
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp hx
  have hz i : ∀ᶠ y in 𝓝 (0 : R3), x + zoom i b y ∈ ball x δ :=
    (((zoom i b).continuous.continuousAt).const_add x).eventually
      (by simpa only [ContinuousLinearMap.map_zero, add_zero] using! ball_mem_nhds x hδ)
  filter_upwards [hz 0, hz a] with y hz ha
  rw [h.chord (convex_ball ..) hs hz ha (by simp)]
  congr 2
  apply coord_ext <;> simp

theorem label_rate {B : Flat} {x}
    (hx : s ∈ 𝓝 (B.model x)) {a b r m : ℝ}
    (hm : 0 < m ∧ m ≤ 1 ∧ 0 < r ∧
      β * |B.w⁻¹ * a| * r ≤ m / 8 ∧ P ^ 2 * d ^ 2 * |B.r ^ 2 * b| * r ≤ m / 8) :
    Rate (fun y => f (B.model (x + zoom a b y))) 0 r m := by
  simp only [map_add, Flat.model, zoom_zoom]
  exact h.zoom_rate hx hm

end ProfileBase

namespace Profile
variable (h : Profile f s d β P)
include h

/-- An extra cost $PQ$ on top of the outer variation.

Indeed the slope contribution from the inner map gets scaled by
$γ/e^2 ≤ 1/e^3$ (see `slope_post`). Use the inner slope estimate,
then the reverse estimate of the outer map which loses only $Qe$.
-/
theorem slope_dist_post (k : ProfileBase g t e γ Q) (m : MapsTo f s t)
    {x y} (hx : x ∈ s) (hy : y ∈ s) :
    dist (slope (g ∘ f) (d * e) x) (slope (g ∘ f) (d * e) y) ≤
      dist (slope g e (f x)) (slope g e (f y)) +
        P * Q * dist (volumeCoordinates (g (f x))) (volumeCoordinates (g (f y))) := by
  rw [h.slope_post k x (m hx), h.slope_post k y (m hy)]
  refine (dist_add_add_le ..).trans (add_le_add le_rfl ?_)
  rw [dist_smul₀]
  bill [h.numbers, k.numbers, h.across _ _ hx hy, k.reverse _ _ (m hx) (m hy)]

theorem post (k : Profile g t e γ Q) (m : MapsTo f s t) :
    Profile (g ∘ f) s (d * e) (β * γ) (2 * P ^ 2 * Q) where
  numbers := by bill [h.numbers, k.numbers]
  rate x := (((h.rate x).shrink (by bill [h.numbers, k.numbers])).post (k.rate _)).weaken
    (by bill [h.numbers, k.numbers])
  toTriangular := by rw [mul_pow]; exact h.seq k.toTriangular m
  image := k.image.comp m
  reverse x y hx hy := by
    rw [Function.comp_apply, Function.comp_apply]
    bill [h.numbers, k.numbers, h.reverse x y hx hy, k.reverse _ _ (m hx) (m hy)]
  across x y hx hy := (h.slope_dist_post k.toProfileBase m hx hy).trans (by
    rw [Function.comp_apply, Function.comp_apply]
    bill [h.numbers, k.numbers, k.across _ _ (m hx) (m hy)])

theorem mono (hp : P ≤ Q) : Profile f s d β Q where
  toProfileBase := h.toProfileBase.mono hp
  across x y hx hy := (h.across x y hx hy).trans (by bill [hp, h.numbers])

end Profile

/-! ### Circular estimates and shape rescaling -/

theorem convex_region : Convex ℝ region := by
  let T (i : Fin 3) : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
  have : region = T 0 ⁻¹' Icc (-10) 10 ∩ T 1 ⁻¹' Icc (-2) 2 :=
    Set.ext fun x => and_congr abs_le abs_le
  rw [this]
  exact ((convex_Icc ..).linear_preimage (T 0).toLinearMap).inter
    ((convex_Icc ..).linear_preimage (T 1).toLinearMap)

theorem region_zoom {x} (hx : x ∈ region) (hb : 0 < β ∧ β ≤ 1) :
    zoom β 1 x ∈ region := by
  constructor
  · rw [zoom_0, abs_mul]; bill [hb, hx.1]
  · rw [zoom_1, abs_mul]; bill [hb, hx.2]

theorem zoom_period (k : ℤ) : zoom β 1 (period k) = period k := by
  ext i; fin_cases i <;> simp

variable {p : TierBudgets}

namespace Circular
variable (c : Circular p)
include c

theorem lip {x y} (hx : x ∈ region) (hy : y ∈ region) :
    dist (volumeCoordinates x) (volumeCoordinates y) ≤ p.tierBudget 1 * dist x y :=
  (Rate.lip convex_region c.rate hx hy).trans (by bill [])

theorem lip_jac {x y} (hx : x ∈ region) (hy : y ∈ region) :
    dist (fderiv ℝ volumeCoordinates x) (fderiv ℝ volumeCoordinates y) ≤
      p.tierBudget 1 * dist (volumeCoordinates x) (volumeCoordinates y) := by
  obtain ⟨k, hk⟩ := c.lift _ _ hx hy
  have h := Rate.lip convex_region (fun x hx => (c.rate x hx).jac_rate) hx
    ((add_period_mem_ctube k).mpr hy)
  rw [← fderiv_comp_add_right, funext (fun x => volumeCoordinates_add_period x k)] at h
  exact h.trans (by bill [hk])

theorem profile_zoom (hb : 0 < β ∧ β ≤ 1) :
    Profile (zoom β 1) region 1 β (p.tierBudget 2 / β) where
  numbers := by bill [hb]
  rate x := (Rate.clm _ x (by bill [hb])).weaken (by bill [hb])
  toTriangular := by rw [one_pow]; exact Triangular.diagonal ..
  image := fun _ hx => region_zoom hx hb
  reverse x y hx hy := by
    obtain ⟨k, hk⟩ := c.lift _ _ (region_zoom hx hb) (region_zoom hy hb)
    have d := (zoom β⁻¹ 1).dist_le_opNorm (zoom β 1 x) (zoom β 1 y + period k)
    simp only [ContinuousLinearMap.map_add, zoom_zoom, inv_mul_cancel₀ hb.1.ne', one_mul,
      zoom_one, zoom_period] at d
    have l := c.lip hx ((add_period_mem_ctube k).mpr hy)
    rw [volumeCoordinates_add_period] at l
    exact l.trans (by bill [hb, d, hk])
  across x y _ _ := by
    rw [slope, slope, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv, dist_self]
    bill [hb]

end Circular

/-! ### Frame price -/

namespace Profile
variable (h : Profile f s d β P) {B : Flat} (b : Shape B)
include h b

theorem frame_apply (x) (hx : B.model x ∈ s) (v) :
    frame (f ∘ B.model) (B.r * d) x v =
      zoom (β * (B.w⁻¹ * (B.r * d))) 1 v + (v 2) • slope f d (B.model x) := by
  have one : d ^ 2 * (B.r ^ 2 * ((B.r * d) ^ 2)⁻¹) = 1 := by bill [b.r, h.numbers]
  rw [frame, fderiv_comp x (h.diff _) B.model.differentiableAt,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h.jac _ hx, Flat.model, axis,
    zoom_zoom B.w⁻¹, zoom_zoom, one, third_zoom, ← mul_assoc (d ^ 2), one, one_mul]

theorem frame_norm (x) (hx : B.model x ∈ s) (hq : 1 ≤ Q ∧ Within Q B.d 1) :
    ‖frame (f ∘ B.model) (B.r * d) x‖ ≤ 16 * P ^ 2 * Q ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by bill [h.numbers, hq])
  intro v
  rw [h.frame_apply b _ hx]
  refine (norm_add_le ..).trans ((add_le_add (ContinuousLinearMap.le_opNorm ..) le_rfl).trans ?_)
  rw [norm_smul]
  bill [h.numbers, b.r, hq, h.slope_norm (B.model x), abs_entry v 2]

theorem frame_dist (x y) (hx : B.model x ∈ s) (hy : B.model y ∈ s) :
    dist (frame (f ∘ B.model) (B.r * d) x) (frame (f ∘ B.model) (B.r * d) y) ≤
      P * dist (volumeCoordinates (f (B.model x))) (volumeCoordinates (f (B.model y))) := by
  rw [dist_eq_norm_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ (by bill [h.numbers])
  intro v
  rw [sub_apply, h.frame_apply b _ hx, h.frame_apply b _ hy,
    add_sub_add_left_eq_sub, ← smul_sub, norm_smul, ← dist_eq_norm_sub]
  bill [abs_entry v 2, h.across _ _ hx hy, h.numbers]

/-- Paying for a wound placement. Even across strands, no winding loss:
after normalizing by the axes, variation at the model-coordinate stage
is precisely variation of slope. The final circular embedding also has
its derivative Lipschitz in output position. Pay factors only for the
profile price and model sizes. -/
theorem price (c : Circular p) (i : B.D ⊆ s) (a : ℝ)
    (hq : 1 ≤ Q ∧ Within Q B.d 1 ∧ Within Q a 1) :
    Price (fun x => a • volumeCoordinates (f (B.model x))) B.dom (B.r * d)
      (p.tierBudget 2 * P ^ 2 * Q ^ 2) where
  pos := by bill [b.r, h.numbers]
  one := by bill [h.numbers, hq]
  rate x hx := by
    have z := c.rate (f (B.model (x + axis (B.r * d) 0)))
      (by simpa only [ContinuousLinearMap.map_zero, add_zero] using h.image (i hx))
    exact (((h.label_rate (mem_of_superset (b.open_D.mem_nhds hx) i)
      (by bill [b.r, h.numbers, hq])).post z).smul a).weaken (by bill [h.numbers, hq])
  across x y hx hy := by
    have e x (hx : B.model x ∈ s) :
        frame (fun x => a • volumeCoordinates (f (B.model x))) (B.r * d) x =
          a • (fderiv ℝ volumeCoordinates (f (B.model x))).comp
            (frame (f ∘ B.model) (B.r * d) x) := by
      have d := (c.rate _ (h.image hx)).diff.hasFDerivAt.comp x
        ((h.diff _).comp x B.model.differentiableAt).hasFDerivAt
      rw [frame, show fderiv ℝ (fun x => a • volumeCoordinates (f (B.model x))) x = _ from
        (d.const_smul a).fderiv]
      rfl
    rw [e x (i hx), e y (i hy), dist_smul₀, dist_smul₀]
    refine (mul_le_mul_of_nonneg_left (dist_comp_le ..) (norm_nonneg _)).trans ?_
    bill [h.numbers, hq, h.frame_norm b x (i hx) ⟨hq.1, hq.2.1⟩,
      h.frame_dist b x y (i hx) (i hy), (c.rate _ (h.image (i hy))).jac_norm,
      c.lip_jac (h.image (i hx)) (h.image (i hy))]

end Profile

theorem Shape.price {B : Flat} (b : Shape B) (c : Circular p) (hq : 1 ≤ Q ∧ Within Q B.d 1) :
    Price B.place B.dom B.r (p.tierBudget 3 * Q ^ 2) := by
  have g := (c.profile_zoom (β := 1) ⟨one_pos, le_rfl⟩).price b c b.region B.d ⟨hq.1, hq.2, hq.2⟩
  simp only [zoom_one, mul_one] at g
  exact g.mono (by bill [hq])

end

/-! ## Profile of the spine; transporting the split body

We're about to insert the split body T into the larger U by a long
winding, and then build further windings of both bodies.
Let's get profiles on the whole warm zone of the Ward (including
bridges), for stacks of any affordable length.

One induction here pays a factor linear in the number of steps.
We peel off the **innermost** step and apply `slope_dist_post` with
the *whole* remaining stack (for which we have good reverse control
regardless of length as long as it's affordable). This way it's
only the innermost variation that gets multiplied by an overhead
factor. No exponential accumulation in the number of peelings.
-/

namespace Venue
variable (v : Venue)

theorem shapeT : Shape v.T := .of_ward v.ward (by bill []) (by bill []) rfl
theorem shapeU : Shape v.U := .of_ward v.ward (by bill []) (by bill []) rfl

theorem zone : v.w.zone ⊆ region := v.shapeT.region

theorem triangular (i) : Triangular (v.w.spine i) v.w.zone (v.β i) (v.d i ^ 2) := by
  rw [← v.d_pow]
  exact (v.ward.spine i).triangular

theorem profileBase {i} (hi : v.Short i) :
    ProfileBase (v.w.spine i) v.w.zone (v.d i) (v.β i) (v.p.tierBudget 30010) where
  numbers := by bill []
  toTriangular := v.triangular i
  image := fun _ hx => v.zone ((v.ward.spine i).image hx)
  reverse x y hx hy := by
    have h := ((v.ward.spine i).warp y hy 1).min_dist_le_back (volumeCoordinates x)
    rw [(v.ward.spine i).placed x hx, (v.ward.spine i).placed y hy, dist_smul₀] at h
    rw [← d, ← α] at h
    bill [hi, h, dist_le_norm_add_norm (volumeCoordinates x) (volumeCoordinates y),
      v.purse.size _ (v.zone hx), v.purse.size _ (v.zone hy)]
  rate x := by
    let r := (v.p.tierBudget 30010 * v.d i ^ 2)⁻¹
    have h (j : Fin 3) (hj : j ≠ 2) :
        Rate (fun y => v.w.spine i y j • (unitVec j : R3)) x r v.fee := by
      have g := Rate.of_jet (by rw [v.d_pow]; bill [hi])
        (fun k => (v.ward.spine i).jet k x j hj)
      rw [v.d_pow] at g
      refine (g.map (ContinuousLinearMap.toSpanSingleton ℝ (unitVec j : R3))).shrink ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, norm_unitVec]
      bill [hi]
    refine ((((h 0 (by decide)).add (h 1 (by decide))).add
      (.clm (zoom 0 (v.d i ^ 2)) x (by bill []))).weaken (by bill [])).congr ?_
    apply Eventually.of_forall
    intro y; ext j; fin_cases j <;> simp [(v.triangular i).third, unitVec_apply]

theorem slope_shift (i x k) :
    slope (v.w.spine i) (v.d i) (x + period k) = slope (v.w.spine i) (v.d i) x := by
  rw [slope, slope, ← fderiv_comp_add_right,
    funext (fun x => (v.ward.spine i).shift x k), fderiv_add_const]

/-- One step. Reverse and local control even give the across estimate
by brute force — we can eat powers of $d$ here. -/
theorem profile_one :
    Profile (v.w.spine 1) v.w.zone (v.d 1) (v.β 1) (v.p.tierBudget 30020) := by
  have h := v.profileBase (i := 1) (v.short (by bill []))
  refine ⟨h.mono (by bill []), ?_⟩
  intro x y hx hy
  obtain ⟨k, hk⟩ := v.purse.lift x y (v.zone hx) (v.zone hy)
  have lip := Rate.lip convex_univ (fun z _ => (h.rate z).jac_rate)
    (mem_univ x) (mem_univ (y + period k))
  rw [← v.slope_shift 1 y k, slope, slope, dist_sub_right, dist_smul₀]
  have d (a b : Mat 3 3) : dist (a ez) (b ez) ≤ dist a b * ‖ez‖ := by
    rw [dist_eq_norm_sub, dist_eq_norm_sub]
    exact (a - b).le_opNorm ez
  exact (mul_le_mul_of_nonneg_left (d ..) (norm_nonneg _)).trans
    (by bill [lip, hk, h.reverse _ _ hx hy])

private theorem slope_acc (i) (hi : v.Short i) {x y} (hx : x ∈ v.w.zone) (hy : y ∈ v.w.zone) :
    dist (slope (v.w.spine i) (v.d i) x) (slope (v.w.spine i) (v.d i) y) ≤
      i * (v.p.tierBudget 30020 * v.p.tierBudget 30010) *
        dist (volumeCoordinates (v.w.spine i x)) (volumeCoordinates (v.w.spine i y)) := by
  induction i generalizing x y with
  | zero =>
    have h : EqOn (v.w.spine 0) id v.w.zone := fun _ hx => (v.ward.spine 0).base _ hx rfl
    rw [slope, slope, (h.eventuallyEq_of_mem (v.ward.zone_open.mem_nhds hx)).fderiv_eq,
      (h.eventuallyEq_of_mem (v.ward.zone_open.mem_nhds hy)).fderiv_eq]
    simp
  | succ i ih =>
    have he : EqOn (v.w.spine (1 + i)) (v.w.spine i ∘ v.w.spine 1) v.w.zone :=
      fun _ hx => v.ward.spine_add v.twin 1 i hx
    rw [add_comm i, he hx, he hy, v.d_add,
      slope, slope, (he.eventuallyEq_of_mem (v.ward.zone_open.mem_nhds hx)).fderiv_eq,
      (he.eventuallyEq_of_mem (v.ward.zone_open.mem_nhds hy)).fderiv_eq]
    have hj := v.shorter hi (Nat.le_succ _)
    have m := (v.ward.spine 1).image
    refine (v.profile_one.slope_dist_post (v.profileBase hj) m hx hy).trans ?_
    refine (add_le_add (ih hj (m hx) (m hy)) le_rfl).trans ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, add_comm]
    exact le_rfl

/-- Whole (short) stack. -/
theorem profile {i} (hi : v.Short i) :
    Profile (v.w.spine i) v.w.zone (v.d i) (v.β i) (v.p.tierBudget 30030) :=
  ⟨(v.profileBase hi).mono (by bill []),
    fun _ _ hx hy => (v.slope_acc i hi hx hy).trans (by bill [hi, v.le_α i])⟩

/-! ### Temperatures and rooms -/

theorem warm (b) {x} (hx : x - Twin.location b ∈ ctube 1 1) :
    v.w.warm x = 1 := by
  simpa using v.ward.warm_room b _ hx

theorem room_zone (b) {x} (hx : x - Twin.location b ∈ ctube 1 1) :
    x ∈ v.w.zone := by simpa using v.ward.room_mem b hx

theorem room (b) {x} (hx : x - Twin.location b ∈ ctube 1 1) {i} (hi : 0 < i) :
    v.w.spine i x - Twin.location b ∈ ctube 0.313 0.313 := by
  simpa using v.ward.room v.twin b i hi _ hx

/-! ### Label transfer -/

theorem maps {B : Flat} (b : Shape B) (z : B.D ⊆ v.w.zone)
    (i) (a c r : ℝ) (h : B.w⁻¹ * v.β i * a = 1) (e : B.r ^ 2 * v.d i ^ 2 * c = r) :
    Rigging.Maps B (zoom a c ∘ v.w.spine i ∘ B.model) r := by
  have t := ((Triangular.diagonal B.w⁻¹ (B.r ^ 2) B.dom).seq
    (v.triangular i) (fun _ hx => z hx)).seq (.diagonal a c univ) (mapsTo_univ ..)
  rw [h, e] at t
  refine ⟨t, fun x => ?_⟩
  simp only [Function.comp_apply, hor_zoom, b.model_zper, (v.ward.spine i).shift, map_add,
    map_smul]
  rw [show hor (period 1) = 0 by ext j; fin_cases j <;> simp, smul_zero, smul_zero, add_zero]

/-- Insert split body into the larger body, via `v.is`-many windings.
The model sizes and label units are coordinated so that

* this insertion in label coordinates simply preserves longitude
  (on covers), acting on horizontal vectors with identity derivative;
* on native placements it realizes exactly a Twin stack. -/
def bind := v.U.label ∘ v.w.spine v.is ∘ v.T.model

theorem bind_model (x) : v.U.model (v.bind x) = v.w.spine v.is (v.T.model x) :=
  v.shapeU.model_label _

theorem bind_heart {x} (hx : x ∈ v.T.dom) : v.U.model (v.bind x) ∈ v.w.heart := by
  rw [v.bind_model]
  exact (v.ward.spine _).heart v.s_pos hx

theorem bind_mapsTo : MapsTo v.bind v.T.dom v.U.dom :=
  fun _ hx => show 0 < v.w.warm _ by rw [(v.bind_heart hx).1]; exact one_pos

theorem bind_place {x} (hx : x ∈ v.T.dom) :
    v.U.place (v.bind x) = v.roll v.d0 v.is (v.T.place x) := by
  rw [Flat.place, Flat.place, v.bind_model, v.T_d, v.roll_placed (by bill []) v.is hx]
  rfl

theorem bind_maps : Rigging.Maps v.T v.bind 1 :=
  v.maps v.shapeT (Subset.refl _) v.is v.U.w v.U.per 1 (by bill []) (by bill [])

theorem d_integral (i) : ∃ k : ℕ, (k : ℝ) = v.d i ^ 2 :=
  ⟨v.t.m ^ i, by rw [Nat.cast_pow, v.d_pow]⟩

theorem bind_per : ∃ k : ℕ, v.T.per = k * v.U.per := by
  obtain ⟨k, hk⟩ := v.d_integral v.is
  exact ⟨k, by bill [hk]⟩

theorem bind_horizontal (x) :
    hor (v.bind x) = v.U.w • hor (v.w.spine v.is (v.T.model x)) :=
  hor_zoom ..

theorem spine_size (i x) : ‖hor (v.w.spine i x)‖ ≤ 2 * v.fee := by
  refine (norm_le_sum_coord _).trans ?_
  simp
  rw [two_mul]
  exact add_le_add ((v.ward.spine i).jet 0 x 0 (by decide)).norm_le
    ((v.ward.spine i).jet 0 x 1 (by decide)).norm_le

theorem bind_coarse (k x) :
    JetBoundAt k 2 (v.p.tierBudget 220500)⁻¹ (hor ∘ v.bind) x (v.p.tierBudget 220500) := by
  rw [show hor ∘ v.bind = _ from funext v.bind_horizontal]
  have inner := Rate.clm v.T.model x (by bill [] : 0 < (v.p.tierBudget 220500)⁻¹)
  have outer := (v.profileBase v.s_short).rate (v.T.model x)
  refine ((((outer.comp (inner.weaken ?_)).map hor).smul v.U.w).jet k).weaken ?_
  · rw [Flat.model]; bill []
  · rw [norm_smul]
    bill [v.spine_size v.is (v.T.model x), norm_hor_le_one]

theorem bind_fine (k x) (hx : x ∈ v.T.dom) :
    jetSeminorm k 2 v.p.geo⁻¹ (fun y => hor (v.bind (x + zoom 1 (v.p.Rs ^ 3)⁻¹ y))) 0 ≤ v.p.geo := by
  simp only [v.bind_horizontal]
  apply Rate.high
  exact ((((v.profileBase v.s_short).label_rate (B := v.T) (m := v.p.Rs⁻¹)
    (v.ward.zone_open.mem_nhds hx) (by bill [])).map hor).smul v.U.w).weaken
      (by bill [norm_hor_le_one])

theorem bind_room (b) {x} (hx : x ∈ v.T.room b) :
    v.U.model (v.bind x) - Twin.location b ∈ ctube 0.313 0.313 := by
  rw [v.bind_model]
  exact v.room b hx v.s_pos

/-! ### Price at both bodies -/

/-- Price on **both** data bodies. -/
def Dual (f : R3 → R3) (r P : ℝ) : Prop :=
  Price f v.U.dom r P ∧ Price (f ∘ v.bind) v.T.dom r P

namespace Dual
variable {v} {f g : R3 → R3} {r P Q : ℝ}

theorem mono (h : v.Dual f r P) (hp : P ≤ Q) : v.Dual f r Q := ⟨h.1.mono hp, h.2.mono hp⟩

theorem congr (h : v.Dual f r P) (e : EqOn g f v.U.dom) : v.Dual g r P :=
  ⟨h.1.congr v.shapeU.open_dom e, h.2.congr v.shapeT.open_dom (fun _ hx => e (v.bind_mapsTo hx))⟩

theorem post (h : v.Dual f r P) {m : Motion} (g : Cost m Q) (t) :
    v.Dual (m t ∘ f) r ((4 * P * Q) ^ 10) :=
  ⟨h.1.post g t, h.2.post g t⟩

theorem depth (h : v.Dual f r P) {s} (hr : 1 ≤ Q ∧ Within Q s r) :
    v.Dual f s (4 * P * Q ^ 2) :=
  ⟨h.1.depth hr, h.2.depth hr⟩

end Dual

theorem dual {f d β P} (h : Profile f v.w.zone d β P)
    (hp : P ≤ v.p.tierBudget 39000) {a} (ha : Within (v.p.tierBudget 39000) a 1) :
    v.Dual (fun x => a • volumeCoordinates (f (v.U.model x))) (v.U.r * d) (v.p.tierBudget 40000) := by
  constructor
  · exact (h.price v.shapeU v.purse.toCircular (Subset.refl _) _ ⟨by bill [], by bill [], ha⟩).mono
      (by bill [hp, h.numbers])
  · simp only [Function.comp_def, v.bind_model]
    rw [show v.U.r * d = v.T.r * (v.d v.is * d) by bill [h.numbers]]
    exact (((v.profile v.s_short).post h (v.ward.spine _).image).price v.shapeT
      v.purse.toCircular (Subset.refl _) _ ⟨by bill [], by bill [], ha⟩).mono
        (by bill [hp, h.numbers])

theorem dual_roll {i} (hi : v.Short i) :
    v.Dual (v.roll v.U.d i ∘ v.U.place) (v.U.r * v.d i) (v.p.tierBudget 40000) :=
  (v.dual (v.profile hi) (by bill [])
    (a := v.U.d * v.α i) (by bill [hi])).congr fun _ hx => v.roll_placed (by bill []) i hx

/-- Price on T during replay, by factoring through a stack again. -/
theorem replay_price {t} (ht : t ∈ Icc v.s v.f) :
    Price (v.replay t) v.T.dom (v.R t) (v.p.tierBudget 110100) := by
  obtain ⟨i, hi, r, F, c, e⟩ := v.ok.factor t ht
  obtain ⟨m, g, rot⟩ := v.purse.turn
  have hj := v.shorter v.s_short hi.2
  have p := (v.profile hj).price v.shapeT v.purse.toCircular (Subset.refl _) (v.size i)
    (Q := v.p.tierBudget 30100) (by bill [hj])
  refine ((((p.depth ⟨?_, r⟩).post g.cost 1).post (Cost.of_bound c) 0).mono
    (by bill [])).congr v.shapeT.open_dom ?_
  · bill []
  · intro x hx
    rw [Needle.replay, e, v.roll_stack, Flat.place, v.T_d, v.roll_placed (by bill []) i hx,
      Function.comp_apply, Function.comp_apply, rot]
    · rfl
    rw [norm_smul]
    bill [hj, v.purse.size _ (v.zone ((v.ward.spine i).image hx))]

/-- Replay price for a body whose initial position is out of range of
all stacks. -/
theorem parked_price {f s r} (hs : IsOpen s) (p : Price f s r (v.p.tierBudget 98200))
    (far : ∀ x ∈ s, v.p.tierBudget 31000 ≤ ‖f x‖) {t} (ht : t ∈ Icc v.s v.f) :
    Price (v.M t ∘ f) s r (v.p.tierBudget 110100) := by
  obtain ⟨i, hi, _, F, c, e⟩ := v.ok.factor t ht
  refine ((p.post (Cost.of_bound c) 0).mono (by bill [])).congr hs ?_
  intro x hx
  have h := e (f x)
  rw [v.stack_fixed _ (by bill [far x hx]),
      v.stack_fixed _ (by bill [far x hx, v.shorter v.s_short hi.2])] at h
  exact h

end Venue

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
