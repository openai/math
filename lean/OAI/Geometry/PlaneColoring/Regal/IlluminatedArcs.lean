module
public import OAI.Geometry.PlaneColoring.Cover.BeamHull
import Mathlib.Analysis.InnerProductSpace.Continuous

public import OAI.Geometry.PlaneColoring.Regal.NodeRealization

/-!
# Illuminated arcs and their infinitesimal order
-/

open OAI.Tactic

@[expose] public section

namespace OAI.Geometry.PlaneColoring.Regal

open Fan Fan.Schema FiniteModel Filter _root_.Topology
open scoped InnerProductSpace

open Set

variable {a b c z θ φ ψ : ℝ}

lemma before_pos (hz : ray z = ray (θ + 3/2)) (ha : z - 3 < a) (haz : a < z) :
    0 < ⟪ray a, ray θ⟫_ℝ := by
  have e : ray (z-3/2) = ray θ := by rw [ray_sub,hz,← ray_sub]; simp
  rw [← e,inner_ray_pos (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma after_neg (hz : ray z = ray (θ + 3/2)) (hza : z < a) (ha : a < z + 3) :
    ⟪ray a, ray θ⟫_ℝ < 0 := by
  have := before_pos hz (a := a-3) (by linarith) (by linarith)
  rwa [ray_sub_three,inner_neg_left,neg_pos] at this

/-- With opposite projections along a short arc, the perpendicular has a lift inside. -/
lemma crossing (hab : a < b)
    (pos : 0 < ⟪ray a, ray θ⟫_ℝ) (neg : ⟪ray b, ray θ⟫_ℝ < 0) :
    ∃ z ∈ Ioo a b, ray z = ray (θ + 3/2) := by
  obtain ⟨v,hv,e⟩ := Cover.close_angle a θ
  rw [← e] at pos neg
  rw [real_inner_comm, inner_ray_pos hv, abs_lt] at pos
  refine ⟨v + 3/2,⟨by linarith,?_⟩,by rw [ray_add,ray_add,e]⟩
  by_contra! h
  rw [inner_ray_neg (abs_le.mpr ⟨by linarith, by linarith⟩)] at neg
  exact not_le.mpr neg (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- In the following open semicircle. -/
def After (a b : ℝ) : Prop := 0 < ⟪ray (a + 3/2), ray b⟫_ℝ

lemma After.lift (h : After a b) : ∃ b' ∈ Ioo a (a + 3), ray b' = ray b := by
  obtain ⟨v,hv,e⟩ := Cover.close_angle (a + 3/2) b
  rw [After,← e,real_inner_comm,inner_ray_pos hv,abs_lt] at h
  exact ⟨v,⟨by linarith, by linarith⟩,e⟩

/-- Convexity of strictly positive projection on the circle. -/
lemma arc_convex (hab : After a b) (hbc : After b c) (hac : After a c)
    (ha : 0 < ⟪ray z, ray a⟫_ℝ) (hc : 0 < ⟪ray z, ray c⟫_ℝ) : 0 < ⟪ray z, ray b⟫_ℝ := by
  obtain ⟨v,⟨v₁,v₂⟩,e⟩ := hab.lift
  obtain ⟨w,⟨w₁,w₂⟩,f⟩ := hac.lift
  have h : After v w := by rwa [After,f,ray_add,e,← ray_add]
  obtain ⟨w',⟨w₃,w₄⟩,g⟩ := h.lift
  obtain rfl := ray_inj (abs_lt.mpr ⟨by linarith, by linarith⟩) g
  rw [real_inner_comm] at ha hc ⊢
  rw [← f] at hc
  rw [← e]
  exact (Cover.dot_short (norm_ray z) v₁.le w₃.le w₂ ha.le hc.le).2 v₁ w₃

/-- Projection positive on the sensed side. -/
def Lit (a θ : ℝ) (t : Bool) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ⟪ray a, ray (shift θ t ε)⟫_ℝ

variable {t u w : Bool}

lemma Lit.congr_eq (h : Lit a θ t) (e : ray a = ray b) : Lit b θ t := by
  rwa [Lit,← e]

private lemma dot_lim (a θ : ℝ) (t : Bool) :
    Tendsto (fun ε => ⟪ray a, ray (shift θ t ε)⟫_ℝ) (𝓝[>] (0:ℝ)) (𝓝 ⟪ray a, ray θ⟫_ℝ) :=
  tendsto_const_nhds.inner ((continuous_ray.tendsto _).comp (shift_tendsto θ t))

lemma Lit.of_pos (h : 0 < ⟪ray a, ray θ⟫_ℝ) : Lit a θ t :=
  (dot_lim _ _ _).eventually (lt_mem_nhds h)

lemma not_lit (ha : ¬ Lit a θ t) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ⟪ray a, ray (shift θ t ε)⟫_ℝ < 0 := by
  rcases lt_trichotomy ⟪ray a, ray θ⟫_ℝ 0 with h|h|h
  · exact (dot_lim _ _ _).eventually (gt_mem_nhds h)
  · unfold Lit at ha
    rcases Cover.orthogonal_pair h with e|e <;> rw [e] at ha ⊢ <;> cases t
    · exact shift_perp_neg θ
    · exact (ha (shift_perp_pos θ)).elim
    · simp only [inner_neg_left,neg_pos] at ha
      exact (ha (shift_perp_neg θ)).elim
    · simpa only [inner_neg_left,neg_neg_iff_pos] using shift_perp_pos θ
  · exact (ha (.of_pos h)).elim

lemma lit_opp_iff (opp : ray φ = -ray θ) : Lit a φ t ↔ ¬ Lit a θ t := by
  constructor
  · intro hv hw
    obtain ⟨ε,h,h'⟩ := (hv.and hw).exists
    rw [ray_shift_neg opp,inner_neg_right] at h
    exact h'.asymm (neg_pos.mp h)
  intro h
  filter_upwards [not_lit h] with ε h
  rwa [ray_shift_neg opp,inner_neg_right,neg_pos]

/-- If some point in a fixed short arc is lit (even a moving point), then
at least one endpoint is lit. -/
lemma lit_endpoint (short : b < a + 3)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ z ∈ Icc a b, 0 < ⟪ray z, ray (shift θ t ε)⟫_ℝ) :
    Lit a θ t ∨ Lit b θ t := by
  by_contra! bad
  obtain ⟨ε,⟨z,hz,pos⟩,na,nb⟩ := (h.and ((not_lit bad.1).and (not_lit bad.2))).exists
  have := (Cover.dot_short ((norm_neg _).trans (norm_ray (shift θ t ε))) hz.1 hz.2 short
    (by simpa only [inner_neg_right,neg_nonneg] using na.le) (by simpa only [inner_neg_right,neg_nonneg] using nb.le)).1
  rw [inner_neg_right,neg_nonneg] at this
  exact pos.not_ge this

def Ahead (θ : ℝ) (t : Bool) (φ : ℝ) (u : Bool) : Prop :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), After (shift θ t ε) (shift φ u ε)

lemma lit_convex (h : Ahead θ t φ u) (h' : Ahead φ u ψ w) (h'' : Ahead θ t ψ w)
    (l : Lit a θ t) (r : Lit a ψ w) : Lit a φ u := by
  filter_upwards [h,h',h'',l,r] using fun _ => arc_convex

variable {H : Cover} {l : Lot} (f : Frame H l) {d e : D}

private lemma stripe_ok (hd : d.ok l) : (stripe d t).ok l := by
  cases t; exact hd.even; exact hd.gap

private lemma stripe_mem (hd : d.ok l) (t : Bool) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), shift (f.angle d) t ε + ε + 3/2 ∈ f.bin (stripe d t) := by
  have := f.lt_nextAngle hd
  filter_upwards [Ioo_mem_nhdsGT (show 0 < (f.nextAngle d - f.angle d)/2 by linarith)] with ε h
  obtain ⟨lo,hi⟩ := h
  cases t
  · simp [shift,stripe]
  · simp only [shift,stripe,↓reduceIte,Frame.bin_gap]
    exact ⟨by linarith, by linarith⟩

lemma ahead_frame (hd : d.ok l) (he : e.ok l) (h : ahead d t e u) :
    Ahead (f.angle d) t (f.angle e) u := by
  filter_upwards [stripe_mem f hd t,stripe_mem f he u] with ε h₁ h₂
  have neg := f.inner_arc_of_bin (stripe_ok hd) (stripe_ok he) h h₁ h₂
  rw [After,real_inner_comm,← neg_neg_iff_pos,← inner_neg_right,← ray_sub_three,inner_ray]
  rw [inner_ray] at neg
  convert neg using 1
  ring_nf

end OAI.Geometry.PlaneColoring.Regal
