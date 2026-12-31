module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.StretchBasic
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Grade.Algebra

/-! # Grading for stretches and zooms -/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP

set_option autoImplicit false

noncomputable section

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed ComplexConjugate

namespace Grade
variable (r : ℝ)

@[expose] public section

/-- Grading with real scaling factor. -/
def real (d h : ℤ) : Grade where
  z := r
  bar := AddMonoidHom.id _
  invol := fun _ => rfl
  compatible _ := by rw [map_zpow₀, Complex.conj_ofReal]; rfl
  bar_real _ _ := rfl
  d := d
  bar_d := rfl
  h := h

def stretch : Grade := real r 0 1
def zoom : Grade := real r (-1) 0

lemma stretch_idx (i) : (stretch r).idx i = Stretch.wt i := by
  fin_cases i <;> rfl

lemma stretch_weyl (j) : (stretch r).weyl j = 4 - (j : ℤ) := by
  change ((j : ℤ) - 1) * 0 + (3 - j) * 1 + 1 = _
  omega

lemma zoom_idx : (zoom r).idx = Zoom.wt := rfl

lemma zoom_weyl (j) : (zoom r).weyl j = 1 - (j : ℤ) := by
  change ((j : ℤ) - 1) * (-1) + (3 - j) * 0 + 0 = _
  omega

end

private lemma weight (k : ℕ) (x : ℂ) : (stretch r).W k x ((r : ℂ) ^ k * x) :=
  ⟨by rw [zpow_natCast]; rfl, fun _ _ => by omega⟩

private lemma sub_one (f : Row) (h : f 3 = 0) (i : Fin 4) :
    (stretch r).W (-1 + (stretch r).idx i) (f i) ((r : ℂ) ^ (Stretch.wt i - 1) * f i) := by
  fin_cases i
  · exact weight r 1 _
  · exact weight r 0 _
  · exact weight r 0 _
  · change (stretch r).W _ (f 3) (_ * f 3)
    rw [h, mul_zero]
    exact .zero ..

public section

lemma stretch_rel (s : State) : (stretch r).Rel s (s.stretch r) where
  a i := by rw [State.stretch_a, stretch_idx, zero_add]; exact weight ..
  b i := by rw [State.stretch_b]; exact sub_one r s.b rfl i
  c i := by
    rw [State.stretch_c, stretch_idx]
    exact (weight ..).change
      (show ((Stretch.wt i + 1 : ℕ) : ℤ) = 1 + (Stretch.wt i : ℤ) by omega)
  t i := by rw [State.stretch_t]; exact sub_one r s.t rfl i
  q i := by
    change (stretch r).W (0 + _) _ _
    rw [State.stretch_q, stretch_idx, zero_add]
    exact weight ..
  ψ j := by
    rw [State.stretch_ψ, stretch_weyl]
    by_cases hj : j < 5
    · exact (weight ..).change (by omega)
    · rw [State.ψ, dite_eq_right hj, mul_zero]
      exact .zero ..

variable {r}

lemma zoom_rel (hr : r ≠ 0) (s : State) : (zoom r).Rel s (s.zoom r) := by
  have hz : (zoom r).z ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have z (i) : 0 + (zoom r).idx i = Zoom.wt i := zero_add _
  have v (i) : -1 + (zoom r).idx i = Zoom.wt i - 1 := by rw [zoom_idx]; omega
  exact {
    a i := (W.of_eq hz (s.zoom_a r i)).change (z i).symm
    b i := (W.of_eq hz (s.zoom_b r i)).change (z i).symm
    c i := (W.of_eq hz (s.zoom_c r i)).change (z i).symm
    t i := (W.of_eq hz (s.zoom_t r i)).change (v i).symm
    q i := (W.of_eq hz (s.zoom_q r i)).change (v i).symm
    ψ j := by rw [zoom_weyl]; exact W.of_eq hz (s.zoom_ψ r j)
  }

lemma zoom_w (hr : r ≠ 0) (w : ℝ) :
    (zoom r).W (-(zoom r).d) ((r⁻¹ * w : ℝ) : ℂ) w := by
  have hz := Complex.ofReal_ne_zero.mpr hr
  apply W.of_eq hz
  change _ = (r : ℂ) ^ (1 : ℤ) * _
  rw [zpow_one, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv_cancel_left₀ hz]

end
end Grade

/-! ## Scaling laws for fields -/

public section
open Grade
namespace State

section
variable (r : ℝ) (s : State) (w l : ℝ) (i j : Fin 4)

lemma stretch_det : (s.stretch r).det w = s.det w :=
  (stretch_rel r s).det (.same _ w)

lemma stretch_good : (s.stretch r).Good w l ↔ s.Good w l := by
  rw [Good, Good, stretch_det]

lemma stretch_x :
    (s.stretch r).x w i =
      (r : ℂ) ^ (Stretch.wt i : ℤ) * s.x w i := by
  have h := (stretch_rel r s).x (.same _ w) i
  rw [show -(Grade.stretch r).d = 0 from rfl, zero_add, stretch_idx] at h
  exact h.eq

lemma stretch_k :
    (s.stretch r).k w i =
      (r : ℂ) ^ (Stretch.wt i : ℤ) * s.k w i := by
  have h := (stretch_rel r s).k (.same _ w) i
  rw [zero_add, stretch_idx] at h
  exact h.eq

lemma stretch_z :
    (s.stretch r).z w i =
      (r : ℂ) ^ (-1 + (Stretch.wt i : ℤ)) * s.z w i := by
  have h := (stretch_rel r s).z (.same _ w) i
  rw [stretch_idx] at h
  exact h.eq

lemma stretch_Y :
    (s.stretch r).Y w l i =
      (r : ℂ) ^ (2 - (Stretch.wt i : ℤ)) * s.Y w l i := by
  have h := (stretch_rel r s).Y (.same _ w) l i
  rw [stretch_idx r i] at h
  exact h.eq

lemma stretch_Z :
    (s.stretch r).Z w i =
      (r : ℂ) ^ (1 - (Stretch.wt i : ℤ)) * s.Z w i := by
  have h := (stretch_rel r s).Z (.same _ w) i
  rw [stretch_idx] at h
  exact h.eq

lemma stretch_metric :
    (s.stretch r).metric w l i j =
      (r : ℂ) ^ (-2 + (Stretch.wt i : ℤ) + (Stretch.wt j : ℤ)) * s.metric w l i j := by
  have h := (stretch_rel r s).metric (.same _ w) l i j
  rw [stretch_idx, stretch_idx] at h
  exact h.eq

end

section
variable {r : ℝ} (hr : r ≠ 0) (s : State) (w l : ℝ) (i j : Fin 4)
include hr

lemma zoom_det : (s.zoom r).det w = s.det (r⁻¹ * w) :=
  (zoom_rel hr s).det (zoom_w hr w)

lemma zoom_good : (s.zoom r).Good w l ↔ s.Good (r⁻¹ * w) l := by
  rw [Good, Good, zoom_det hr]

lemma zoom_x :
    (s.zoom r).x w i =
      (r : ℂ) ^ (1 + Zoom.wt i) * s.x (r⁻¹ * w) i :=
  ((zoom_rel hr s).x (zoom_w hr w) i).eq

lemma zoom_k :
    (s.zoom r).k w i =
      (r : ℂ) ^ Zoom.wt i * s.k (r⁻¹ * w) i := by
  have h := (zoom_rel hr s).k (zoom_w hr w) i
  rw [zero_add] at h
  exact h.eq

lemma zoom_z :
    (s.zoom r).z w i =
      (r : ℂ) ^ Zoom.wt i * s.z (r⁻¹ * w) i := by
  have h := (zoom_rel hr s).z (zoom_w hr w) i
  rw [show -(Grade.zoom r).h = 0 from rfl, zero_add] at h
  exact h.eq

lemma zoom_Y :
    (s.zoom r).Y w l i =
      (r : ℂ) ^ (1 - Zoom.wt i) * s.Y (r⁻¹ * w) l i :=
  ((zoom_rel hr s).Y (zoom_w hr w) l i).eq

lemma zoom_Z :
    (s.zoom r).Z w i =
      (r : ℂ) ^ (0 - Zoom.wt i) * s.Z (r⁻¹ * w) i :=
  ((zoom_rel hr s).Z (zoom_w hr w) i).eq

lemma zoom_metric :
    (s.zoom r).metric w l i j =
      (r : ℂ) ^ (Zoom.wt i + Zoom.wt j) * s.metric (r⁻¹ * w) l i j := by
  have h := (zoom_rel hr s).metric (zoom_w hr w) l i j
  rw [show -(Grade.zoom r).h - (Grade.zoom r).bar (Grade.zoom r).h = 0 from rfl, zero_add] at h
  exact h.eq

end

end State
end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP
