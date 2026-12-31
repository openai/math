module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateValue

/-!
# States under changes of scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales

variable {c d : {x : ℝ // 0 < x}} {R : Arith}
variable {v : R.Place} {w : (R.scale c).Place} (h : v.Scales w d)
include h

omit h in
private theorem width_scale (d : {x : ℝ // 0 < x}) (a b : ℝ) :
    width (d * a) (d * b) = d * width a b := by
  rw [width,width, mul_max_of_nonneg _ _ d.property.le, mul_sub, mul_zero]

theorem state_iff (f : R.C → ℝ) : w.IsState ((d : ℝ) • f) ↔ v.IsState f := by
  constructor
  · intro a
    refine {
      nonneg := fun X => nonneg_of_mul_nonneg_right (a.nonneg X) d.property
      off := fun {X} hx => (mul_eq_zero.mp (a.off (mt (h.isLocal_iff X).mp hx))).resolve_left
        d.property.ne'
      exact := fun _ _ _ _ _ hy he => mul_left_cancel₀ d.property.ne' (by
        rw [mul_add]; exact a.exact ((h.isLocal_iff _).mpr hy) he)
      tensor := fun A _ hx => mul_left_cancel₀ d.property.ne' (by
        conv => rhs; rw [mul_left_comm]
        exact a.tensor (A.scale c) ((h.isLocal_iff _).mpr hx))
      window := fun x y => mul_left_cancel₀ d.property.ne'
        (((a.iso (h.windowIso (Eq.refl _) (Eq.refl _))).trans (a.window _ _)).trans
          (width_scale d x y))
    }
  · intro a
    refine {
      nonneg := fun X => mul_nonneg d.property.le (a.nonneg X)
      off := fun {X} hx => mul_eq_zero_of_right _ (a.off (mt (h.isLocal_iff X).mpr hx))
      exact := fun _ _ _ _ _ hy he =>
        (congrArg ((d : ℝ) * ·) (a.exact ((h.isLocal_iff _).mp hy) he)).trans (mul_add ..)
      tensor := fun A _ hx =>
        (congrArg ((d : ℝ) * ·) (a.tensor A.unscale ((h.isLocal_iff _).mp hx))).trans
          (mul_left_comm ..)
      window := ?_
    }
    have surj : Function.Surjective (fun x : ℝ => d * x) :=
      fun y => ⟨y / d, mul_div_cancel₀ y d.property.ne'⟩
    intro x y
    obtain ⟨x,rfl⟩ := surj x
    obtain ⟨y,rfl⟩ := surj y
    rw [width_scale]
    exact congrArg ((d : ℝ) * ·)
      ((a.iso (h.windowIso (Eq.refl _) (Eq.refl _))).symm.trans (a.window x y))


theorem extremeState_iff (f : R.C → ℝ) :
    w.IsExtremeState ((d : ℝ) • f) ↔ v.IsExtremeState f := by
  let e := LinearEquiv.smulOfNeZero ℝ (R.C → ℝ) d d.property.ne'
  let t : Set (R.C → ℝ) := {g | w.IsState g}
  have inj (g) {s : Set (R.C → ℝ)} : e g ∈ e '' s ↔ g ∈ s :=
    ⟨by rintro ⟨x,hx,hg⟩; exact e.injective hg ▸ hx, fun hg => ⟨_, hg,rfl⟩⟩
  have ht : e '' {g | v.IsState g} = t := by
    ext g
    obtain ⟨g,rfl⟩ := e.surjective g
    exact (inj _).trans (h.state_iff g).symm
  change e f ∈ t.extremePoints ℝ ↔ _
  rw [← ht, ← image_extremePoints]
  exact inj _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales
