module

public import OAI.NumberTheory.Langlands.EN.Pixels

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.PixelMap

open MeasureTheory Lab

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Geo K} {H : Ω → Geo K} {A B : Lab K} (E : PixelMap G μ H)

/-- Two-way paste along `s`. -/
def Patch (s : Set Ω) (x y z : State G A) : Prop :=
  ∀ᵐ ω ∂μ, (ω ∈ s → E.image z ω = E.image x ω) ∧
    (ω ∉ s → E.image z ω = E.image y ω)

theorem eq_of_ae_image {x y : State G A}
    (h : ∀ᵐ ω ∂μ, E.image x ω = E.image y ω) : x = y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, ← E.integral_dist_sq,
    ← integral_zero Ω ℝ (μ := μ)]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω h
  simp [h]

namespace Patch

variable {E} {s : Set Ω} {x y z : State G A}

theorem unique {w} (h : E.Patch s x y z) (k : E.Patch s x y w) : z = w := by
  apply E.eq_of_ae_image
  filter_upwards [h,k] with ω h k
  by_cases hm : ω ∈ s
  · rw [h.1 hm, k.1 hm]
  · rw [h.2 hm, k.2 hm]

theorem push (h : E.Patch s x y z) (e : Gate A B) :
    E.Patch s (push e x) (push e y) (push e z) := by
  filter_upwards [h, E.ae_push e x, E.ae_push e y, E.ae_push e z] with ω h hx hy hz
  rw [hx,hy,hz]
  constructor
  · intro hm; rw [h.1 hm]
  · intro hm; rw [h.2 hm]

theorem tens {a b c : State G B} (h : E.Patch s x y z) (k : E.Patch s a b c) :
    E.Patch s (x ⊗ₑ a) (y ⊗ₑ b) (z ⊗ₑ c) := by
  filter_upwards [h, k, E.ae_tens x a, E.ae_tens y b, E.ae_tens z c] with ω h k hx hy hz
  rw [hx,hy,hz]
  constructor
  · intro hm; rw [h.1 hm, k.1 hm]
  · intro hm; rw [h.2 hm, k.2 hm]

theorem preserves {p : ∀ ω, State (H ω) A → Prop} (h : E.Patch s x y z)
    (hx : ∀ᵐ ω ∂μ, p ω (E.image x ω)) (hy : ∀ᵐ ω ∂μ, p ω (E.image y ω)) :
    ∀ᵐ ω ∂μ, p ω (E.image z ω) := by
  filter_upwards [h,hx,hy] with ω h hx hy
  by_cases hm : ω ∈ s
  · rwa [h.1 hm]
  · rwa [h.2 hm]

end Patch
end OAI.NumberTheory.Langlands.EN.PixelMap
