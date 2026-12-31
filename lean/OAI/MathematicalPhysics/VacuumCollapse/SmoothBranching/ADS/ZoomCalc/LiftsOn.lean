module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Lifting from a nonvanishing set

Extensions across a boundary when the output is controlled as the boundary is
approached. The main use is packet calculus: at zero amplitude we needn't meet
all of the hypotheses of an operation, provided that we have suitable bounds
and return zero there.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn

set_option autoImplicit false

public section
noncomputable section

variable [Zoom]
variable {A R : Type} [Reps A R] {U : Set A} {P : A → Prop}

private theorem tinyK {f : A → K}
    (hp : DetectOn U P) (hf : LiftsOn f {a ∈ U | P a})
    (hold : ∀ p, ∃ Q, DetectOn U Q ∧ (∀ a ∈ U, P a ∨ Q a) ∧
      ∀ a ∈ U, Q a → Price p (f a)) :
    LiftsOn f U := by
  refine limit fun p => ?_
  obtain ⟨Q,hq,hc,h⟩ := hold (p+1)
  let d := mon p
  have hd : 0 < d := mon_pos _
  let g := fun a => f a - Max.max (-d) (Min.min (f a) d)
  refine ⟨g, glue₂ hp hq hc (hf.sub (.max (.const _) (hf.min (.const _))))
    (congr (.const 0) ?_), fun a _ => ?_⟩
  · intro a ha
    have lt := ((h a ha.1 ha.2).high (lt_add_one p)).abs_lt (ExactPrice.mon p).low
    rw [abs_of_pos hd] at lt
    obtain ⟨l,r⟩ := abs_le.mp lt.le
    exact (sub_eq_zero.mpr (by rw [min_eq_left r, max_eq_right l])).symm
  · have e : g a - f a = -(Max.max (-d) (Min.min (f a) d)) := by
      dsimp [g]
      rw [sub_right_comm, sub_self, zero_sub]
    rw [e]
    refine (Price.mon p).of_abs_le ?_
    rw [abs_neg, abs_of_pos hd]
    exact abs_le.mpr ⟨le_max_left ..,
      max_le ((neg_neg_of_pos hd).le.trans hd.le) (min_le_right ..)⟩

variable {B S : Type} [Reps B S] [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [AddCommGroup S] [Module ℝ S] [RepsCart B S]
variable {f : A → B}

/-- Extension criterion using a system of neighborhoods. -/
theorem tiny
    (hp : DetectOn U P) (hf : LiftsOn f {a ∈ U | P a})
    (hold : ∀ p, ∃ Q, DetectOn U Q ∧ (∀ a ∈ U, P a ∨ Q a) ∧
      ∀ a ∈ U, Q a → Price p (f a)) :
    LiftsOn f U := by
  refine coord_iff.mpr fun i => tinyK hp (coord_iff.mp hf i) fun p => ?_
  obtain ⟨Q,hq,hc,h⟩ := hold p
  exact ⟨Q,hq,hc, fun a ha ia => Cart.price_iff.mp (h a ha ia) i⟩

/-- Extension across the zero set when output has a smallness modulus. -/
theorem clip_mod {x : A → K}
    (hx : LiftsOn x U) (hf : LiftsOn f {a ∈ U | x a ≠ 0})
    (hold : ∀ p, ∃ q, ∀ a ∈ U, Price q (x a) → Price p (f a)) :
    LiftsOn f U := by
  refine tiny (.neK hx (.const _)) hf fun p => ?_
  obtain ⟨q,hq⟩ := hold p
  refine ⟨_, .highK hx q, fun a _ => ?_, fun a ha ia => hq a ha ia.price⟩
  rcases eq_or_ne (x a) 0 with e | ne
  · right
    rw [e]
    exact .zero
  · exact .inl ne

/-- Extension across the zero set for a bounded multiple. -/
theorem clip {x : A → K}
    (hx : LiftsOn x U) (hf : LiftsOn f {a ∈ U | x a ≠ 0})
    (hz : ∀ a ∈ U, x a = 0 → f a = 0) {c : ℝ}
    (h : ∀ a ∈ U, x a ≠ 0 → Price c ((x a)⁻¹ • f a)) :
    LiftsOn f U := by
  refine clip_mod hx hf fun p => ⟨p-c, fun a ha hxa => ?_⟩
  rcases eq_or_ne (x a) 0 with e | ne
  · rw [hz a ha e]
    exact .zero
  · have := hxa.smul (h a ha ne)
    rwa [sub_add_cancel, smul_inv_smul₀ ne] at this

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.LiftsOn
