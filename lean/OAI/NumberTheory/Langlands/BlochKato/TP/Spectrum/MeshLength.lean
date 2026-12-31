module

public import OAI.NumberTheory.Langlands.BlochKato.TP.MeshLattice
public import OAI.NumberTheory.Langlands.BlochKato.TP.Band.Weight

/-! # Mesh length estimates -/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum

variable {R : Type} [CommRing R] {A : Spectrum R} {E : Point} [Module E.R R]
variable {I : Band} {X : AddSubgroup R} {Y : Band → AddSubgroup R}

namespace Tracks

variable (h : A.Tracks E I X Y) (hi : I.Pos) (d : ℕ) (c : ℝ)
include h hi

theorem dime_le (hy : ∀ J ≤ I, E.dime (Y J) ≤ c * J.weight d) :
    E.dime X ≤ c * I.mass 0 :=
  le_of_tendsto_of_tendsto h.tendsto_total (Band.tendsto_mul_weight hi d c)
    (Eventually.of_forall fun t => t.total_mono hy)

theorem dime_ge (hy : ∀ J ≤ I, c * J.weight d ≤ E.dime (Y J)) :
    c * I.mass 0 ≤ E.dime X :=
  le_of_tendsto_of_tendsto (Band.tendsto_mul_weight hi d c) h.tendsto_total
    (Eventually.of_forall fun t => t.total_mono hy)

theorem dime_eq (hy : ∀ J ≤ I, E.dime (Y J) = c * J.weight d) :
    E.dime X = c * I.mass 0 :=
  le_antisymm (h.dime_le hi d c fun _ hj => (hy _ hj).le)
    (h.dime_ge hi d c fun _ hj => (hy _ hj).ge)

end Tracks

/-- The upper half of tracking. -/
structure Shadows (A : Spectrum R) (E : Point) [Module E.R R]
    (I : Band) (X : AddSubgroup R) (Y : Band → AddSubgroup R) : Prop where
  tidy : E.Tidy X
  sample (J) : J ≤ I → E.Tidy (Y J)
  part (J) : J ≤ I → Y J ≤ A.part J
  upper : Tendsto (fun t : I.Tree => E.loss (t.gather Y) X) I.fine (𝓝 0)

namespace Shadows

variable (h : A.Shadows E I X Y)
include h

/-- Complete upper tracking using length. -/
theorem tracks_of_length {z : ℝ}
    (hz : Tendsto (fun t : I.Tree => t.total (fun J => E.dime (Y J))) I.fine (𝓝 z))
    (hz' : E.dime X ≤ z) :
    A.Tracks E I X Y := by
  refine ⟨h.tidy, h.sample, h.part, ?_, h.upper⟩
  have ht := h.upper.add (hz.const_sub z)
  rw [sub_self, add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => E.loss_nonneg ..) (fun t => ?_)
  rw [← Band.Tree.dime_gather (t.every h.sample) (t.every h.part),
    ← sub_le_iff_le_add', h.tidy.loss_two (Band.Tree.tidy_gather (t.every h.sample))]
  exact sub_le_sub_right hz' _

theorem tracks_weight (hi : I.Pos) (d : ℕ) (c : ℝ)
    (hy : ∀ J ≤ I, E.dime (Y J) = c * J.weight d)
    (hx : E.dime X ≤ c * I.mass 0) :
    A.Tracks E I X Y :=
  h.tracks_of_length ((Band.tendsto_mul_weight hi d c).congr'
    (Eventually.of_forall fun t => (t.total_congr hy).symm)) hx

/-- Complete upper tracking using pull from a tracked ambient. -/
theorem tracks_pull {W : AddSubgroup R} {Z : Band → AddSubgroup R}
    (k : A.Tracks E I W Z) (hx : X ≤ W)
    (hp : ∀ᶠ t : I.Tree in I.fine, X ⊓ t.gather Z ≤ t.gather Y) :
    A.Tracks E I X Y := by
  refine ⟨h.tidy, h.sample, h.part, ?_, h.upper⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k.lower
    (Eventually.of_forall fun _ => E.loss_nonneg ..) (hp.mono fun t ht => ?_)
  calc E.loss X (t.gather Y) ≤ E.loss X (X ⊓ t.gather Z) :=
         h.tidy.loss_mono le_rfl ht
       _ = E.loss X (t.gather Z) := h.tidy.loss_inf_right _
       _ ≤ E.loss W (t.gather Z) := k.tidy.loss_mono hx le_rfl

end Shadows
end OAI.NumberTheory.Langlands.BlochKato.TP.Spectrum
