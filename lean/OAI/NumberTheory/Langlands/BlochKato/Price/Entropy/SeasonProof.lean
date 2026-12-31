module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Statements
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Probe
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Measures
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Rectangle

/-!
# Tensor bounds for tails
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {X Y Z W : C}
open MeasureTheory

public theorem tail_rank (r : Rank C) {a} (ha : 0 ≤ a) : TailRank r a where
  nn f := (diamond_tail r ha).nn f
  zero := (diamond_tail r ha).zero
  seq f g := le_min ((diamond_tail r ha).post f g) ((diamond_tail r ha).pre f g)
  block f g := (diamond_tail r ha).block f g
  triangular f g h := (diamond_tail r ha).triangular' f g h

variable (r : Rank C) (f : Mor X Y) (g : Mor Z W)

lemma square : Square (entropy r (probe f)) (entropy r (probe g))
    (entropy r (joint (probe f) (probe g))) where
  left := entropy_shape ..
  right := entropy_shape ..
  both := entropy_shape ..
  prod := entropy_joint r _ _
  rect hz hw hx hy := by rw [←grid_mul_grid, change_rect r _ _ hz hw hx hy]

lemma diagonal (a) :
    entropy r (joint (probe f) (probe g)) (tile a 0 0 1) =
      entropy r (probe (f ⊗ₐ g)) (duo a 1) := by
  apply le_antisymm
  · apply entropy_le r (aid _)
    rintro ⟨_|_, _|_⟩
    · right
      refine ⟨false, rfl, ?_⟩
      rw [Mor.aid_seq]
      change Supplied (aid X ⊗ₐ aid Z) (aid _)
      rw [tMap_aid]
      exact .refl _
    · left; rfl
    · left; rfl
    · right; exact ⟨true, rfl, by rw [Mor.aid_seq]; exact .refl (f ⊗ₐ g)⟩
  · apply entropy_le r (aid _)
    rintro (_|_)
    · right
      refine ⟨(false, false), rfl, ?_⟩
      rw [Mor.aid_seq]
      change Supplied (aid _) (aid X ⊗ₐ aid Z)
      rw [tMap_aid]
      exact .refl _
    · right; exact ⟨(true, true), rfl, by rw [Mor.aid_seq]; exact .refl (f ⊗ₐ g)⟩

lemma lower {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    tail r f a * tail r g b ≤ tail r (f ⊗ₐ g) (a * b) := by
  have h := (square r f g).lower ha hb
  rw [diagonal, probe_high _ _ le_rfl ha, probe_high _ _ le_rfl hb,
    mul_mul_mul_comm a _ b] at h
  unfold tail
  rw [r.dim_mul, NNReal.coe_mul]
  exact h

lemma upper {a} (ha : 0 ≤ a) :
    tail r (f ⊗ₐ g) a ≤ ∫ x : unitInterval, ∫ y : unitInterval,
      max ((x : ℝ) * (y : ℝ) - a) 0 ∂(law r g) ∂(law r f) := by
  have h := (square r f g).upper_tail (law_model r f) (law_model r g) ha
  rw [diagonal, law_mass, law_mass] at h
  rw [tail, r.dim_mul, NNReal.coe_mul]
  exact h

public theorem season (C : Ac.{0}) [Tensor C] : Season C where
  finite _ _ _ _ := inferInstance
  mass r _ _ f := law_mass r f
  hinge r _ _ f := law_hinge r f
  mean r _ _ f := law_mean r f
  id := law_id
  cont r _ _ f := tail_cont r f
  lift r _ _ _ f g _ ha := (diamond_tail r ha).lift_le f g
  desc r _ _ _ f g _ ha := (diamond_tail r ha).desc_le f g
  lower r _ _ _ _ f g := lower r f g
  upper r _ _ _ _ f g := upper r f g
  witness r _ _ f := tail_witness r f

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
