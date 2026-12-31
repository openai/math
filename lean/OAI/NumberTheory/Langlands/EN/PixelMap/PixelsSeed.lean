module

public import OAI.NumberTheory.Langlands.EN.Pixels
import OAI.NumberTheory.Langlands.EN.PixelMap.PixelsClosed
import OAI.MeasureTheory.Langlands.Dense
import OAI.NumberTheory.Langlands.EntropySplit

/-!
# Split from dense tests

To certify that split projection in a new geometry agrees with the
limits of split projections, it is enough to have AE inequalities
against dense witnesses.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN.PixelMap

open MeasureTheory.Langlands Langlands

open _root_.MeasureTheory

variable {K : LabelKit} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {G : Geo K} {H : Ω → Geo K}
  (P : PixelMap G μ H) (s : ∀ A, Set (State G A)) {A B : Lab K}

/-- AE optimality against the given test sets. -/
def Best (x : State G (A.prod B)) (a : State G A) (b : State G B) : Prop :=
  ∀ a' ∈ s A, ∀ b' ∈ s B,
    ∀ᵐ ω ∂μ, dist (P.image x ω) (P.image (a ⊗ₑ b) ω) ≤
      dist (P.image x ω) (P.image (a' ⊗ₑ b') ω)

variable {P s}

theorem Best.all {x : State G (A.prod B)} {a b}
    (h : P.Best s x a b) (hd : ∀ A, Dense (s A)) (a' b') :
    ∀ᵐ ω ∂μ, dist (P.image x ω) (P.image (a ⊗ₑ b) ω) ≤
      dist (P.image x ω) (P.image (a' ⊗ₑ b') ω) :=
  by_dense₂ (hd A) (hd B) (P.isClosed_ae_dist (p := fun _ => (· ≤ ·))
    continuous_const continuous_const continuous_const (by fun_prop)
    (fun _ => isClosed_le continuous_fst continuous_snd)) h a' b'

theorem Best.split_eq {x : State G (A.prod B)} {a b}
    (h : P.Best s x a b) (hd : ∀ A, Dense (s A)) : split x = (a,b) := by
  refine split_eq_of_min _ _ _ fun c d => le_of_sq_le_sq ?_ dist_nonneg
  rw [← P.integral_dist_sq, ← P.integral_dist_sq]
  exact integral_mono_ae (P.integrable_dist_sq ..) (P.integrable_dist_sq ..)
    ((h.all hd c d).mono fun _ h => pow_le_pow_left₀ dist_nonneg h _)

theorem nearest_of_best (hd : ∀ A, Dense (s A))
    (hb : ∀ {A B : Lab K} (x : State G (A.prod B)), x ∈ s _ → ∃ a b, P.Best s x a b) :
    P.Nearest := by
  intro A B x a b
  refine by_dense (hd _) (P.isClosed_ae_dist (p := fun _ => (· ≤ ·)) continuous_id
    continuous_id.splitProj continuous_id continuous_const
    (fun _ => isClosed_le continuous_fst continuous_snd)) ?_ x
  intro x hx
  obtain ⟨c,d,h⟩ := hb x hx
  rw [splitProj, h.split_eq hd]
  exact h.all hd a b

theorem split_nearest_of_best (hd : ∀ A, Dense (s A))
    (hb : ∀ {A B C D : Lab K} (x : State G (A.prod B)) (y : State G (C.prod D)),
      x ∈ s _ → y ∈ s _ → ∃ a b c d, P.Best s x a b ∧ P.Best s y c d ∧
        P.Best s (push (.shuffle ..) (x ⊗ₑ y)) (a ⊗ₑ c) (b ⊗ₑ d)) :
    Split G ∧ P.Nearest := by
  constructor
  · constructor
    intro A B C D x y
    refine by_dense₂ (hd _) (hd _) (isClosed_eq (by fun_prop) (by fun_prop)) ?_ x y
    intro x hx y hy
    obtain ⟨_,_,_,_,hx,hy,hxy⟩ := hb x y hx hy
    rw [hx.split_eq hd, hy.split_eq hd]
    exact hxy.split_eq hd
  · refine nearest_of_best hd ?_
    intro A B x hx
    obtain ⟨_,_,_,_,h,-⟩ := hb x x hx hx
    exact ⟨_,_,h⟩

end OAI.NumberTheory.Langlands.EN.PixelMap
