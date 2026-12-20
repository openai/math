module

public import OAI.NumberTheory.BSD.C03.Slope.Conv
import OAI.NumberTheory.BSD.C03.Slope.BundleTilt
import OAI.NumberTheory.BSD.C03.Slope.TiltFull
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.C08.Grade.Core
import OAI.NumberTheory.BSD.C08.Sections.Conv

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.BSD
open C08.Grade

section

variable {L M P : Type*} [RankLat L] [RankLat M] [RankLat P]
variable {R : Rect L M P} {D : Degree L} {E : Degree M} {F : Degree P}

private theorem converges (d : D.Closed) : Converges D where
  call ha _ hab := d.tendsto_callBetween ha hab
  put ha hb hab := d.tendsto_putBetween ha hab hb
  opt ha _ hab := ⟨_, d.antitone_strictBetween ha hab, d.opt_strictBetween ha hab⟩

private theorem bound {n : ℝ} (d : D.Closed) (e : E.Closed) (f : F.Closed)
    (h : R.Tilted D E F) :
    IntervalBound D F R.left n (E.call (-n)) := by
  have reg {x} (rx : D.reg x) := ((h.cylLower d e f).left rx).1
  refine ⟨R.left_mono, reg, E.call_nonneg _, ?_⟩
  intro x y hx hy hxy t ht
  rw [← f.call_lawBetween (reg hx) (R.left_mono hxy) (reg hy),
    (h.cellConv d e f).left hxy hx hy, sub_eq_add_neg]
  apply (Law.call_mul_add_le ..).trans
  rw [d.call_lawBetween hx hxy hy, d.mass_lawBetween hx hxy hy, e.call_law, ht,
    zero_mul, zero_add, mul_comm]

end

namespace AC.Bundle

variable {A : AC} [A.Tensor] [A.Tilted]
variable (S C : A.Bundle) {X : (S ⊗ᵦ C).Cut} {h : ℝ}

/-- Slot S, coefficient C, product cut X. The penalty constant is
uniform for all points of K and all eligible slot intervals. -/
public theorem grade_estimate
    (size : ∀ s : S.Cut, len (X ⊓ (s ⊗ₛ ⊤)) ≤ h * len s)
    {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    (hK : IsCompact K) {Y : Z → C.Cut} {ψ : Z → ℝ}
    (hY : ContinuousOn Y K) (hψ : ContinuousOn ψ K)
    (lenY : ∀ z ∈ K, len (Y z) = h)
    (upper : ∀ z ∈ K, C.Good (Y z) → C.price (Y z) ≤ ψ z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℝ, 0 ≤ n ∧ ∀ z ∈ K, ∀ a b, S.Good a → S.Good b → a ≤ b →
      len (X ⊓ (a ⊗ₛ ⊤)) = h * len a →
      len (X ⊓ (b ⊗ₛ ⊤)) = h * len b →
      (S ⊗ᵦ C).Good (X ⊓ (b ⊗ₛ ⊤) ⊔ (a ⊗ₛ ⊤)) →
      (S ⊗ᵦ C).price (X ⊓ (b ⊗ₛ ⊤) ⊔ (a ⊗ₛ ⊤)) - (S ⊗ᵦ C).price (a ⊗ₛ ⊤) ≤
        h * (S.price b - S.price a) + (ψ z + ε) * (len b - len a) +
          n * gap (X ⊓ (b ⊗ₛ ⊤)) ((a ⊗ₛ ⊤) ⊔ (⊤ ⊗ₛ Y z)) := by
  refine from_pressure (l := (S.rect C).left) (r := (S.rect C).right)
    (converges S.closed_D) C.closed_D (fun p => converges ((S ⊗ᵦ C).closed_D.penalize p))
    ?_ size hK hY hψ lenY upper hε
  intro n _ y
  have ht := (S.tilted C).penalize 0 (Penalty.one (2*n) y)
  rw [Degree.penalize_zero, Rect.penalty_zero_left, Penalty.one_push] at ht
  exact bound S.closed_D (C.closed_D.penalize _) ((S ⊗ᵦ C).closed_D.penalize _) ht

end AC.Bundle
end OAI.NumberTheory.BSD
