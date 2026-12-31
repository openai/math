module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Profile

/-!
# Services from coupon duality

A reduced interface for users who don't need the full conclusion.
Use as an explicit hypothesis until the assembly proves it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Price

namespace Room

variable {k I : Type} [NormedField k] [IsUltrametricDist k]
  {s s' : Set I} (C : Room k s) (D : Room k s')

/-- D gives bounds respected by every read-only supply of C. -/
def Honors : Prop :=
  ∀ t : Test k I, t.On s → ∀ x y : C.V, C.toPre.Deal t.Q x t.P y →
    D.profile t * C.h y ≤ C.h x

/-- Profile-coordinate optimizer, denominator normalized to one. -/
def Hit (t : Test k I) : Prop :=
  ∃ z, C.h (C.toPre.eval t.Q z) = 1 ∧ C.h (C.toPre.eval t.P z) = C.profile t

end Room

class DualityAPI : Prop where
  honors {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s s' : Set I} {C : Room k s} {D : Room k s'} : s.Nonempty → C.Pass D → C.Honors D

  relative {k I : Type} [NormedField k] [IsUltrametricDist k]
    {p : Finset I} (hp : p.Nonempty) (C : Room k (p : Set I))
    {t : Test k I} (ht : t.On p) :
    ∃ D : Room k (p : Set I), Nonempty (C.Hom D) ∧
      (t.Q ≠ 0 → D.Hit t) ∧
      ∀ {s : Set I} (R : Room k s), (p : Set I) ⊆ s → C.Honors R →
        R.profile t ≤ D.profile t

  absolute {k I : Type} [NormedField k] [IsUltrametricDist k]
    {p : Finset I} (hp : p.Nonempty) {w : ℝ} (hw : 0 ≤ w) (hw' : p.card = 1 → w = 0)
    {t : Test k I} (ht : t.On p) :
    ∃ D : Room k (p : Set I), D.width p = w ∧
      (t.Q ≠ 0 → D.Hit t) ∧
      ∀ {s : Set I} (R : Room k s), (p : Set I) ⊆ s → R.width p = w →
        R.profile t ≤ D.profile t

  zero {k I : Type} [NormedField k] [IsUltrametricDist k]
    {s s' : Set I} (C : Room k s) (D : Room k s')
    {p : Finset I} : Active s p → Active s' p → C.width p = 0 → D.width p = 0 →
      ∀ {t : Test k I}, t.On p → C.profile t = D.profile t

  room (k : Type) [NormedField k] [IsUltrametricDist k]
    {I : Type} (s : Set I) :
    ∃ C : Room k s, (∀ p, Active s p → C.width p = 0) ∧
      ∀ x, ∃ a : k, C.h x = ‖a‖

end OAI.NumberTheory.Langlands.BlochKato.Price
