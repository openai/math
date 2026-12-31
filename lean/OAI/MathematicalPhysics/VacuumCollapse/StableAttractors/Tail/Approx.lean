module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcScale

/-!
# Approximate plays in augmented form

The post-[V] H6 fields: high regularity even of the extensions
(e.g. on `p.tail`, by re-extension **after** subtracting the cusp;
see `Graft`).

All equations are exact; nonlinear feed includes the small acceleration.
In a pinned linear problem the acceleration differs from the target
by a small error. Only the *error* has a controlled extension here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail

set_option autoImplicit false

@[expose] public section
noncomputable section

open Aug Set
open Source (Config)
variable {c : Config}

section

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moderate through order k globally. -/
def CMod (K : Scale) (k : ℕ) (f : ℋ (E → F)) : Prop :=
  ∃ r : ℋ ℝ, K.Modt r ∧ Ev (CBd k f r)

/-- Negligible through order k globally. -/
def CNeg (K : Scale) (k : ℕ) (f : ℋ (E → F)) : Prop :=
  ∃ r : ℋ ℝ, K.Negl r ∧ Ev (CBd k f r)

end

/-- A nonlinear approximation (regularity and equations; no
comparison estimate with the baseline here). -/
structure ApproxOK (K : Scale) (b : Play c) (box : Set (X 3)) (p : ℋ (Play c)) : Prop where
  fixed : Ev (p.toStage = b.toStage ∧ p.rates = b.rates)
  feed : Ev (p.feed.Good c)
  solves : Ev p.Solves
  profile : Ev (tsupport p.profile ⊆ box)
  force : CNeg K (c.r + 20000) p.force
  metric : CMod K (99 * c.r / 100) p.g
  slots (k : ℕ) : CMod K k p.slots
  smooth : Ev (COn ⊤ p.slots univ)
  msg (k : ℕ) : CMod K k p.profile
  tail : CMod K (c.r + 20000) p.tail

/-- Pinned linear response (no message variation). We state the tail
condition with zero feed: accelerations don't enter the cusp. -/
structure ApproxLin (K : Scale) (p : ℋ (Play c)) (f : ℋ ER.TenF)
    (x : ℋ (Run c ℝ)) : Prop where
  lin : ∃ e : ℋ ER.TenF, CNeg K (c.r + 18000) e ∧
    Ev (p.Lin univ (.ofForce (f + e)) x ∧ ∀ y : X 4, y 0 ≤ 0 → e y = 0)
  metric : CMod K (99 * c.r / 100) x.g
  slots (k : ℕ) : CMod K k x.slots
  tail : CMod K (c.r + 18000) (p.linTail 0 x)
  past : Ev ((∀ t ≤ 0, x.slots t = 0) ∧ ∀ y : X 4, y 0 ≤ 0 → x.g y = 0)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail
