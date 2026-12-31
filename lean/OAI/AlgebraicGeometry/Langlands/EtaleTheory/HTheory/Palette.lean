module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Shared

/-!
# API for projections and divisor cones
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory

open CategoryTheory NumberTheory.Langlands.AG Space

set_option autoImplicit false

/-- Elementary geometry of projections, used for orientation and
polarization. Over an infinite field. -/
class Palette (K : Type) [Field K] : Prop where
  fronts : HasFronts K
  hyper {X : Over (spec K)} {d} {l} (h : SPD X d) (e : IsHyperplane X l) :
    ∃ p : Front X d, p.line = l
  surj {X : Over (spec K)} {d} (p : Front X d) (h : SPD X d) (ne : Nonempty X.left.Pt) :
    Function.Surjective (ptMap p.f.left)
  cone {X : Over (spec K)} {d} (h : SPD X d) :
    ∃ P : Pic X.left → Prop,
      (∀ {l k}, P l → P k → ∀ n : ℕ, P (l + n • k)) ∧
      (∀ l, ∃ p q, P p ∧ P q ∧ l = p-q) ∧
      (∀ {l}, P l → ∃ (p : Front X d) (n : ℕ), 0 < n ∧ p.line = n • l)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory
