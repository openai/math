module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Children

/-!
# Away disjointness for scalar motion projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Hub

variable {R : Arith}

/-- For the finite-stage scalar hubs used in motion projection. Disjointness
is only needed between a slot and a pure-away index increment, after we
have already taken a p-index quotient. -/
structure Away (x : Hub R) (P : PrimePlaces R) (K : Set GField) (w : ℝ) : Prop where
  disjoint {p i} : 0 ≤ (i : Ix) → i p = 0 → ∀ {F}, F ∈ K →
    ∀ {f : Profile F.G}, f.Step → i.degree + f.mass ≤ w →
    ∀ {a b}, a ≤ b →
      P.sp p a b x.X (x.L i) ⊓ P.sp p a b x.X (x.slot F f) = ⊥

structure Foundation (x : Hub R) (A : Palettes R) (K : Set GField) (r W : ℝ) :
    Prop extends x.Rooted A K r W where
  away {w i} : Hop W w i → 0 < w → (x.child i).Away A.P K w

end Hub

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
