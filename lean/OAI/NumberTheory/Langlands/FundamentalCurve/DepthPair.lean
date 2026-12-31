module

public import OAI.NumberTheory.Langlands.ContactIdeal
public import OAI.NumberTheory.Langlands.Base.Compact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.Valid

/-! Two-place depth testing. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

variable {B : Base} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

/-- Invariant markers to calibrate at v and infinity simultaneously. -/
structure DepthPair (m : PrimeMotion B.P G) (v : Option Nat.Primes)
    (s t : ℝ) (b d : Profile G) : Prop where
  left : b.ContactTest
  right : d.ContactTest
  left_eq {x y} : Prod.fst x = Prod.fst y → b x = b y
  right_eq {x y} : Prod.fst x = Prod.fst y → d x = d y
  covers : d.Covers b.shadow
  lower {w} : w = v ∨ w = none → ∀ e : (B.compact w).Eval,
    ENNReal.ofReal s ≤ m.contactDepth e b
  upper (w) (e : (B.compact w).Eval) : m.contactDepth e d ≤ ENNReal.ofReal t
  outside {w} : w ≠ v → w ≠ none → ∀ e : (B.compact w).Eval, m.contactDepth e d = 0

class HaveDepthPair : Prop where
  exists_depthPair {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G}
    (hm : m.IsLevel) (v) {s t} (hs : 0 < s) (hst : s < t) :
    ∃ b d, DepthPair m v s t b d

export HaveDepthPair (exists_depthPair)

end OAI.NumberTheory.Langlands.FundamentalCurve
