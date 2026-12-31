module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Face

/-!
# Product estimate for thin fusion

Through the transition, a test on the Z-slot side is read in Q.
On tight cuts both embeddings are images under mix. Thus, for example,
a binary test whose alternatives span either slot splits every tight cut
image from the opposite side (by cylinder decomposition).

The meet has the product length up to a one-sided error, provided the
second cut has enough rank on all pertinent subslots. Precisely, if the
rank fractions there are ≥ k, use the bound with `r = m B D * k`.
On a window: use evaluated length fractions and require the bound also
on all duration suffixes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

variable (A B : Tape P L) (D E X Z : Box L) (u v : ℝ)

def other (V : (B.S Z v).Cut) : (Q A B D X u v).Cut :=
  (trG A B D E X Z u v).push (F B A E Z v u V)

def wOther (p : Nat.Primes) (a b : ℝ) (V : Sb (P.reduce p a b (B.S Z v).obj)) :
    Sb (P.reduce p a b (Q A B D X u v).obj) :=
  ((P.reduce p a b).map (tr A B D E X Z u v)).push (WF B A E p a b Z v u V)

structure PairingLaws : Prop where
  right {U} (ht : Tight A B D X u U) :
    (mixG A B D X Z u v).push ((tLeft (B.S Z v).gen).sub U) = F A B D X u v U
  left {V} (ht : Tight B A E Z v V) :
    (mixG A B D X Z u v).push ((tRight (A.S X u).gen).sub V) =
      other A B D E X Z u v V

  bound {U V} (hU : Tight A B D X u U) (hV : Tight B A E Z v V)
      (r : ℝ)
      (hr : ∀ z, X.band.lo ≤ z → z ≤ X.band.hi →
        r ≤ rk ((B.resG Z (D.shift z) v).push V)) :
    let Y := other A B D E X Z u v V
    rk (F A B D X u v U ⊓ Y) - r * rk U ∈
      Set.Icc 0 (rk Y - r * (A.S X u).rank)

structure WindowPairingLaws (p : Nat.Primes) (a b : ℝ) : Prop where
  right {U} (ht : WTight A B D p a b X u U) :
    ((P.reduce p a b).map (mix A B D X Z u v)).push
      ((P.place p).rgt a b (B.S Z v) (A.S X u) U) = WF A B D p a b X u v U
  left {V} (ht : WTight B A E p a b Z v V) :
    ((P.reduce p a b).map (mix A B D X Z u v)).push
      ((P.place p).lft a b (B.S Z v) (A.S X u) V) =
        wOther A B D E X Z u v p a b V
  bound {U V} (hU : WTight A B D p a b X u U) (hV : WTight B A E p a b Z v V)
      (e : (P.place p).Eval) (r : ℝ)
      (hr : ∀ z, X.band.lo ≤ z → z ≤ X.band.hi → ∀ c, a ≤ c → c ≤ b →
        r * (b - c) ≤ e.len (((P.reduce p c b).map (B.res Z (D.shift z) v)).push
          (((P.place p).slide a b c b (B.S Z v).obj).push V)).obj) :
    let Y := wOther A B D E X Z u v p a b V
    e.len (WF A B D p a b X u v U ⊓ Y).obj - r * e.len U.obj ∈
      Set.Icc 0 (e.len Y.obj - r * ((b - a) * (A.S X u).rank))

class ProductAPI : Prop where
  generic {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
      {A B : Tape P L} (hA : Ready A) (hB : Ready B)
      {D E X Z} (hD : DualLe D E) (h : Margin X D Z)
      {u v} (hu : E.mass < u) (hv : D.mass < v) :
    PairingLaws A B D E X Z u v
  window {R : Arith} [Ambient R] [IsDense R] {P : PrimePlaces R} {L}
      {A B : Tape P L} (hA : Ready A) (hB : Ready B)
      {D E X Z} (hD : DualLe D E) (h : Margin X D Z)
      {u v} (hu : E.mass < u) (hv : D.mass < v)
      (p) {a b} (hab : a ≤ b) :
    WindowPairingLaws A B D E X Z u v p a b

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
