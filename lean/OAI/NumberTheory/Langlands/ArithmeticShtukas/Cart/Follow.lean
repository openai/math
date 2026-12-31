module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Slip

/-! # Compare stamps at a common earlier marker -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
open LatticeModifications PIT Supply Filter

variable {I J : Type} {M : Machine I} {N : Machine J}

def Room (s : Station I) (m : I → Marker) (A : I → Tokens) :=
  s.Before A (fun i => (m i).word)

def Reserves (s : Station I) (A : I → Tokens) :=
  Allowed s.U s.K s.F A ∧ Spare s.U A

/-- When the left stamp is early, its right reflection fits the
corresponding packets. -/
def Bridge.Follows (B : Bridge M N)
    (s : Station I) (m : I → Marker)
    (t : Station J) (n : J → Marker) :=
  ∀ {a b}, B.Wrapped a b →
    Reserves s a.use → Room s m a.use → Room t n b.use

private abbrev foot {B : Bench} (p : Pkt B.N Grade) :=
  Finset.univ.biUnion fun i => word (p.term i)

private lemma foot_eq {B : Bridge M N} {w : B.Ω} {p q}
    (h : (B.enamel w).Wrapped p q) :
    ∀ k, foot p = foot (q k) := by
  cases h
  intro k
  rfl

lemma Bridge.Wrapped.use {B : Bridge M N} {a b} (h : B.Wrapped a b) :
    ∀ᶠ w in B.f, ∀ k, a.use (B.l w) = b.use (B.r w k) := by
  filter_upwards [h] with w hw
  exact foot_eq hw

lemma Bridge.follows {B : Bridge M N} {s : Station I} {t : Station J}
    {m : I → Marker} {n : J → Marker}
    (left : Tendsto B.l B.f s.U.f)
    (right : ∀ P : J → Prop, (∀ᶠ w in B.f, ∀ k, P (B.r w k)) → ∀ᶠ j in t.U.f, P j)
    (inc : ∀ᶠ w in B.f, ∀ k, s.K (B.l w) ≤ t.K (B.r w k) ∧ m (B.l w) = n (B.r w k))
    (pass : Pass s m) :
    B.Follows s m t n := by
  intro a b h ha room
  apply right
  filter_upwards [inc, left.eventually ha.1.valid, left.eventually pass.allowed.valid,
    left.eventually room, h.use] with w k u v r e i
  rw [← (k i).2, ← e i]
  exact (Kit.before_iff (k i).1 u v).mp r

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart
