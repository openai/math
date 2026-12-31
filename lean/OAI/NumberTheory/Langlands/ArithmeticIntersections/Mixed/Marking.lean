module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Good
public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.Study.StudyWitt

/-!
# Marking the motion paths of a flow
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith BLine

local notation "K(" p ")" => Tilt p (Cp p)

/-- Input path for a motion. -/
structure Cue (p : Nat.Primes) where
  y : K(p) → AinfC p
  t : K(p) → ℝ

variable {p : Nat.Primes}

structure Cue.Good (c : Cue p) (S : Study K(p)) (U : Set (BLine K(p))) (a : Scope) : Prop where
  reg : S.WRegOn U c.y
  harm : HarmOn U c.t
  thick {z} : pt z ∈ U → Thick a.δ (c.y z)
  height {z} : pt z ∈ U → c.t z ∈ a.J

variable [LMS.RevalueAPI.{0}]

namespace Stream

variable {R : Arith} {v : R.Place} {X : R.Bundle}

def play (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (c : Cue p) (z : K(p)) :
    e.system (X.row hx) :=
  s.act e hx (c.y z) (c.t z)

/-- All tested paths are marked. -/
def Visible (s : Stream p v X) (e : v.Eval) (hx : 0 < X.rank) (a : Scope)
    (m : Study K(p) → Set (BLine K(p)) → Rack.Gens e.system K(p)) : Prop :=
  ∀ ⦃S : Study K(p)⦄ ⦃U⦄, S.Domain U →
    ∀ ⦃c : Cue p⦄, c.Good S U a → s.play e hx c ∈ m S U (X.row hx)

end Stream

namespace Flow

variable {B : Base} {s : Spindle B.R}

inductive Gen (d : Flow B s) (T : PlaceTower) (p : Nat.Primes) (e : (B.prime p).Eval)
    (S : Study K(p)) (U : Set (BLine K(p))) :
    (A : Row B.R.B) → (K(p) → e.system A) → Prop where
  | play {w} {F} {ι} {r : Request F} {c : Cue p} {a}
      (hU : S.Domain U) (ok : Allowed B T w e ι r) (hx) (hc : c.Good S U a) :
      Gen d T p e S U _ ((d.stream w p ι r).play e hx c)

/-- Marking by all motion paths. -/
def marking (d : Flow B s) (T : PlaceTower) : Marking B :=
  fun p e S U A => { f | Gen d T p e S U A f }

theorem visible (d : Flow B s) {T : PlaceTower} {w} {F} {e} {ι} {r : Request F}
    (ok : Allowed B T w e ι r) (hx) (a) :
    (d.stream w p ι r).Visible e hx a (d.marking T p e) := by
  intro _ _ hU _ hc
  exact Gen.play hU ok hx hc

theorem marking_le {d : Flow B s} {T : PlaceTower} {m : Marking B}
    (h : ∀ {p w F e ι} {r : Request F}, Allowed B T w e ι r → ∀ hx a,
      (d.stream w p ι r).Visible e hx a (m p e)) :
    d.marking T ≤ m := by
  rintro p e S U A f ⟨hU, ok, hx, hc⟩
  exact h ok hx _ hU hc

end Flow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
