module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Berth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dilation

/-!
# Retention data for tapes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

variable {S : Arith} {L : ℝ} {P : PrimePlaces R} {P' : PrimePlaces S}
  {m : TMap R S} {F : GField}

/-- Retention for emitter slots. -/
structure Flotilla (m : TMap R S) (t : ETape P L) (t' : ETape P' L) where
  front : Frontage m t.T t'.T
  berth (B) : Ray.Berth front (fullRay t B) (fullRay t' B)
  radT (p) {u w} (hu : 0 ≤ u) (h : u ≤ w) :
    m.c.Carries (front w (hu.trans h)) (front u hu) (t.radT p u w) (t'.radT p u w)
  res {B C} (w) : C ≤ B →
    m.c.Carries ((berth C).iso w) ((berth B).iso w) (t.res B C w) (t'.res B C w)

/-- Retention for primal slots. -/
structure Convoy (m : TMap R S) (t : Tape P L) (t' : Tape P' L) where
  front : Frontage m t.T t'.T
  berth (B) : Port.Berth front (slot t B) (slot t' B)
  radT (p) {u w} (hu : 0 ≤ u) (h : u ≤ w) :
    m.c.Carries (front u hu) (front w (hu.trans h)) (t.radT p u w) (t'.radT p u w)
  res {B C} (w) : C ≤ B →
    m.c.Carries ((berth B).iso w) ((berth C).iso w) (t.res B C w) (t'.res B C w)

namespace Flotilla

variable {t : ETape P L} {t' : ETape P' L} (f : Flotilla m t t')
  {c : t.Color F} {c' : t'.Color F}

/-- Retention of colors on the generic fiber. -/
def tinted (c : t.Color F) (c' : t'.Color F) : Prop :=
  ∀ B w s, m.subCmp (t.S B w) (t'.S B w) ((f.berth B).iso w) (c.cell B w s) = c'.cell B w s

/-- Retention for emitter color lanes. -/
structure Tow (h : c.Valid) (h' : c'.Valid) where
  berth (B s) : Ray.Berth f.front (ray h B s) (ray h' B s)
  incl (B s w) : m.c.Carries ((berth B s).iso w) ((f.berth B).iso w)
    (c.sat B w s).incl (c'.sat B w s).incl

end Flotilla

namespace Convoy

variable {t : Tape P L} {t' : Tape P' L} (f : Convoy m t t')

/-- Retention for primal color lanes. -/
structure Tow (c : Cargo t F) (c' : Cargo t' F) where
  berth (B s) : Port.Berth f.front (c.port B s) (c'.port B s)
  deliver (B s w) : m.c.Carries ((f.berth B).iso w) ((berth B s).iso w)
    (c.deliver B s w) (c'.deliver B s w)

end Convoy

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
