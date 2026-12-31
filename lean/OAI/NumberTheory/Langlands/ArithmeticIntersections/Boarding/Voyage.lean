module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Convoy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ConjugationTor

/-!
# Retention through reversal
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

variable {U V : Arith} {r : Reversal R U} {s : Reversal S V} {n : TMap U V}
  (z : Conjugation r s m n)

section

variable {T : ℝ → R.Bundle} {T' : ℝ → S.Bundle}

@[implicit_reducible] def turned (i : Frontage m T T') :
    Frontage n (fun w => r.bundle (T w)) (fun w => s.bundle (T' w)) :=
  fun w hw => z.compare _ _ (i w hw)

def Ray.Berth.turn {i : Frontage m T T'} {X : Ray T} {X' : Ray T'} (d : Ray.Berth i X X') :
    Port.Berth (turned z i) (X.port r) (X'.port s) where
  iso w := z.compare _ _ (d.iso w)
  ev h := z.carries_compare _ _ _ _ (d.ev h)
  rad p _ _ h := z.carries_compare _ _ _ _ (d.rad p h)

end

variable {t : ETape P L} {t' : ETape P' L} (Q : PrimePlaces U) (Q' : PrimePlaces V)

/-- Retention of primal slots from emitter retention on the reversed companion map. -/
def convoy (f : Flotilla m t t') : Convoy n (t.rev r Q) (t'.rev s Q') where
  front := turned z f.front
  berth B := (f.berth B).turn z
  radT p _ _ hu h := z.carries_compare _ _ _ _ (f.radT p hu h)
  res w h := z.carries_compare _ _ _ _ (f.res w h)

theorem convoy_front (f : Flotilla m t t') (w hw) :
    (convoy z Q Q' f).front w hw = z.compare _ _ (f.front w hw) := rfl

/-- Retention of primal colors from emitter retention on the reversed companion map. -/
def voyage {f : Flotilla m t t'} {c : t.Color F} {c' : t'.Color F}
    {h : c.Valid} {h' : c'.Valid} (d : f.Tow h h') :
    (convoy z Q Q' f).Tow (load h r Q) (load h' s Q') where
  berth B k := (d.berth B k).turn z
  deliver B k w := z.carries_compare _ _ _ _ (d.incl B k w)

theorem voyage_exists {f : Flotilla m t t'} {c : t.Color F} {c' : t'.Color F}
    {h : c.Valid} {h' : c'.Valid} (d : f.Tow h h') :
    Nonempty ((convoy z Q Q' f).Tow (load h r Q) (load h' s Q')) :=
  ⟨voyage z Q Q' d⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
