module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Convoy
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Lanes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpecVisible

/-!
# Tow from generic color retention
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

theorem sat_subCmp (m : AddMap R S) (A : R.Bundle) (A' : S.Bundle)
    (i : IsoA (m.c A.obj) A'.obj) {X : A.Cut} (hX : A.Rational X) :
    A'.sat (m.subCmp A A' i X) = m.c.subVia i (A.sat X) := by
  obtain ⟨B,q,p,_,_,hi,hk,hp⟩ := AddMap.exists_quot_subCmp A A' i hX
  have cp : m.c.Carries i (.refl _) q p := (Mor.seq_aid _).trans hi.symm
  rw [hp, hk, Bundle.sat_ker, Bundle.sat_ker, cp.subVia_ker m.exactC]

namespace Flotilla

variable {t : ETape P L} {t' : ETape P' L} {f : Flotilla m t t'}
  {c : t.Color F} {c' : t'.Color F}

theorem tow (hf : f.tinted c c') (h : c.Valid) (h' : c'.Valid) :
    Nonempty (Tow f h h') := by
  have d (B s w) :
      m.c.subVia ((f.berth B).iso w) (c.sat B w s) = c'.sat B w s := by
    unfold ETape.Color.sat
    rw [← hf B w s, sat_subCmp _ _ _ _ (h.rational ..)]
  choose j hj using fun B s w => m.exactC.carries_incl (d B s w)
  refine ⟨⟨fun B s => ⟨j B s, fun {_} hw =>
    (hj B s _).seq ((f.berth B).ev hw), ?_⟩, hj⟩⟩
  intro p u w le
  apply left_leg (hj B s u) (Sb.incl_monic _)
  dsimp only [ray]
  rw [h.rad_incl p B s le, h'.rad_incl p B s le]
  exact (hj B s w).seq ((f.berth B).rad p le)

end Flotilla

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
