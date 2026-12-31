module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Load
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Palettes.Good.Palettes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Good
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Clustered
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ReverseCross

/-!
# Cargo theorem for offset assembly
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

open Mixed

variable {L : ℝ} {A : Palettes R} {S : Set GField} {F : GField}

theorem coprime (h : A.Good S) {t : ETape A.P L} (ht : t.Valid) (hf : F ∈ S)
    (v : FinPlace F) (q : Nat.Primes) (ne : q ≠ v.p) :
    (A.P.place q).Coprime ((A F).place v) := by
  have g := (h.prime hf v.p).1.under ⟨v,rfl⟩
  apply Place.Coprime.symm
  intro a b d e
  exact (ht.places.coprime trivial trivial ne.symm).reduce (g.isLocal (((A F).place v).isLocal_window a b)) d e

variable {R' : Arith} {r : Reversal R R'}

theorem freight {s : Spindle R} {m : ℝ} (hs : s.Closes A S m)
    (Q : PrimePlaces R') (h : A.Good S) (hf : F ∈ S)
    {K : Palette R' F} (g : K.Good)
    (hr : ∀ v, r.Reflects ((A F).place v) (K.place v)) :
    let c := load (hs.color hf) r Q
    let l := (s.color A.P m F).rev r Q
    c.Good l ∧ ∀ v, c.Clustered l K v := by
  refine ⟨good ..,fun v => ?_⟩
  have := h.spec hf v
  have := g.spec v
  exact clustered _ Q (hr v) hs.valid (hs.clustered hf) (coprime h hs.valid hf v)

variable {P : PrimePlaces R} {Q : PrimePlaces R'} {t : ETape P L}
  {p : Nat.Primes}

theorem cross (ht : t.Valid) (hr : r.Reflects (P.place p) (Q.place p))
    {j B C a b} (k : Cross p j B C a b) :
    (slot (t.rev r Q) B).Crosses (slot (t.rev r Q) C) (Q.place p) a b
      (fun w => (t.rev r Q).cross p B C w a b) :=
  ⟨(ht.good_cross hr k).ev, (ht.good_cross hr k).rad⟩

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
