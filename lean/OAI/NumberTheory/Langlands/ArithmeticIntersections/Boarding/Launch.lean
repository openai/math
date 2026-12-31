module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Convoy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Align.Retention
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding.Tow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETransportClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.MapClosure

/-!
# Retention of spindle assemblies
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding

open scoped Ac
open Arith

variable {R : Arith}

open Filter
noncomputable section

section

variable {S : Arith} {L : ℝ} {P : PrimePlaces R} {P' : PrimePlaces S}
  {m : Arith.Map R S} {t : ETape P L} {t' : ETape P' L}
  {f : ETape.Map (t.map m P') t'}

def sail (hf : f.Valid) (hi : f.IsIso) : Flotilla m.toTMap t t' where
  front w hw := (hi.1 w hw).iso
  berth B := ⟨fun w => (hi.2 B w).iso, fun {_} hw => hf.ev B hw, fun p => hf.radS p B⟩
  radT p _ _ hu h := hf.radT p hu h
  res w := hf.res w

theorem sail_tinted (hf : f.Valid) (hi : f.IsIso) {F : GField}
    {c : t.Color F} {c' : t'.Color F} (h : f.Retains c c') :
    (sail hf hi).tinted c c' := h

end

open Mixed

variable {U : Arith} {m : Arith.Map R U} {s : Spindle R} {t : Spindle U}
  {K S S' : Set GField} {r r' : ℝ} {A : Palettes R} {A' : Palettes U}

variable [Coherent R] [Coherent U]

/-- Retention for a pair of aligned spindles. For primal retention
apply `convoy` and `voyage`. For both orientations all crossings
are kept by `berth_cross`. -/
theorem launch (e : s.Align m t K) (hs : s.Closes A S r) (ht : t.Closes A' S' r')
    (bot : ⊥ ∈ K) (hm : m.Strong)
    (hp : ∀ p, m.place (A.P.place p) = A'.P.place p) :
    ∃ f : Flotilla m.toTMap (s.complete A.P r) (t.complete A'.P r'),
      f.front = e.iso ∧
      ∀ F, F ∈ K → ∀ (hF : F ∈ S) (hF' : F ∈ S'),
      f.tinted (s.color A.P r F) (t.color A'.P r' F) ∧
      Nonempty (f.Tow (hs.color hF) (ht.color hF')) := by
  have := ETape.MapTheory.proved
  have := ETape.TransportAPI.proved
  obtain ⟨hf,hi,h⟩ := e.retention hs ht bot hm hp
  refine ⟨sail hf hi, ?_, fun F k hF hF' =>
    have p := sail_tinted hf hi (h F k hF hF')
    ⟨p, Flotilla.tow p ..⟩⟩
  funext w hw
  exact IsoA.ext (e.lift_T ..)

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Boarding
