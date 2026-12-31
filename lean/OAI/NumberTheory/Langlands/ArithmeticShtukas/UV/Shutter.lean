module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Rim
public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross

/-!
# Changing faces during calendar comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.UV

open LatticeModifications

open PIT Cuisine Tide Supply Emission Projector
open scoped Ac

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {T : Theme I} {T' : Theme J}
variable {x : Years K T} {y : Years K T'}
variable {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable {k : Calendar x b y}
variable {m : T.Records} {n : T'.Records}
local notation "X" D:arg => x.harbor U D m
local notation "Y" D:arg => y.harbor V D n
local notation "P" D:arg => k.harbor D m n

variable {D : Face} (E : Face)

def band (u : (P D).Band) : (P E).Band := ⟨u.atRow, u.good, u.large⟩

variable {p : Batch (x.machine m).N} {p' : Batch (y.machine n).N}
variable {u : (k.harbor D m n).Band}

def shutter (s : Shadow u p p') :
    Shadow (x := X E) (y := Y E) (band E u) p p' :=
  ⟨s.core, ⟨s.strip.pkt, s.strip.left, s.strip.right⟩,
    s.ev, s.go, s.back, s.fst, s.snd⟩

lemma rim_shutter (s : Shadow u p p') (h : (P D).Plugged) (h' : (P E).Plugged)
    (w : Holds (X D) p) :
    rim (shutter E s) h' w = rim s h w := rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.UV
