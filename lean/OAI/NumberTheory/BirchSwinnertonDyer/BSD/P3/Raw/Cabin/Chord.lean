module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Groove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pin.Album
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period

/-!
# Sensor addresses of folios

Evaluating a playing box in the sensor gives the explicit slot, at all
precisions. Here the probe prime `p` and the geometric place `v` (e.g.
in the definition of a band) are independent.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open P4 P2 SharedCat Pin LegTwist
variable {C : Context} (b : Cabin C) (p : Nat.Primes)

abbrev bare := SBase p b.I

def tuneCut : Cut b.T →+o Cut (b.bare p) :=
  (TMap.ofHom (SBase.ofOrd p)).cut

def lines (a : Spokes) : List (Cut (b.bare p)) :=
  (b.spokes a).map (b.tuneCut p)

def score (a : Spokes) (v : Place ℚ) (t : ℝ) : Cut (b.bare p) :=
  b.tuneCut p (b.stamp a (mark v t))

abbrev rhythm (a : Spokes) (v : Place ℚ) (t : ℝ) :=
  b.score p a v t :: b.lines p a

def bar (D : Sheet C) : b.bare p :=
  SBase.ofOrd p (b.rect D)

def chord (D : Sheet C) (a : Spokes) (c : Ceiling) : b.bare p :=
  SBase.ofOrd p (b.top D a c)

abbrev desk {p} (ps : List (Cut (b.bare p))) :=
  ps.map STw.plainCut

abbrev pitches (a : Spokes) := b.desk (b.lines p a)
abbrev notes (a : Spokes) (v : Place ℚ) (t : ℝ) := b.desk (b.rhythm p a v t)

abbrev timbre (x : ℝ) (w : Wrd Unit) : Wrd b.I :=
  w.reaxis fun _ => b.axis x

abbrev beatW (D : Sheet C) : Beat b.I p :=
  ⟨1, [], plain (b.bar p D)⟩

abbrev beatE (D : Sheet C) (a : Spokes) (w : Wrd Unit) (c : Ceiling) : Beat b.I p :=
  ⟨b.timbre a.root w, b.pitches p a, plain (b.chord p D a c)⟩

abbrev beatR (D : Sheet C) (a : Spokes) (w : Wrd Unit)
    (v : Place ℚ) (c : Ceiling) (t : ℝ) : Beat b.I p :=
  ⟨b.timbre a.root w, b.notes p a v t, plain (b.chord p D a c)⟩

abbrev beatB (D : Sheet C) (a : Spokes) (w : Wrd Unit) (v : Place ℚ) (k l : ℝ) :=
  b.beatR p D a w v (Finsupp.single v (-k)) (l-k)

/-! ## Evaluation -/

abbrev tuneBeat (w : Wrd b.I) (x : Folio b.T) : Beat b.I p :=
  ⟨w, b.desk (x.ps.map (b.tuneCut p)), plain (SBase.ofOrd p x.d)⟩

variable {b}
lemma Plays.address {y : b.W.Box} {w : Wrd b.I} {x : Folio b.T}
    (h : b.Plays y w x) :
    beat y () p = b.tuneBeat p w x := by
  refine congr (congrArg₂ Beat.mk h.word ?_) ?_
  · let k := (TMap.ofHom (STw.ofTT (I := b.I) p)).cut
    change y.ps.map (k ∘ b.evalCut) = (x.ps.map (b.tuneCut p)).map STw.plainCut
    rw [← List.map_map, h.cuts, List.map_map, List.map_map]
    rfl
  · exact congrArg (STw.ofTT p) h.twist

variable {p} {D : Sheet C} {a : Spokes}

lemma Plays.addressW {y : b.W.Box} (h : b.Plays y 1 (b.cover D)) :
    beat y () p = b.beatW p D :=
  h.address p

namespace Covers
-- redeclare binder order: h then p
variable (h : b.Covers D a)

lemma addressE (p : Nat.Primes) (w) (c) :
    beat ((h.lays w).wireBox.boxE c) () p = b.beatE p D a w (c ()) :=
  (h.playsE w c).address p

lemma addressR (p : Nat.Primes) (w v c t) :
    beat ((h.lays w).wireBox.boxR v c t) () p =
      b.beatR p D a w (v ()) (c ()) (t ()) :=
  (h.playsR w v c t).address p

lemma addressB (p : Nat.Primes) (w v k l) :
    beat ((h.lays w).wireBox.boxB v k l) () p =
      b.beatB p D a w (v ()) (k ()) (l ()) :=
  (h.playsB w v k l).address p

end Covers
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
