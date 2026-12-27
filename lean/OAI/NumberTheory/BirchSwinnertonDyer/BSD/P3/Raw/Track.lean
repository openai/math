module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Chord
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PinIce
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.ViewerMark

/-!
# Presenting arithmetic sheet ribbons in a cabin

Albums on sections (`E`) and marked sections (`R`, i.e. band with
the top translated in poles away from the band place).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
open P4 P2 SharedCat Pin Log

namespace Sheet
variable {C : Context} (D : Sheet C) (a : Spokes) (w : Wrd Unit)

abbrev song := (D.tune a w).wide C

abbrev music (p n) := (D.tune a w).freeze C p n

abbrev ClearTop (c : Cabin.Ceiling) : Prop := (D.song a w).High c

end Sheet

namespace Cabin
variable {C : Context} (b : Cabin C)

abbrev cap0 (c : Ceiling) : b.W.Cap := Ctrl.const _ c
abbrev plc0 (v : Place ℚ) : b.W.Plc := Places.const _ v
abbrev dp0 (t : ℝ) : b.W.Depth := Ctrl.const _ t

lemma get0 {v : Place ℚ} {c : Ceiling} {k : ℝ} (e : c v = -k) :
    (b.plc0 v).get (b.cap0 c) = -b.dp0 k :=
  Ctrl.ext (funext fun _ => e)

abbrev micProbe (p : Nat.Primes) (n : ℕ) := probe b.W () p n
abbrev radio (p : Nat.Primes) (n : ℕ) := mic b.W () p n

namespace Covers
variable {b} {D : Sheet C} {a : Spokes}
variable (h : b.Covers D a) (w : Wrd Unit)
variable (p : Nat.Primes)

@[instance_reducible]
def albumE {c} (hc : D.ClearTop a w c) :
    Album b.W () p (b.beatE p D a w c) ((D.song a w).E c) where
  box := (h.lays w).wireBox.boxE (b.cap0 c)
  solid := (h.lays w).spokes (h.lays w).valid_word
  view := ((h.lays w).records.seesE (b.cap0 c) () hc).see
  address := h.addressE p w (b.cap0 c)

@[instance_reducible]
def albumR {c : Ceiling} {v : Place ℚ} {k : ℝ} (l : ℝ) (e : c v = -k) :
    Album b.W () p (b.beatR p D a w v c (l-k)) (((D.song a w).band v).B k l) where
  box := (h.lays w).wireBox.boxR (b.plc0 v) (b.cap0 c) (b.dp0 l - b.dp0 k)
  solid := (h.lays w).solidR ..
  view := (h.lays w).markIntegral () (b.plc0 v) (b.dp0 l) (b.get0 e)
  address := h.addressR p w (b.plc0 v) (b.cap0 c) (b.dp0 l - b.dp0 k)

abbrev albumB (v : Place ℚ) (k l : ℝ) :
    Album b.W () p (b.beatB p D a w v k l) (((D.song a w).band v).B k l) :=
  h.albumR w p l (Finsupp.single_eq_same)

variable (n : ℕ)

abbrev tapeE {c} (hc : D.ClearTop a w c) :
    Tape (b.micProbe p n) ((b.beatE p D a w c).on (W := b.W) () n)
      ((D.music a w p n).E c) :=
  (h.albumE w p hc).tape n

abbrev tapeR {c : Ceiling} {v : Place ℚ} {k : ℝ} (l : ℝ) (e : c v = -k) :
    Tape (b.micProbe p n) ((b.beatR p D a w v c (l-k)).on (W := b.W) () n)
      (((D.music a w p n).band v).B k l) :=
  (h.albumR w p l e).tape n

abbrev tapeB (v : Place ℚ) (k l : ℝ) :
    Tape (b.micProbe p n) ((b.beatB p D a w v k l).on (W := b.W) () n)
      (((D.music a w p n).band v).B k l) :=
  (h.albumB w p v k l).tape n

end Covers
end Cabin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
