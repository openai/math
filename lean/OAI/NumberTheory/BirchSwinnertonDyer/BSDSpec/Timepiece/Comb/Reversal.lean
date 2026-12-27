module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.NetSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb.Calculus

/-!
# Strip, reversal and empty seams
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb

variable {A : Type*} [Ring A] {G : Grid A} {I J : Type}
variable {P : G.Pair} {r : ℝ}

namespace Grid.Frame

variable (F : G.Frame I)

lemma onAxes_strip_eq (e : J ↪ I) (i a b) :
    onAxes e ((F.along e).strip i a b) = F.strip (e i) a b :=
  LM.onAxes_diagonal ..

lemma strip_eq_zero (i : I) {a b} (h : b ≤ a) : F.strip i a b = 0 := by
  simp only [strip, Rail.part, max_eq_left h, sub_self]
  exact map_zero diagonal

lemma strip_nonpos (i a) (h : r ≤ 0) : F.strip i a (a + r) = 0 :=
  F.strip_eq_zero i (add_le_of_nonpos_right h)

end Grid.Frame

namespace Slot

/-- Matching the strips, reversal identifies rewrites.
For differing pairs compared by reversal give the strip equality explicitly. -/
lemma Flip.write_eq_of_strip {Q : G.Pair} {s} {U : Slot P r} {V : Slot Q s}
    (h : U.Flip V) {i j : Bool} {a b}
    (range : P.strip i a (a + r) = onAxes yx (Q.strip j b (b + s))) :
    U.write i a = onAxes yx (V.write j b) := by
  rw [← h.write i a j b, ← V.range j b, map_mul, ← range, ← mul_assoc, U.fix]

lemma Flip.write_eq {U : Slot P r} {V : Slot (P.along yx) r} (h : U.Flip V)
    (i : Bool) (a) : U.write (!i) a = onAxes yx (V.write i a) :=
  h.write_eq_of_strip (P.onAxes_strip_eq yx i ..).symm

lemma write_nonpos (U : Slot P r) (h : r ≤ 0) (i a) : U.write i a = 0 := by
  rw [← U.range, P.strip_nonpos i a h, zero_mul]

lemma rep_nonpos (U : Slot P r) (h : r ≤ 0) : U.rep = 0 := U.write_nonpos h ..

end Slot

namespace Weft

variable (W : Weft G)

/-- Reversal identifies rewrites. -/
lemma write_rev (P r i a) :
    (W.slot P r).write (!i) a = onAxes yx ((W.slot (P.along yx) r).write i a) :=
  (W.reverse ..).write_eq i a

lemma write_true (P r a) :
    (W.slot P r).write true a = onAxes yx ((W.slot (P.along yx) r).write false a) :=
  W.write_rev P r false a

end Weft

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Comb
