module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Mooring

/-!
# The anchor on a note

At the coefficient place, note addresses ensure mooring. The explicit
physical width also lets us use a degree estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
open _root_.CategoryTheory CategoryTheory P4 P2 LegTwist SharedCat
variable {C : Context} (b : Cabin C) (p : Nat.Primes)

abbrev dock (a : Spokes) := b.axis a.root

abbrev lead (p : Nat.Primes) (d : ℝ) : Ceiling := Finsupp.single (.finite p) d

lemma score_lead (a t) :
    (b.score p a (.finite p) t).val =
      b.toll p a (lead p (max t 0)) :=
  congrArg (SBase.ofOrd p) (b.stamp_mark a _ _)

lemma plain_toll (a) (d : NNReal) :
    plain (b.toll p a (lead p d)) =
      (STw.width p (b.dock a) d).val := by
  rw [STw.coe_width_ofTT]
  change plain (SBase.ofOrd p (b.rise a (Finsupp.single _ _))) = _
  rw [b.rise_apply, Pole.uniform_single]
  rfl

lemma score_p (a t) :
    STw.plainCut (b.score p a (.finite p) t) =
      STw.width p (b.dock a) t.toNNReal := by
  apply Subtype.ext
  change plain (b.score p a (.finite p) t).val = _
  rw [score_lead]
  exact b.plain_toll p a t.toNNReal

variable (n : ℕ)
lemma killed_notes (a t) :
    (b.radio p n).Killed (b.notes p a (.finite p) t) (STw.width p (b.dock a) t.toNNReal) := by
  rw [← score_p]
  exact (b.radio p n).killed List.mem_cons_self

lemma anchor (a t) :
    (b.radio p n).Moored (b.notes p a (.finite p) t) (b.dock a) :=
  (b.killed_notes p n a t).moored_width

lemma flood (a) {t : ℝ} {k : ℕ}
    (h : t ≤ (k : ℝ) / (p : ℕ) * Real.log (p : ℕ)) :
    (b.radio p n).Flood (b.notes p a (.finite p) t) (b.dock a) k :=
  (b.killed_notes p n a t).flood_width
    (max_le h (mul_nonneg (by positivity) (Phase.period_pos p).le))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Cabin
