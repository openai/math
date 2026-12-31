module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.DiskChart.Disk
public import OAI.NumberTheory.Langlands.Cabin

/-!
# Choice of glacial reading

An endpoint or a padded slot. Arbitrary choices may vary from year
to year. Slots are also allowed *after* reindexing the cabin: thus, for
example, we can compare two readings after a change in order of taking
parameters, while keeping the assets under examination indexed before
the change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

namespace Cabin

variable (c : Cabin) {I : Type}

/-- Two levels, Year and cabin. -/
abbrev Rows (I : Type) := Ix (I := I) (fun _ => c)

abbrev burst (U : UFrame I) : UFrame (c.Rows I) := era U (fun _ => c)

end Cabin

namespace Alps

/-- Slot parameters in one year. Thickness at each component is
scale divided by number of copies. -/
structure Pack (D : DiskChart) (k : Cabin) where
  spin : k.J → D.Spin
  scale : ℝ
  pos : 0 < scale
  copies : k.J → {n : ℕ // 0 < n}

namespace Pack

variable {D : DiskChart} {k : Cabin} (a : Pack D k)

def time (j : k.J) : ℝ := a.scale / ((a.copies j).val : ℝ)

lemma copies_pos (j : k.J) : (0 : ℝ) < (a.copies j).val :=
  Nat.cast_pos.mpr (a.copies j).property

lemma tpos (j : k.J) : 0 < a.time j := div_pos a.pos (a.copies_pos j)

lemma product (j : k.J) : (a.copies j).val * a.time j = a.scale :=
  mul_div_cancel₀ _ (a.copies_pos j).ne'

end Pack


inductive Policy (D : DiskChart) (c : Cabin) (I : Type)
  | ep (e : Bool) (spin : I → c.J → D.Spin)
  | slot (k : Cabin) (r : k.Reindex c) (e : Bool) (a : I → Pack D k)

namespace Policy

variable {D : DiskChart} {c k : Cabin} {I J : Type}

def pre (p : J → I) : Policy D c I → Policy D c J
  | .ep e s => .ep e (s ∘ p)
  | .slot k r e a => .slot k r e (a ∘ p)

lemma pre_id (w : Policy D c I) : w.pre id = w := by cases w <;> rfl

lemma pre_pre {L} (r : J → I) (s : L → J) (w : Policy D c I) :
    (w.pre r).pre s = w.pre (r ∘ s) := by cases w <;> rfl

variable {U : UFrame I} {V : UFrame J}

/-- Ways to realize the same readings after changing Year distribution.
Typical use: varying slot after reindexing cabin ↔ repeat a year and
then read slots differing literally between the repetitions. -/
inductive Replay (p : V.Reindex U) : Policy D c I → Policy D c J → Prop
  | pre (w) : Replay p w (w.pre p)
  | slot {k : Cabin} (r : k.Reindex c) (e : Bool) (a : I → Pack D k) (b : J → Pack D c)
      (f : J → c.J → k.J)
      (tendsto : Filter.Tendsto (fun x => ⟨p x.1,f x.1 x.2⟩)
        (c.burst V).f (k.burst U).f)
      (back : ∀ j x, r (f j x) = x)
      (spin : ∀ j x, (b j).spin x = (a (p j)).spin (f j x))
      (copies : ∀ j x, (b j).copies x = (a (p j)).copies (f j x))
      (scale : ∀ j, (b j).scale = (a (p j)).scale) :
      Replay p (.slot k r e a) (.slot c (.id _) e b)

/-- Comparing with a native slot on the reindexed cabin. -/
inductive Recore (r : k.Reindex c) : Policy D c I → Policy D k I → Prop
  | slot (e) (a : I → Pack D k) :
      Recore r (.slot k r e a) (.slot k (.id _) e a)

end Policy
end Alps
end OAI.NumberTheory.Langlands.ArithmeticShtukas
