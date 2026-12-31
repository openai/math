module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene

/-!
# Joint probing

Probe matching along an inclusion of scenes. The goal is to transfer
comparison results *to* a subcategory (on the left): prices here are
tested only against allowable backgrounds in the subcategory.

Pairing is a relation, not necessarily a function (different presentations
of the same probe in the subcategory may lead to different price behavior in
the larger category).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

open OC Oscillator
variable {s : Scale} {f : Frame s}
variable {p : ℕ} [Fact p.Prime] {N : Type}

/-- Probe inclusion data for two fixed scenes: a map from trials (not probes!)
into probes that preserves prices and some operations. -/
structure Web (c d : FixedScene f p N) where
  ascend {L : Type} [Finite L] :
    Trial (RayStar N) c.good L → Probe d.D.data L
  pres_price {L : Type} [Finite L] (x) :
    (ascend x).price = (c.D.ofTrial (L := L) x).price
  pres_mul {L : Type} [Finite L] (x y : Trial (RayStar N) c.good L) :
    ascend (x.mul y) = ascend x * ascend y
  pres_pull {L K : Type} [Finite L] [Finite K] (g : K → L) (x) :
    ascend (Trial.pull g x) = (ascend x).pull g
  pres_push {L K : Type} [Finite L] [Finite K] (g : L → K) (x) :
    ascend (Trial.push g x) = (ascend x).push g
  pres_vert {L : Type} [Finite L] (t : ℝ) (x : Trial (RayStar N) c.good L) :
    ascend (x.vert t) = d.D.vert t (ascend x)

namespace Web

variable {c d : FixedScene f p N} (w : Web c d)
variable {L K : Type} [Finite L] [Finite K]

/-- Probes admitting simultaneous presentations: a supremum on the left
and the corresponding supremum on the right. -/
def Match (x : Probe c.D.data L) (y : Probe d.D.data L) : Prop :=
  ∀ (u : Probe c.D.data L) (v : Probe d.D.data L),
    (∀ t, c.D.ofTrial t ≤ x → w.ascend t ≤ y → c.D.ofTrial t ≤ u ∧ w.ascend t ≤ v) →
      x ≤ u ∧ y ≤ v

theorem match_trial (t : Trial (RayStar N) c.good L) : w.Match (c.D.ofTrial t) (w.ascend t) :=
  fun _ _ h => h t le_rfl le_rfl

open Literal in
/-- Slots (literal tensors at ports of the OC incarnation) match. -/
structure Sound : Prop where
  slots {L : Type} [Finite L] (A B : Slots s) {T : Tag N}
    {m : Entries (QpBar p) L (.ofSlots A) (.ofSlots B) T} :
    Valid (localBudget f p) (.ofSlots A) (.ofSlots B) T m →
      w.Match
        (c.reader.read (.ofSlots A) (.ofSlots B) T m)
        (d.reader.read (.ofSlots A) (.ofSlots B) T m)

end Web
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin
