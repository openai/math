module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Clock
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Warp
public import OAI.NumberTheory.Langlands.BlochKato.TP.RCEnd

/-!
# Gleam: compatible clocks on a Warp
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

open Local Studio

open Function
open scoped DC Tower LiftChain
variable {R D : Type} [Ring R] [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
variable {K L : Set D} {a b c d : D} {s t : ℝ}

/-- A family of clocks compatible with downward transition maps. -/
structure Gleam (p : ℕ) [Fact p.Prime] (X : Warp R D) {ι : Type*} (n : ι → Pin →+o D) where
  clock (m : ℕ) : Clock p (X.F m) n
  down {m k : ℕ} (h : m ≤ k) {K : Set D} {d : D} (i)
      (src : (X.F k).Seen (timer p (n i)) K d)
      (tgt : (X.F m).Seen (timer p (n i)) K d) (r x) :
    ((X.slot K d).down h).f ((((clock k).lit i).act src r).f x) =
      (((clock m).lit i).act tgt r).f (((X.slot K d).down h).f x)

namespace Gleam
variable {p : ℕ} [Fact p.Prime] {X : Warp R D} {ι : Type*} {n : ι → Pin →+o D}
variable (g : Gleam p X n)

abbrev lit (m : ℕ) (i) := (g.clock m).lit i


/-- Action on a slot tower seen at the given axis. -/
def slotAct (i) (h : ∀ m, (X.F m).Seen (timer p (n i)) K d) :
    Light p →+* (X.slot K d ⟶l X.slot K d) :=
  (X.slot K d).assemble (fun m => (g.lit m i).act (h m))
    (fun j => g.down j i _ _)

theorem slotAct_f (i) (h : ∀ m, (X.F m).Seen (timer p (n i)) K d) (r m) :
    (g.slotAct i h r).f m = (g.lit m i).act (h m) r := rfl

theorem slotAct_to (i) (src : ∀ m, (X.F m).Seen (timer p (n i)) K d)
    (tgt : ∀ m, (X.F m).Seen (timer p (n i)) L c)
    (le : d ≤ c) (j : ∀ m, (X.F m).To K d L c) (r) :
    (X.to j).comp (g.slotAct i src r) = (g.slotAct i tgt r).comp (X.to j) := by
  ext m x
  exact (g.lit m i).natural (src m) (tgt m) le (j m) r x

theorem commute_slotAct (i j)
    (h : ∀ m, (X.F m).Seen (timer p (n i)) K d)
    (k : ∀ m, (X.F m).Seen (timer p (n j)) K d) (r s) :
    Commute (g.slotAct i h r) (g.slotAct j k s) :=
  LiftChain.hom_ext _ (fun m => (g.clock m).comm i j (h m) (k m) r s)

end Gleam

end OAI.NumberTheory.Langlands.BlochKato.TP.Local
