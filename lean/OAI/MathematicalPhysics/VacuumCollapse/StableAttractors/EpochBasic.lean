module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Order of parameter choices

This implements the convention of Timeline (and also hierarchies of
parameters in the arguments used from [V]). Each `Epoch` assigns a
positive integer to each of a sequence of stages. We work at an ordinary,
fixed Epoch; that includes working with the large carrier frequency as in
Conv.1. Theorems are generally for "usual" Epochs (a filter). We can assume,
for example, that the parameter at one stage is bigger than some function
of parameters fixed at earlier stages. When extracting a conclusion we can
ensure finitely many such assumptions from across different arguments
simultaneously.

Two extras at each stage:
* a real pair, unconstrained. For example one can vary the target rate
  after fixing an interval.
* space for further size requests, e.g. subpower scales in the carrier
  frequency.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Filter

namespace Epoch

/-- Size requests at each stage. Ordered by the usual ≤ on ℕ and inclusion
of finite sets (these are for subpower choices; see Epoch.Subpower). -/
abbrev Bounds := ℕ × Finset (ℕ → ℕ → ℝ)
abbrev Raw := Bounds × ℝ × ℝ
abbrev Past (i : ℕ) := (j : ℕ) → j < i → Raw
/-- At each stage, requests legitimately determined by past plays. -/
abbrev Schedule := (i : ℕ) → Past i → Bounds

end Epoch

class Epoch where
  raw : ℕ → Epoch.Raw

namespace Epoch

def past [Epoch] (i : ℕ) : Past i := fun j _ => raw j

def Obeys (s : Schedule) (p : Epoch) : Prop := ∀ i, s i (past i) ≤ (raw i).1

def tails : Filter Epoch where
  sets := {P | ∃ s, {p | Obeys s p} ⊆ P}
  univ_sets := ⟨(fun _ _ => (0, ∅)), Set.subset_univ _⟩
  sets_of_superset := fun ⟨s, h⟩ h' => ⟨s, h.trans h'⟩
  inter_sets := by
    classical
    rintro P Q ⟨s, h⟩ ⟨t, g⟩
    refine ⟨fun i x => s i x ⊔ t i x, ?_⟩
    intro p u
    exact ⟨h (fun i => le_trans le_sup_left (u i)), g (fun i => le_trans le_sup_right (u i))⟩

end Epoch

/-- Eventually, in the hierarchy of parameters: some schedule guarantees the property.
Base-layer notion; see `Epoch.Usually` for the presentation after station installation. -/
def BySchedule (P : [Epoch] → Prop) : Prop := ∀ᶠ p in Epoch.tails, @P p

namespace BySchedule

variable {P Q : [Epoch] → Prop}

theorem mono (h : BySchedule P) (g : ∀ [Epoch], P → Q) : BySchedule Q := Eventually.mono h @g

theorem and (h : BySchedule P) (g : BySchedule Q) : BySchedule (P ∧ Q) := Eventually.and h g

end BySchedule

/-- Only depends on parameters *strictly* before i. -/
def Early (i : ℕ) {α : Sort*} (x : [Epoch] → α) : Prop :=
  ∀ p q : Epoch, (∀ j, j < i → @Epoch.raw p j = @Epoch.raw q j) → @x p = @x q

namespace Epoch

def num [Epoch] (i : ℕ) : ℕ := (raw i).1.1 + 1

theorem num_pos [Epoch] (i : ℕ) : 0 < num i := Nat.succ_pos _

def big [Epoch] (i : ℕ) : ℝ := num i

theorem big_pos [Epoch] (i : ℕ) : 0 < big i := Nat.cast_pos.mpr (num_pos i)

def tiny [Epoch] (i : ℕ) : ℝ := (big i)⁻¹

theorem tiny_pos [Epoch] (i : ℕ) : 0 < tiny i := inv_pos.mpr (big_pos i)

@[instance_reducible] def extend (i : ℕ) (f : Past i) : Epoch :=
  ⟨fun j => if h : j < i then f j h else ((0, ∅), 0, 0)⟩

end Epoch

namespace Early

open Epoch

variable {i j : ℕ} {α β : Sort*} {x : [Epoch] → α}

theorem const (i : ℕ) (x : α) : Early i x :=
  fun _ _ _ => rfl

theorem mono (h : Early i x) (hij : i ≤ j) : Early j x :=
  fun p q r => h p q fun k hk => r k (hk.trans_le hij)

theorem map (h : Early i x) (f : α → β) : Early i (f x) :=
  fun p q r => congrArg f (h p q r)

theorem ap {f : [Epoch] → α → β} (hf : Early i f) (hx : Early i x) : Early i (f x) :=
  fun p q r => congr (hf p q r) (hx p q r)

theorem before (i : ℕ) (x : Past i → α) : Early i (x (past i)) :=
  fun _ _ r => congrArg x (funext fun k => funext (r k))

theorem num (h : i < j) : Early j (num i) :=
  fun _ _ r => congrArg (·.1.1 + 1) (r _ h)

theorem big (h : i < j) : Early j (big i) := (num h).map Nat.cast

theorem tiny (h : i < j) : Early j (tiny i) := (big h).map Inv.inv

theorem extend_past (h : Early i x) [Epoch] : @x (extend i (past i)) = x :=
  h _ _ fun _ hj => dite_eq_left hj

theorem dominates {x : [Epoch] → Bounds} (h : Early i x) :
    BySchedule (x ≤ (raw i).1) := by
  let s : Schedule := fun j p => @x (extend j p)
  refine ⟨s, fun {p} hp => ?_⟩
  have r : @x (extend i (past i)) ≤ (raw i).1 := hp i
  rwa [h.extend_past] at r

theorem lt_num_by_schedule {x : [Epoch] → ℕ} (h : Early i x) :
    BySchedule (x < Epoch.num i) :=
  ((h.map fun x => (x, ∅)).dominates).mono fun h => Nat.lt_succ_of_le h.1

end Early

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
