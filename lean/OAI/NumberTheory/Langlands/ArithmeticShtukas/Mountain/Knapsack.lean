module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Layout
public import Mathlib.Data.Set.Finite.Basic
/-!
# Workspace schedules

Assign uniform years' storage lanes and roles by context-free plans.
The same plan can run at each stop or frame and on both sides of
a specialization leg. The `next` plan absorbs the current sliding
gap into X's seed. This is used for comparing T-square payloads on
the **same** Y ticket, and then accounting for the price.
Use formal joins to ensure next means exactly the region union.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

open Galley Set

/-- A region, possibly represented as a join. -/
inductive Room
  | mk (lane : Set ℕ)
  | join (a b : Room)

namespace Room

@[instance_reducible]
def lanes : Room → Set ℕ
  | .mk s => s
  | .join a b => lanes a ∪ lanes b

@[instance_reducible]
def eval {α : Type*} [Max α] (place : Set ℕ → α) : Room → α
  | .mk s => place s
  | .join a b => eval place a ⊔ eval place b

lemma eval_eq {α : Type*} [Max α] (place : Set ℕ → α)
    (law : ∀ a b, place (a ∪ b) = place a ⊔ place b) (r : Room) :
    r.eval place = place r.lanes := by
  induction r with
  | mk => rfl
  | join a b ha hb => exact (congrArg₂ (· ⊔ ·) ha hb).trans (law ..).symm

end Room

/-- Unary workspace plan. -/
structure Kit where
  rolesSeed : Set ℕ
  rolesTest : Set ℕ
  seed : Room
  test : Room

namespace Kit

structure Fits (k : Kit) : Prop where
  rolesSeed : Layout.Frequent k.rolesSeed
  rolesTest : Layout.Frequent k.rolesTest
  roles_disjoint : Disjoint k.rolesSeed k.rolesTest
  roles_room : Layout.Frequent (k.rolesSeed ∪ k.rolesTest)ᶜ
  seed : k.seed.lanes.Infinite
  test : k.test.lanes.Infinite
  disjoint : Disjoint k.seed.lanes k.test.lanes
  room : (k.seed.lanes ∪ k.test.lanes)ᶜ.Nonempty

abbrev layout {S : Store} (k : Kit) (place : Set ℕ → S.Region) : Layout S :=
  ⟨k.rolesSeed, k.rolesTest, k.seed.eval place, k.test.eval place⟩

end Kit

structure Knapsack where
  X : Kit
  Y : Kit
  gap : Room
  gapX : Room

namespace Knapsack

structure Fits (k : Knapsack) : Prop where
  x : k.X.Fits
  y : k.Y.Fits
  gap : k.gap.lanes.Infinite
  gapX : k.gapX.lanes.Infinite
  seed_le : k.X.seed.lanes ⊆ k.Y.seed.lanes
  test_le : k.X.test.lanes ⊆ k.Y.seed.lanes
  gap_le : k.gap.lanes ⊆ k.Y.seed.lanes
  gapX_le : k.gapX.lanes ⊆ k.Y.seed.lanes
  seed_gap : Disjoint k.X.seed.lanes k.gap.lanes
  test_gap : Disjoint k.X.test.lanes k.gap.lanes
  seed_gapX : Disjoint k.X.seed.lanes k.gapX.lanes
  test_gapX : Disjoint k.X.test.lanes k.gapX.lanes
  disjoint : Disjoint k.gap.lanes k.gapX.lanes

/-- Lane subdivision. -/
def Split (s : Set ℕ) (p : Set ℕ × Set ℕ) : Prop :=
  p.1.Infinite ∧ p.2.Infinite ∧ p.1 ⊆ s ∧ p.2 ⊆ s ∧ Disjoint p.1 p.2

def halve (s : Set ℕ) : Set ℕ × Set ℕ := Classical.epsilon (Split s)

lemma halve_spec {s : Set ℕ} (h : s.Infinite) : Split s (halve s) := by
  let f : ℕ ↪ s := Set.Infinite.natEmbedding s h
  let u (i : ℕ) : Set ℕ := range (fun n => (f (2 * n + i)).val)
  have a i : (u i).Infinite := infinite_range_of_injective fun m n e => by
    have := f.injective (Subtype.ext e)
    omega
  have b i : u i ⊆ s := by rintro _ ⟨n, rfl⟩; exact (f _).property
  refine Classical.epsilon_spec (p := Split s) ⟨(u 0, u 1), a 0, a 1, b 0, b 1,
    disjoint_left.mpr ?_⟩
  rintro _ ⟨m, rfl⟩ ⟨n, e⟩
  have := f.injective (Subtype.ext e)
  omega

/-- Make a knapsack from a pair with spare Y seed space. -/
abbrev pair (X Y : Kit) : Knapsack :=
  let p := halve (Y.seed.lanes \ (X.seed.lanes ∪ X.test.lanes))
  ⟨X, Y, .mk p.1, .mk p.2⟩

lemma pair_fits {X Y : Kit} (x : X.Fits) (y : Y.Fits)
    (a : X.seed.lanes ⊆ Y.seed.lanes) (b : X.test.lanes ⊆ Y.seed.lanes)
    (spare : (Y.seed.lanes \ (X.seed.lanes ∪ X.test.lanes)).Infinite) :
    (pair X Y).Fits := by
  obtain ⟨g, g', p, p', d⟩ := halve_spec spare
  refine ⟨x, y, g, g', a, b, p.trans sdiff_subset, p'.trans sdiff_subset, ?_, ?_, ?_, ?_, d⟩
  · exact disjoint_left.mpr fun _ h z => (p z).2 (.inl h)
  · exact disjoint_left.mpr fun _ h z => (p z).2 (.inr h)
  · exact disjoint_left.mpr fun _ h z => (p' z).2 (.inl h)
  · exact disjoint_left.mpr fun _ h z => (p' z).2 (.inr h)

/-- Take the larger X layout, with new sliding gaps ready. -/
@[instance_reducible]
def next (k : Knapsack) : Knapsack :=
  pair {k.X with seed := k.X.seed.join k.gap} k.Y

lemma Fits.next {k : Knapsack} (h : k.Fits) : k.next.Fits := by
  have d : Disjoint ((k.X.seed.lanes ∪ k.gap.lanes) ∪ k.X.test.lanes) k.gapX.lanes :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h.seed_gapX, h.disjoint⟩, h.test_gapX⟩
  refine pair_fits (X := k.next.X) ?_ h.y (union_subset h.seed_le h.gap_le) h.test_le
    (h.gapX.mono fun _ m => ⟨h.gapX_le m, disjoint_left.mp d.symm m⟩)

  exact ⟨h.x.rolesSeed, h.x.rolesTest, h.x.roles_disjoint, h.x.roles_room,
    h.x.seed.mono subset_union_left, h.x.test, disjoint_union_left.mpr ⟨h.x.disjoint, h.test_gap.symm⟩,
    h.gapX.nonempty.imp fun _ m => disjoint_left.mp d.symm m⟩

/-- Agreement of role allocation across X and Y, with space
for extras at the terminal station. -/
structure Sound (k : Knapsack) : Prop extends k.Fits where
  roles : Disjoint (k.X.rolesSeed ∪ k.Y.rolesSeed) (k.X.rolesTest ∪ k.Y.rolesTest)
  spare : Layout.Frequent
    ((k.X.rolesSeed ∪ k.Y.rolesSeed) ∪ (k.X.rolesTest ∪ k.Y.rolesTest))ᶜ

lemma Sound.next {k : Knapsack} (h : k.Sound) : k.next.Sound :=
  ⟨h.toFits.next, h.roles, h.spare⟩

lemma pair_sound {X Y : Kit} (x : X.Fits) (y : Y.Fits)
    (a : X.seed.lanes ⊆ Y.seed.lanes) (b : X.test.lanes ⊆ Y.seed.lanes)
    (spare : (Y.seed.lanes \ (X.seed.lanes ∪ X.test.lanes)).Infinite)
    (hs : X.rolesSeed = Y.rolesSeed) (ht : X.rolesTest = Y.rolesTest) :
    (pair X Y).Sound := by
  refine ⟨pair_fits x y a b spare, ?_, ?_⟩
  · simpa only [pair, hs, ht, union_self] using y.roles_disjoint
  · simpa only [pair, hs, ht, union_self] using y.roles_room

end Knapsack
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
