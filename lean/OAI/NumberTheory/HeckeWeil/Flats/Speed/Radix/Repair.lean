module
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Bag
public import OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix.Pair

/-!
# Correct sparse color mismatches

When the color set grows, our color pairing bound may bill too much on a full array.
After the two-sort mixer, only a few errors remain (for correct tags).
Pack them first (this just needs pairing with a *binary* color mask).
Then we can afford to pair by actual colors on a short prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix

open scoped Classical

variable {I α C : Type} [Bus C] [Finite (Pin C)]

section zone

variable (P : I → Prop) [Finite I]

/-- Pair by color on a zone only. -/
def zone (want has : I → C) (x : I → α) : I → α :=
  let y := gatherColor (fun i : Subtype P => want i) (fun i => has i) (fun i => x i)
  fun i => if h : P i then y ⟨i, h⟩ else x i

lemma zone_same (want has : I → C) (x : I → α) : Same (zone P want has x) x := by
  let e := matchColor (fun i : Subtype P => want i) (fun i => has i)
  refine ⟨Equiv.Perm.ofSubtype e, fun i => ?_⟩
  by_cases h : P i
  · simp only [Equiv.Perm.ofSubtype_apply_of_mem e h, zone, dite_eq_left h]; rfl
  · simp only [Equiv.Perm.ofSubtype_apply_of_not_mem e h, zone, dite_eq_right h]

private lemma pop_sub (p : I → Prop) :
    pop (fun i : Subtype P => p i) + pop (fun i => ¬ P i ∧ p i) = pop p := by
  rw [show pop (fun i : Subtype P => p i) = pop (fun i => P i ∧ p i) from
    Nat.card_congr ⟨fun i => ⟨i.1, i.1.2, i.2⟩, fun i => ⟨⟨i.1, i.2.1⟩, i.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩]
  let := Fintype.ofFinite I
  rw [pop_eq, pop_eq, pop_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : P i <;> simp [h]

/-- If things are right outside and populations match globally,
populations match on zone too, so get complete correction. -/
lemma zone_ok (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (outside : ∀ i, ¬ P i → color (x i) = want i) (i : I) :
    color (zone P want (fun j => color (x j)) x i) = want i := by
  by_cases pi : P i
  case neg =>
    simp only [zone, dite_eq_right pi]; exact outside _ pi
  simp only [zone, dite_eq_left pi, gatherColor]
  refine matchColor_eq (fun j : Subtype P => want j) (fun j => color (x j)) ?_ ⟨i, pi⟩
  intro c
  have out : (fun i => ¬ P i ∧ want i = c) = (fun i => ¬ P i ∧ color (x i) = c) := by
    ext i
    by_cases p : P i
    · simp [p]
    · rw [outside _ p]
  apply Nat.add_right_cancel (m := pop (fun i => ¬ P i ∧ want i = c))
  rw [pop_sub P (fun i => want i = c), out, pop_sub P (fun i => color (x i) = c)]
  exact (h.pop (· = c)).symm

@[wire_rule] lemma zone_gates [Bus α] [Finite (Pin α)] :
    Gates (fun p : (I → C) × (I → C) × (I → α) => zone P p.1 p.2.1 p.2.2)
      (pairCost (Subtype P) C α) := by
  wire [zone]
  oom

end zone

variable [Finite I] (k : ℕ)

/-- Repair by gathering on the initial k packed slots.
Always returns some permutation of `x`; succeeds if ≤k errors and populations match
(using actual record colors as `has`). -/
def repair (want has : I → C) (x : I → α) : I → α :=
  let m := fun i => has i ≠ want i
  unpack m (zone (fun j => j.val < k) (pack m want) (pack m has) (pack m x))

lemma repair_same (want has : I → C) (x : I → α) : Same (repair k want has x) x :=
  let m := fun i => has i ≠ want i
  (Same.pull _ (compact m)).trans
    ((zone_same (fun j : Fin (Nat.card I) => j.val < k) (pack m want) (pack m has) (pack m x)).trans
      (Same.pull x (compact m).symm))

lemma repair_ok (want : I → C) (color : α → C) (x : I → α)
    (h : Same (fun i => color (x i)) want)
    (err : pop (fun i => color (x i) ≠ want i) ≤ k) (i : I) :
    color (repair k want (fun j => color (x j)) x i) = want i := by
  let m := fun i => color (x i) ≠ want i
  have eq : pack m want (compact m i) = want i := congrArg want ((compact m).symm_apply_apply _)
  refine (zone_ok (fun j : Fin (Nat.card I) => j.val < k) (pack m want) color (pack m x)
    ?_ ?_ _).trans eq
  · exact (Same.pull (fun j => color (x j)) (compact m).symm).trans
      (h.trans (Same.pull want (compact m).symm).symm)
  · intro j out
    by_contra bad
    exact out (((compact_symm m _).mp bad).trans_le err)

attribute [wire_rule] repair

lemma prefix_size (n k : ℕ) : Nat.card {j : Fin n // j.val < k} ≤ k := by
  refine le_trans ?_ (Nat.card_fin k).le
  refine Nat.card_le_card_of_injective (fun j => ⟨j.1, j.2⟩) (fun j j' h => ?_)
  exact Subtype.ext (Fin.ext (congrArg (fun u : Fin k => u.val) h))

end OAI.NumberTheory.HeckeWeil.Flats.Speed.Radix
