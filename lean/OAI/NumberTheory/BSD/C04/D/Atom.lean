module

public import OAI.NumberTheory.BSD.C04.Down.Core
public import OAI.NumberTheory.BSD.C04.D.Term

/-!
# Age-frame atoms

Labels for the empty or singleton profile supports, at a fixed labeled frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C04

/-- We allow nonpositive thresholds (empty). The weight in `.pt` will be positive. -/
inductive TapeAtom (α : Type) where
| age (t : ℝ)
| pt (i : α) (β t : ℝ)

namespace TapeAtom

variable {α : Type}

@[simp]
def PositiveWeight : TapeAtom α → Prop
| .age _ => True
| .pt _ β _ => 0 < β

@[simp]
def threshold : TapeAtom α → ℝ
| .age t => t
| .pt _ _ t => t

@[simp]
def Ok (h : ℝ) (s : TapeAtom α) : Prop :=
  s.PositiveWeight ∧ s.threshold ≤ h

open Classical in
/-- Profile weight tuple. -/
def weight : TapeAtom α → (α → ℝ)
| .age _ => 0
| .pt i β _ => fun j => if j=i then β else 0

lemma weight_nonneg {s : TapeAtom α} (h : s.PositiveWeight) (j : α) :
    0 ≤ s.weight j := by
  cases s with
  | age => simp [weight]
  | pt i β t =>
      simp only [weight]
      split
      · exact le_of_lt (show 0 < β from h)
      · exact le_rfl

variable [Fintype α]

/-- Age-space event. -/
def event (s : TapeAtom α) : LowerSet (Age α) :=
  profileSupport s.threshold s.weight

@[simp] lemma event_age (t : ℝ) :
    event (α := α) (.age t) = Age.uPrefix t := by
  ext x
  change x ∈ event (.age t) ↔ x ∈ Age.uPrefix t
  rw [event, profileSupport, Age.mem_above (profileScore_antitone ..)]
  simp [profileScore, weight]

lemma mem_event_pt {β : ℝ} (hβ : 0 ≤ β) {i : α} {t : ℝ} {x : Age α} :
    x ∈ event (.pt i β t) ↔ x.1 + β * x.2 i < t := by
  rw [event, profileSupport, Age.mem_above (profileScore_antitone ..), profileScore,
    Finset.sum_eq_single i]
  · simp only [weight, threshold, ite_eq_left, max_eq_left hβ, lt_sup_iff, lt_self_iff_false,
      or_false]
    rw [sub_sub, sub_pos]
  · intro j _ hj
    simp [weight, hj]
  · simp

end TapeAtom

end OAI.NumberTheory.BSD.C04
