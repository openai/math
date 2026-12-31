module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Twist.Basic

/-!
# Targets for a pair of actors

In the construction we will demand a monic actor A, split
as left B plus right A-B, with specified box image containments.
We encode each containment uniformly as a target fan.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Twist

open Script

variable {C : Ac.{0}} [Abel C] [Measured C] {A : Anch} {μ : Type}
  {g : Grid C (Context A μ)} {mass : ℝ}
open Grid

structure Aim (μ : Type) where
  target : Stamp μ
  cell : ℕ → Stamp μ
  left : Finset ℕ
  right : Finset ℕ

/-- Total, left, right. -/
inductive Part | all | lhs | rhs

namespace Aim

def set (a : Aim μ) : Part → Finset ℕ
  | .all => {0}
  | .lhs => a.left
  | .rhs => a.right

def mark (a : Aim μ) : Part → ℕ → Stamp μ
  | .all => fun _ => a.target
  | .lhs | .rhs => a.cell

def single (x : Stamp μ) : Aim μ := ⟨x, fun _ => x, ∅, {0}⟩

/-- Map a target across markers. -/
def map {ν : Type} (f : Stamp μ → Stamp ν) (a : Aim μ) : Aim ν :=
  ⟨f a.target, f ∘ a.cell, a.left, a.right⟩

lemma exists_bound (a : Aim μ) (i : Part) :
    ∃ p, ∀ j ∈ a.set i, (a.mark i j).1 + cost (a.mark i j).2 ≤ p := by
  let f := fun j => (a.mark i j).1 + cost (a.mark i j).2
  obtain ⟨p, hp⟩ := ((a.set i).finite_toSet.image f).bddAbove
  exact ⟨p, fun j hj => hp ⟨j, hj, rfl⟩⟩

end Aim

/-- Actors: false = total, true = left. -/
abbrev Couple (g : Grid C (Context A μ)) := Bool → g.Actor

def Couple.part (w : Couple g) : Part → g.Actor
  | .all => w false
  | .lhs => w true
  | .rhs => w false - w true

def Part.pick : Bool → Part
  | false => .all
  | true => .lhs

omit [Measured C] in
lemma Couple.part_pick (w : Couple g) (b : Bool) : w.part (.pick b) = w b := by
  cases b <;> rfl

/-- Approximate solution at slack q, exact when q=0.
Bound the loss at anchors by the volume gain due to slack. -/
structure Answer (F : Frame g mass) (a : Aim μ) (q : Base μ) (w : Couple g) : Prop where
  inj : Function.Injective (w false)
  hit (p t i) : (w.part i).image (F.box (p, t)) ≤
    (a.set i).sup (fun j => F.box ((p + q, t) + a.mark i j))
  loss (b p e) :
    F.rect.defect e ((w b).image (g.piece ((p : Base μ).attach e))) ≤
      mass * (vol ((p + q).full (A := A)) - vol (p.full (A := A)))

def Answers {D : Type} (F : Frame g mass) (a : D → Aim μ) (q : Base μ)
    (w : D → Couple g) : Prop :=
  (∀ d, Answer F (a d) q (w d)) ∧
  ∀ d d', d ≠ d' → ∀ b b', Commute (w d b) (w d' b')

namespace Answer

variable {F : Frame g mass} {a : Aim μ} {q : Base μ} {w : Couple g}

lemma hit_target (h : Answer F a q w) (p t) :
    (w false).image (F.box (p, t)) ≤ F.box ((p + q, t) + a.target) := by
  simpa only [Aim.set, Aim.mark, Couple.part, Finset.sup_singleton] using h.hit p t .all

lemma hit_bound (h : Answer F a q w) (p t b)
    {r : Base μ} (hr : ∀ j ∈ a.set (.pick b),
      (a.mark (.pick b) j).1 + cost (a.mark (.pick b) j).2 ≤ r) :
    (w b).image (F.box (p, t)) ≤ F.box (p + q + r, t) := by
  rw [← Couple.part_pick w b]
  refine (h.hit p t _).trans (Finset.sup_le fun j hj => ?_)
  refine (F.drop_tw _ t _).trans (F.mono ?_ _)
  rw [add_assoc (p + q)]
  exact add_le_add le_rfl (hr j hj)

lemma wall (h : Answer F a 0 w) (b e) : ∀ ⦃x⦄, x ∈ wall g e → w b x ∈ wall g e := by
  rintro x ⟨p, hp⟩
  have loss := h.loss b p e
  rw [add_zero, sub_self, mul_zero, Rect.defect_nonpos_iff] at loss
  exact loss ((w b).image_mem hp)

lemma mono [Finite μ] (h : Answer F a q w) (hm : 0 ≤ mass)
    {q' : Base μ} (hq : q ≤ q') : Answer F a q' w where
  inj := h.inj
  hit p t i := (h.hit p t i).trans (Finset.sup_mono_fun fun _ _ =>
    F.mono (add_le_add (add_le_add le_rfl hq) le_rfl) _)
  loss b p e := (h.loss b p e).trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (vol_mono (Base.full_mono (add_le_add le_rfl hq))) _) hm)

end Answer

end OAI.NumberTheory.Langlands.BlochKato.TP.Twist
