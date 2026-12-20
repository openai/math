module

public import OAI.NumberTheory.HeckeWeil.AR.TitsAxis
public import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/-!
# BT structure on the cone at infinity

For WBT spaces, inherit pointwise order of rays. Meets and joins can
be computed pointwise on paths representing the directions (again
use contraction defect as in `TitsCone`). Thus WBT passes. Further,
tightness can be detected by time-one evaluation, so BT passes too.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology

section
variable {X : Type*} [WBT X]

namespace Tits

instance : PartialOrder (Tits X) where
  le a b := ∀ t, a t ≤ b t
  le_refl _ _ := le_rfl
  le_trans _ _ _ h k t := (h t).trans (k t)
  le_antisymm a b h k := by ext t; exact (h t).antisymm (k t)

lemma le_iff {a b : Tits X} : a ≤ b ↔ ∀ t, a t ≤ b t := .rfl

lemma apex_sort (a b : Tits X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    dist (a s ⊓ b s) (chord 0 (a t ⊓ b t) (fraction s t)) ^ 2 +
    dist (a s ⊔ b s) (chord 0 (a t ⊔ b t) (fraction s t)) ^ 2 ≤
    ((fraction s t : ℝ) * dist (a t) (b t)) ^ 2 - dist (a s) (b s) ^ 2 := by
  rw [← a.chord_fraction hs hst, ← b.chord_fraction hs hst,
    dist_comm, dist_comm (_ ⊔ _)]
  refine (sort_slack (le_inf (chord_mono le_rfl inf_le_left _)
      (chord_mono le_rfl inf_le_right _)) (sup_le (chord_mono le_rfl le_sup_left _)
      (chord_mono le_rfl le_sup_right _))).trans (sub_le_sub ?_ le_rfl)
  apply pow_le_pow_left₀ dist_nonneg
  rw [← dist_inf_sup (a t) (b t)]
  exact dist_chord_tip ..

instance : Min (Tits X) := ⟨fun a b => heading (fun t => a t ⊓ b t)⟩
instance : Max (Tits X) := ⟨fun a b => heading (fun t => a t ⊔ b t)⟩

lemma heads_inf (a b : Tits X) : Heads (fun t => a t ⊓ b t) (a ⊓ b) := by
  refine (Rayed.of_pair (x := fun t => a t ⊓ b t) a b 1 ?_).heading
  intro s t hs hst
  rw [one_mul]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (apex_sort a b hs.le hst)

lemma heads_sup (a b : Tits X) : Heads (fun t => a t ⊔ b t) (a ⊔ b) := by
  refine (Rayed.of_pair (x := fun t => a t ⊔ b t) a b 1 ?_).heading
  intro s t hs hst
  rw [one_mul]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans (apex_sort a b hs.le hst)

end Tits

variable {x y : ℝ → X} {a b : Tits X}

lemma Heads.inf (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊓ y t) (a ⊓ b) :=
  map₂ (f := fun x y => x ⊓ y) (fun _ _ _ _ => dist_inf_le ..) hx hy (a.heads_inf b)

lemma Heads.sup (hx : Heads x a) (hy : Heads y b) :
    Heads (fun t => x t ⊔ y t) (a ⊔ b) :=
  map₂ (f := fun x y => x ⊔ y) (fun _ _ _ _ => dist_sup_le ..) hx hy (a.heads_sup b)

lemma Rayed.inf (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => x t ⊓ y t) :=
  (hx.heading.inf hy.heading).rayed

lemma Rayed.sup (hx : Rayed x) (hy : Rayed y) :
    Rayed (fun t => x t ⊔ y t) :=
  (hx.heading.sup hy.heading).rayed

lemma Heads.le (hx : Heads x a) (hy : Heads y b) (h : ∀ᶠ t in atTop, x t ≤ y t) :
    a ≤ b := fun s => le_of_tendsto_of_tendsto (hx.radial s) (hy.radial s)
      (h.mono fun _ ht => chord_mono le_rfl ht _)

namespace Tits

instance : Lattice (Tits X) where
  sup := max
  inf := min
  inf_le_left a b := (heads_inf a b).le a.heads (.of_forall fun _ => inf_le_left)
  inf_le_right a b := (heads_inf a b).le b.heads (.of_forall fun _ => inf_le_right)
  le_sup_left a b := a.heads.le (heads_sup a b) (.of_forall fun _ => le_sup_left)
  le_sup_right a b := b.heads.le (heads_sup a b) (.of_forall fun _ => le_sup_right)
  le_inf a b c h k := a.heads.le (heads_inf b c) (.of_forall fun t => le_inf (h t) (k t))
  sup_le a b c h k := (heads_sup a b).le c.heads (.of_forall fun t => sup_le (h t) (k t))

instance : ValLat (Tits X) where
  len_mono _ _ h := len_mono (h 1)
  len_val a b :=
    tendsto_nhds_unique_of_eventuallyEq ((heads_inf a b).len.add (heads_sup a b).len)
      (a.heads.len.add b.heads.len) (by
        filter_upwards with t
        rw [← add_div, ← add_div, len_val])

instance : ShiftLat (Tits X) where
  shift_mono s a b h t := by
    change (shift a s) t ≤ (shift b s) t
    rw [shift_formula, shift_formula]
    exact shift_mono _ (h t)
  monotone_shift a r s h t := by
    rw [shift_formula, shift_formula]
    exact monotone_shift _ (mul_le_mul_of_nonneg_left h (le_max_right ..))

instance : WBT (Tits X) where
  dist_sq_sort a b c d := by
    refine le_of_tendsto_of_tendsto'
      ((((heads_inf a b).dist (heads_inf c d)).pow 2).add
        (((heads_sup a b).dist (heads_sup c d)).pow 2))
      (((a.tends c).pow 2).add ((b.tends d).pow 2)) (fun t => ?_)
    simp only [div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (dist_sq_sort ..) (sq_nonneg _)

instance : WBTCone (Tits X) where
  dil_mono _ _ _ h _ := h _

lemma tight_iff (a : Tits X) : Tight a ↔ Tight (a 1) :=
  (axialSolar_evalOne.tight_iff (fun _ _ h => h 1) a).symm

end Tits

lemma Heads.gap (hx : Heads x a) (hy : Heads y b) :
    Tendsto (fun t => gap (x t) (y t) / t) atTop (𝓝 (gap a b)) :=
  (hx.len.sub (hx.inf hy).len).congr' (.of_forall fun _ => by simp only [AR.gap, sub_div])

lemma Heads.call (hx : Heads x a) (hy : Heads y b) (r : ℝ) :
    Tendsto (fun t => call (x t) (y t) (t * r) / t) atTop (𝓝 (call a b r)) :=
  hy.gap (hx.shift r)

end

variable {X : Type*} [BT X]

instance : BT (Tits X) where
  tight a := a.tight_iff.mpr (bt_tight _)

instance : BTCone (Tits X) where

lemma Tits.orderedSolar_evalOne : OrderedSolar (evalOne : Tits X → X) where
  toAxialSolar := axialSolar_evalOne
  mono _ _ h := h 1

end OAI.NumberTheory.HeckeWeil.AR
