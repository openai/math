module

public import OAI.NumberTheory.Langlands.BlochKato.Section.DivSys
public import OAI.NumberTheory.Langlands.RankedBasic

/-!
# The family crown

In Paper 9, sw-slopes S1–3, we take sections at each width. The abstract
canopy method: a crown has a leaf at each width; we use its raw lattice
before imposing naturality. Bigraded in widths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Square

open Section

open Set
open scoped Classical

structure Bouquet where
  Leaf : Width → Type
  [lattice (w) : CompleteLattice (Leaf w)]
  [ranked (w) : Ranked (Leaf w)]
  [ok (w) : CutOK (Leaf w)]
  whole (w) : rk (⊤ : Leaf w) = vol w

attribute [instance] Bouquet.lattice Bouquet.ranked Bouquet.ok

abbrev Bouquet.Crown (B : Bouquet) := ∀ w, B.Leaf w

variable {B : Bouquet}

theorem leaf_eq_bot (w) (x : B.Leaf w) (i) (h : w i ≤ 0) : x = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  refine (rk_mono le_top).trans ?_
  rw [rk_bot, B.whole, vol_eq i, max_eq_right h, zero_mul]

/-- Restrict widths. -/
def mask (u : Set Width) (x : B.Crown) : B.Crown :=
  fun w => if w ∈ u then x w else ⊥

/-- Restrict to a single width. -/
def spot (v : Width) := @mask B {v}

variable {u : Set Width} {v w : Width}

theorem mask_in (h : w ∈ u) (x : B.Crown) : mask u x w = x w := ite_eq_left h
theorem mask_out (h : w ∉ u) (x : B.Crown) : mask u x w = ⊥ := ite_eq_right h

@[simp] theorem mask_le (u) (x : B.Crown) : mask u x ≤ x := by
  intro w; unfold mask; split; exact le_rfl; exact bot_le

theorem mask_le_iff (x y : B.Crown) : mask u x ≤ y ↔ ∀ w ∈ u, x w ≤ y w := by
  constructor
  · intro h w hw; rw [← mask_in hw x]; exact h w
  · intro h w; unfold mask; split; exact h _ ‹_›; exact bot_le

theorem mask_mono {u' : Set Width} (h : u ⊆ u') {x y : B.Crown}
    (h' : x ≤ y) : mask u x ≤ mask u' y := by
  rw [mask_le_iff]
  intro w hw; rw [mask_in (h hw)]; exact h' w

@[simp] theorem spot_at (x : B.Crown) : spot v x v = x v := mask_in (mem_singleton _) x
theorem spot_out (h : w ≠ v) (x : B.Crown) : spot v x w = ⊥ := mask_out (u := {v}) h x

@[simp] theorem spot_le (v) (x : B.Crown) : spot v x ≤ x := mask_le _ _

theorem spot_le_iff (x y : B.Crown) : spot v x ≤ y ↔ x v ≤ y v := by
  simp [spot, mask_le_iff]

theorem spots_mask (u) (x : B.Crown) : ⨆ v ∈ u, spot v x = mask u x := by
  apply eq_of_forall_ge_iff
  intro y
  simp only [iSup_le_iff, spot_le_iff, mask_le_iff]

@[simp] theorem spots_all (x : B.Crown) : ⨆ v, spot v x = x := by
  apply eq_of_forall_ge_iff
  intro y
  simp only [iSup_le_iff, spot_le_iff]
  exact Iff.rfl

/-- Supported at a single width. -/
def Here (v : Width) (x : B.Crown) : Prop := ∀ ⦃w⦄, w ≠ v → x w = ⊥

theorem here_spot (v) (x : B.Crown) : Here v (spot v x) := fun _ h => spot_out h x

theorem Here.le_iff {x : B.Crown} (h : Here v x) (y) : x ≤ y ↔ x v ≤ y v :=
  ⟨fun H => H _, fun H w => by
    rcases eq_or_ne w v with rfl|hne
    · exact H
    rw [h hne]; exact bot_le⟩

theorem Here.mono {x y : B.Crown} (h : Here v x) (h' : y ≤ x) : Here v y :=
  fun _ hn => le_bot_iff.mp ((h' _).trans_eq (h hn))

/-- A pointed map moves support by `d`. -/
def Homogeneous {B' : Bouquet} (f : B.Crown → B'.Crown) (d : Width) : Prop :=
  ∀ ⦃v x⦄, Here v x → Here (v+d) (f x)

theorem Homogeneous.mono {f g : B.Crown → B.Crown} {d : Width}
    (h : Homogeneous f d) (h' : g ≤ f) : Homogeneous g d :=
  fun _ _ hx => (h hx).mono (h' _)

end OAI.NumberTheory.Langlands.BlochKato.Square
