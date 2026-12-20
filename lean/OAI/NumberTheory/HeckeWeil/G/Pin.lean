module
public import OAI.NumberTheory.HeckeWeil.G.Decor
public import OAI.NumberTheory.HeckeWeil.G.Focus

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.G

/-! # The universal focus -/

open OAI.NumberTheory.HeckeWeil.AR Web

variable {P : Type} {ν : P → ℝ}

namespace Stage

variable (S : Stage ν)

/-- Decorating each register by a clean centered direction. -/
@[implicit_reducible] def pins : Decor S.F where
  mark A := {d : S.X A // Center d ∧ S.h d = 0}
  unit := ⟨0, center_zero, S.h_zero⟩
  copy _ := ⟨0, center_zero, S.h_zero⟩
  put x y := ⟨x.1 ⊗ᵍ y.1, x.2.1.ten y.2.1, by rw [S.h_ten, x.2.2, y.2.2, add_zero]⟩
  ok x g y := g ▷ᵍ x.1 = y.1
  id _ := act_id ..
  seq hg hh := by rw [act_seq, hg, hh]
  inv h := by rw [← h, inv_act]
  par hg hh := by simp [hg, hh]
  swap _ _ := act_swap ..
  assoc _ _ _ := act_assoc ..
  unitor _ := act_unitor ..
  perm _ _ _ := act_zero ..
  fuse _ _ := by simp
  ctrl I _ _ x y g h := by
    change _ ▷ᵍ (0 ⊗ᵍ x.1) = (0 ⊗ᵍ y.1)
    rw [← Blocks.stack_const, Blocks.ctrl_stack, ← Blocks.stack_const I y.1]
    exact stack_congr I h

abbrev pinned := S.decor S.pins

/-- Focus including **all** eligible directions, on decorated spaces. -/
abbrev universal : Focus S.pinned where
  d A := A.2.1
  act g := g.2
  ten _ _ := rfl
  copy _ := rfl
  center A := A.2.2.1
  cost A := A.2.2.2

/-- Compatible clean directions on a family of registers. -/
structure Pins {F : Frame} (r : Recode F S.F) where
  d : ∀ A, S.X (r A)
  center (A) : Center (d A)
  cost (A) : S.h (d A) = 0
  act {A B} (g : A ⟶ᵍ B) : r.map g ▷ᵍ d A = d B
  ten (A B) : r.zip A B ▷ᵍ (d A ⊗ᵍ d B) = d (A ▣ B)

variable {S} {F : Frame} {r : Recode F S.F} (p : S.Pins r)

lemma Pins.unit : p.d F.unit = 0 := by
  let d : ∀ A, S.X.pull r A := p.d
  let A := F.unit
  have h : F.unitor A ▷ᵍ (d A ⊗ᵍ d A) = d A :=
    (congrArg _ (p.ten ..)).trans (p.act _)
  rw [act_eq_iff, inv_unitor_act] at h
  exact (isometry_ten_l (d A)).injective h

/-- Lift to the universal focus. -/
abbrev Pins.lift : Recode F S.pinned.F :=
  S.pins.lift r (fun A => ⟨p.d A, p.center _, p.cost _⟩)
    ⟨p.act, p.ten, (S.X.act_zero _).trans p.unit.symm⟩

lemma Trimmed.decor (h : S.Trimmed) (D : Decor S.F) : (S.decor D).Trimmed :=
  fun A => h A.1

lemma Trimmed.pinned (h : S.Trimmed) : S.pinned.Trimmed := h.decor _

end Stage

variable {S : Stage ν} {F : Frame} {r : Recode F S.F}

/-- Directions survive trimming. -/
abbrev Focus.trim (f : Focus S) : Focus S.trim where
  d A := ⟨f.d A, S.clean_trim (f.cost A)⟩
  act g := Region.ext (f.act g)
  ten A B := Region.ext (f.ten A B)
  copy I := Region.ext (f.copy I)
  center := f.center
  cost := f.cost

abbrev Stage.Pins.trim (p : S.Pins r) : S.trim.Pins r where
  d A := ⟨p.d A, S.clean_trim (p.cost A)⟩
  act g := Region.ext (p.act g)
  ten A B := Region.ext (p.ten A B)
  center := p.center
  cost := p.cost

/-! Web.decor.pull (Decor.lift ..) computes as pullback along
the undecorated recoding. -/

example (p : S.Pins r) : S.pinned.X.pull p.lift = S.X.pull r := rfl

example (p : S.Pins r) (v : P) : (S.pinned.Y v).pull p.lift = (S.Y v).pull r := rfl

end OAI.NumberTheory.HeckeWeil.G
