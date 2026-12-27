module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain

/-!
# Exterior splits

`Box.trim` restricts a rectangle to a subset of axes.
`Dress.Split` means the given peel knot respects coordinates up to
relabeling. `Dress.join` constructs a split gauge for attaching
a scalar spectator. This is used recursively to fix strict gauges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P2.Box
variable {I P : Type*} {r : P} (D : Box I r) (s t : Set I)

/-- Keep only axes in a set. -/
def trim : Box I r := paste s D base

variable {s} {i : I}

@[simp] theorem trim_mem (h : i ∈ s) : D.trim s i = D i := paste_mem _ _ h
@[simp] theorem trim_notMem (h : i ∉ s) : D.trim s i = r := paste_notMem _ _ h

variable (s)

@[simp] theorem live_trim : (D.trim s).live = D.live ∩ s := by
  ext i; by_cases h : i ∈ s <;> simp [h]

@[simp] theorem trim_empty : D.trim ∅ = base := ext fun _ => trim_notMem _ (by simp)

@[simp] theorem trim_univ : D.trim Set.univ = D := ext fun _ => trim_mem _ (by simp)

@[simp] theorem trim_trim : (D.trim s).trim t = D.trim (s ∩ t) := by
  ext i
  classical
  simp [trim,paste_apply]
  split_ifs <;> aesop

variable {D s}

theorem trim_self (h : D.live ⊆ s) : D.trim s = D := by
  ext i
  by_cases hi : i ∈ s
  · exact trim_mem _ hi
  · rw [trim_notMem _ hi]
    exact (not_ne_iff.mp (mt (@h i) hi)).symm

theorem trim_of_disjoint (h : Disjoint D.live s) : D.trim s = base := by
  ext i
  exact not_ne_iff.mp (show i ∉ (D.trim s).live by rw [live_trim,h.inter_eq]; simp)

theorem trim_mono [Preorder P] {E : Box I r} (h : D ≤ E) (s) : D.trim s ≤ E.trim s := by
  intro i
  by_cases hi : i ∈ s <;> simp [hi,h i]

theorem glue_trim {I : Type} (D : Box I r) (s : Set I) :
    Glue (D.trim s) (D.trim sᶜ) D := by
  intro i
  by_cases h : i ∈ s
  · left; exact ⟨(trim_mem _ h).symm,trim_notMem _ (not_not.mpr h)⟩
  · right; exact ⟨(trim_mem _ (Set.mem_compl h)).symm,trim_notMem _ h⟩

end BSD.P2.Box

namespace BSD.P4
open P2 Log
variable {C : Context}

namespace Dress

/-- Peel triple respecting labels. -/
structure Split (X Y Z : Dress C) : Prop extends Peel X Y Z where
  labeled : Nonempty (peel X Y Z).Label

variable {X Y Z : Dress C}

def Split.label (h : Split X Y Z) : (peel X Y Z).Label := h.labeled.some

theorem Split.swap (h : Split X Y Z) (hx : X.cell.w = 1) : Split Y X Z :=
  ⟨h.toPeel.swap hx, ⟨h.toPeel.swapLabel hx h.label⟩⟩

theorem Valid.split_bare (h : X.Valid) : Split X C.bare X :=
  ⟨h.bare, ⟨h.bareLabel⟩⟩

section
variable {A B D AB BD ABD : Dress C}

theorem Peel.split_left
    (hl : Split A B AB) (hm : Split B D BD) (hn : Peel AB D ABD) (hp : Split A BD ABD)
    (d : Disjoint A.support D.support) : Split AB D ABD :=
  ⟨hn, ⟨(hl.toPeel.rotates hm.toPeel hn hp.toPeel d).left hl.label hm.label hp.label hn.tight⟩⟩

theorem Peel.split_right
    (hl : Split A B AB) (hm : Split B D BD) (hn : Split AB D ABD) (hp : Peel A BD ABD)
    (d : Disjoint A.support D.support) : Split A BD ABD :=
  ⟨hp, ⟨(hl.toPeel.rotates hm.toPeel hn.toPeel hp d).right hl.label hm.label hn.label hp.tight⟩⟩

end

theorem Peel.exists_split (h : Peel X Y Z)
    (le : X.support ∪ Y.support ⊆ Z.support) :
    ∃ g : Gauge Z.raw, Split X Y (Z.regauge g) := by
  let g := Gauge.ofIso _ h.tight.iso.symm
  have over := h.over_of (Set.subset_union_left.trans le) (Set.subset_union_right.trans le)
      Set.Subset.rfl
  have hg : g.Over (C.inBlock Z.support) := ⟨Gauge.valid_ofIso .., over.inv, over.hom⟩
  have p : Peel X Y (Z.regauge g) :=
    ⟨h.x,h.y,h.z.regauge hg,h.disjoint,h.scalar,h.cell⟩
  have label : (peel X Y (Z.regauge g)).Label := {
    tight := p.tight
    e := Equiv.refl _
    hom := by
      intro i j
      rw [h.regauge hg]
      exact congrArg (fun f => f.matrix i j) h.tight.hom_inv
    inv := by
      intro i j
      rw [h.regauge hg]
      exact congrArg (fun f => f.matrix i j) h.tight.hom_inv
  }
  exact ⟨_,p,⟨label⟩⟩

open Classical in
/-- Fit the specified geometry definitionally when already true propositionally. -/
@[instance_reducible]
def fit (x : TCell) (s : Set ℝ) (X : Dress C) : Dress C :=
  ⟨x,s, if h : x = X.cell ∧ s = X.support then by rw [h.1,h.2]; exact X.basis else .id _⟩

theorem fit_eq {x s} (hx : X.cell = x) (hs : X.support = s) :
    X.fit x s = X := by subst x; subst s; simp [fit]

open Classical in
/-- Join with scalar spectator, choosing split coordinates. -/
@[instance_reducible]
def join (X Y : Dress C) : Dress C :=
  let x := X.cell.attach C.R.ref Y.cell
  let s := X.support ∪ Y.support
  fit x s (if Y = C.bare then X else if h : ∃ Z, Z.support = s ∧ Split X Y Z then h.choose else X)

@[simp] theorem join_cell (X Y : Dress C) : (X.join Y).cell = X.cell.attach C.R.ref Y.cell := rfl
@[simp] theorem join_support (X Y : Dress C) : (X.join Y).support = X.support ∪ Y.support := rfl

@[simp] theorem join_bare (X : Dress C) : X.join C.bare = X := by
  simp only [join, _root_.ite_true, C.bare_cell,C.bare_support, TCell.attach_nominal, Set.union_empty]
  exact fit_eq rfl rfl

theorem Valid.split_join (hx : X.Valid) (hy : Y.Valid)
    (d : Disjoint X.support Y.support) (w : Y.cell.w = 1)
    (good : (X.cell.attach C.R.ref Y.cell).Good C (X.support ∪ Y.support)) :
    Split X Y (X.join Y) := by
  by_cases e : Y = C.bare
  · rw [e, join_bare]; exact hx.split_bare
  have h : ∃ Z, Z.support = X.support ∪ Y.support ∧ Split X Y Z := by
    obtain ⟨g,hg⟩ := Peel.exists_split ⟨hx,hy,good.valid,d,w,rfl⟩ Set.Subset.rfl
    exact ⟨_,rfl,hg⟩
  simp only [join, ite_eq_right e, dite_eq_left h, fit_eq h.choose_spec.2.cell h.choose_spec.1]
  exact h.choose_spec.2

end Dress

namespace Context.Plain
variable {D E F : C.R.Rect}

theorem trim (hd : C.Plain D) (s : Set ℝ) : C.Plain (D.trim s) :=
  hd.of_glue_left (D.glue_trim _)

theorem split (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) :
    Dress.Split (C.plain D) (C.plain E) (C.plain F) :=
  ⟨hd.peel he h, ⟨hd.label he h⟩⟩

end Context.Plain
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
