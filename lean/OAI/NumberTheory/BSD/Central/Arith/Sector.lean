module
public import OAI.NumberTheory.BSD.C03.Place.Bare

noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Obj Function

namespace OAI.NumberTheory.BSD.AC.BarePlace

variable {A : AC}

@[expose] public section

/-- Inclusion on all negative shifts. -/
def Each (v x : A.BarePlace) : Prop :=
  ∀ ⦃t : ℝ⦄, t ≤ 0 → ∀ {X} (L : A.Form X), v.shift t L ≤ x.shift t L

theorem Each.refl (v : A.BarePlace) : v.Each v := fun _ _ _ _ => le_rfl

theorem Each.trans {v x y : A.BarePlace} (h : v.Each x) (k : x.Each y) : v.Each y :=
  fun _ ht _ L => (h ht L).trans (k ht L)

/-- The family `w` splits the place `v`: shift inclusions,
pairwise coprimality, weights adding up. -/
structure Splits (v : A.BarePlace) {ι : Type} [Fintype ι] (w : ι → A.BarePlace) : Prop where
  each (i : ι) : v.Each (w i)
  pairwise : Pairwise (fun i j => (w i).coprime (w j))
  wt : ∑ i, (w i).n = v.n

/-- The place `x` is a branch of `v`, i.e., one sector in some splitting. -/
def Branch (v x : A.BarePlace) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (w : ι → A.BarePlace) (i : ι), v.Splits w ∧ w i = x

theorem Splits.branch {v : A.BarePlace} {ι : Type} [Fintype ι] {w : ι → A.BarePlace}
    (h : v.Splits w) (i : ι) : v.Branch (w i) :=
  ⟨ι, inferInstance, w, i, h, rfl⟩

theorem Branch.each {v x : A.BarePlace} (h : v.Branch x) : v.Each x := by
  obtain ⟨_, _, _, i, s, rfl⟩ := h
  exact s.each i

/-- Characterization of the sector projector (onto the part local at x). -/
structure Selector (x : A.BarePlace) {X : A.C.Obj} (e : X ⟶ₒ X) : Prop where
  isLocal : x.IsLocal e.range.sub
  left {U : A.C.Obj} (h : x.IsLocal U) (f : U ⟶ₒ X) : e.comp f = f
  right {U : A.C.Obj} (h : x.IsLocal U) (f : X ⟶ₒ U) : f.comp e = f

end

public section

variable (v x : A.BarePlace)
open scoped Classical

/-- Canonical sector projector. Use e.g. on v-local X if v.Branch x. -/
def sel (X : A.C.Obj) : X ⟶ₒ X :=
  if h : ∃ e : X ⟶ₒ X, x.Selector e then h.choose else 0

theorem sel_of_exists {X : A.C.Obj} (h : ∃ e : X ⟶ₒ X, x.Selector e) :
    x.Selector (x.sel X) := by rw [sel, dite_eq_left h]; exact h.choose_spec

/-- Range of sector projector. -/
@[expose] def part (X : A.C.Obj) : X.Cut := (x.sel X).range

/-- Sector component of a subobject. -/
@[expose] def piece {X : A.C.Obj} (U : X.Cut) : X.Cut := U ⊓ x.part X

/-- Projection on reductions. Use when v.Each x. -/
def down (t : ℝ) (X : A.C.Obj) : (v.red t).obj X ⟶ₒ (x.red t).obj X :=
  if h : ∃ e : _ ⟶ₒ _, e.comp (v.proj t X) = x.proj t X then h.choose else 0

theorem down_of_exists {t : ℝ} {X : A.C.Obj}
    (h : ∃ e : _ ⟶ₒ _, e.comp (v.proj t X) = x.proj t X) :
    (v.down x t X).comp (v.proj t X) = x.proj t X := by
  rw [down, dite_eq_left h]; exact h.choose_spec

/-- Inclusion of sector on reductions. Use when v.Branch x. -/
def into (t : ℝ) (X : A.C.Obj) : (x.red t).obj X ⟶ₒ (v.red t).obj X :=
  if h : ∃ e : _ ⟶ₒ _, e.comp (v.down x t X) = x.sel _ then h.choose else 0

theorem into_of_exists {t : ℝ} {X : A.C.Obj}
    (h : ∃ e : _ ⟶ₒ _, e.comp (v.down x t X) = x.sel _) :
    (v.into x t X).comp (v.down x t X) = x.sel _ := by
  rw [into, dite_eq_left h]; exact h.choose_spec

end
end OAI.NumberTheory.BSD.AC.BarePlace
