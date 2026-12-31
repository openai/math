module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.FullDom

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


/-!
A complex supported in a domain of objects can equivalently be read in
the full subcategory of that domain. Maps between such complexes are
unchanged there.
-/

namespace cpx

open _root_.CategoryTheory

variable {C : Type*} [Category.{0} C] [Preadditive C] [Linear ℚ C]
    {p q : C → Prop}

/-- Coverage of all cells. -/
def Cover (X : (cpx C).Obj) (p : C → Prop) : Prop :=
  ∀ i, p (X.cell i)

theorem Cover.mono {X : (cpx C).Obj} (h : Cover X p) (s : p ≤ q) : Cover X q :=
  fun i => s _ (h i)

/-- Reinterpret a complex in a domain. -/
@[instance_reducible]
def scope (p : C → Prop) (X : (cpx C).Obj) (h : Cover X p) : (cpx (FullDom p)).Obj :=
  mk X.idx (fun i => ⟨X.cell i,h i⟩) X.shift X.d X.d_zero X.d_sq

theorem cell_scope (X : (cpx C).Obj) (h : Cover X p) (i) :
    (scope p X h).cell i = ⟨X.cell i,h i⟩ := rfl

theorem d_scope (X : (cpx C).Obj) (h : Cover X p) (i j) :
    (scope p X h).d i j = X.d i j := rfl

theorem map_scope (X : (cpx C).Obj) (h : Cover X p) :
    (map (FullDom.inc p)).obj (scope p X h) = X := rfl

theorem cover_map_inc (X : (cpx (FullDom p)).Obj) : Cover ((map (FullDom.inc p)).obj X) p :=
  fun i => (X.cell i).ok

theorem scope_map_inc (X : (cpx (FullDom p)).Obj) :
    scope p ((map (FullDom.inc p)).obj X) (cover_map_inc X) = X := rfl

theorem cover_iff (X : (cpx C).Obj) (p : C → Prop) :
    Cover X p ↔ ∃ Y, (map (FullDom.inc p)).obj Y = X := by
  refine ⟨fun h => ⟨_,map_scope X h⟩, ?_⟩
  rintro ⟨Y,rfl⟩
  exact cover_map_inc Y

theorem widen_scope (X : (cpx C).Obj) (h : Cover X p) (s : p ≤ q) :
    (map (FullDom.widen s)).obj (scope p X h) = scope q X (h.mono s) := rfl

theorem bijective_map_inc (X Y : (cpx (FullDom p)).Obj) :
    Function.Bijective ((map (FullDom.inc p)).map (X := X) (Y := Y)) := by
  constructor
  · intro _ _ h
    exact h
  · intro x
    exact ⟨x,rfl⟩

end cpx
end OAI.NumberTheory.Langlands.DG
