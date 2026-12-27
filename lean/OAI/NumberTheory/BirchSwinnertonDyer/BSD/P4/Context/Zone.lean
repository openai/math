module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.CellWindow

/-! Finset blocks as constant-axis, precisely-supported windows at a basic budget. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context

open Log P2

/-- A Finset block. -/
structure Zone (C : Context) (s : Finset ℝ) : Prop where
  subset : ↑s ⊆ C.model.axes

namespace Zone
variable {C : Context} {s t : Finset ℝ}

lemma block (h : C.Zone s) : C.Block s := ⟨s.finite_toSet, h.subset⟩
lemma empty (C : Context) : C.Zone ∅ := ⟨by simp⟩
lemma singleton {x} (hx : x ∈ C.model.axes) : C.Zone {x} := ⟨by simpa⟩
lemma mono (ht : C.Zone t) (hst : s ⊆ t) : C.Zone s := ⟨fun _ hx => ht.subset (hst hx)⟩

lemma union (hs : C.Zone s) (ht : C.Zone t) : C.Zone (s ∪ t) :=
  ⟨by simpa using Set.union_subset hs.subset ht.subset⟩

lemma insert (hs : C.Zone s) {x} (hx : x ∈ C.model.axes) : C.Zone (insert x s) := by
  simpa using (singleton hx).union hs

lemma spread_disjoint (hs : C.Zone s) (ht : C.Zone t) (hst : Disjoint s t) :
    Disjoint (C.model.spread s) (C.model.spread t) :=
  C.model.spread_disjoint hs.subset ht.subset (by simpa)

end Zone

def ax (C : Context) (s : Finset ℝ) : AxBlock ℝ ↥s where
  k := ⟨Subtype.val, Subtype.val_injective⟩
  s := C.model.spread s
  mem i := C.model.subset_spread _ i.prop

namespace Zone
variable {C : Context} {s t : Finset ℝ}

lemma allows (h : C.Zone s) : C.model.Allows (C.ax s) :=
  ⟨fun i => h.subset i.prop, fun i => C.model.pool_subset_spread i.prop⟩

variable (h : C.Zone s) {I : Type}

/-- Window on constant layout, flat budget. -/
@[instance_reducible]
def wx (h : C.Zone s) (u : I → ℝ) : WX C where
  α := I
  I := ↥s
  b := .basic u
  B _ := C.ax s
  allows _ := h.allows

lemma wx_range (u : I → ℝ) (i : I) : (h.wx u).range i = s :=
  Subtype.range_coe

lemma wx_covers [Subsingleton I] (u : I → ℝ) (i : I) : (h.wx u).Covers s i :=
  ⟨inferInstanceAs (Subsingleton I), (h.wx_range u i).ge⟩

end Zone
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context
