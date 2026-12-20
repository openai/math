module

public import OAI.NumberTheory.BSD.Central.Arith.Selector
public import OAI.NumberTheory.BSD.C03.Place.Defs

/-!
# Compatibility with specialization in a sector

Use `v.Projects x` if the projection on reductions carries specialization
to specialization, e.g., from a place to one of its branches.
-/

public section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC
namespace Place

variable {A : AC} [A.Tensor]

structure Projects (v x : A.Place) : Prop where
  each : v.Each x
  spec (t) (B : A.Bundle) (U : B.Cut) :
    (v.down x t B.obj).map (v.spec t B U) = x.spec t B U

variable {v x y : A.Place}

namespace Projects

theorem refl (v : A.Place) : v.Projects v :=
  ⟨.refl _, fun _ _ _ => by rw [BarePlace.down_self]; exact Hom.id_map _⟩

theorem trans (h : v.Projects x) (k : x.Projects y) : v.Projects y where
  each := h.each.trans k.each
  spec t B U := by rw [← h.each.down_comp k.each, Hom.comp_map, h.spec, k.spec]

theorem fork (h : v.Projects x) (g : v.Projects y) (k : x.Each y) :
    x.Projects y where
  each := k
  spec t B U := by rw [← h.spec, ← Hom.comp_map, h.each.down_comp k, g.spec]

/-- Compatibility determines the target specialization. -/
theorem unique (h : v.Projects x) (k : v.Projects y)
    (eq : x.toBarePlace = y.toBarePlace) : x = y := by
  cases x
  cases y
  cases eq
  rename_i a b
  have e : a.spec = b.spec := by
    funext t B U
    exact (h.spec t B U).symm.trans (k.spec t B U)
  cases a
  cases b
  cases e
  rfl

end Projects
end Place

namespace BarePlace

variable {A : AC} {v x y : A.BarePlace} {X : A.C.Obj}

/-- Unique splitting. -/
theorem Branch.eq_into (h : v.Branch x) {t}
    {g : (x.red t).obj X ⟶ₒ (v.red t).obj X} (hg : v.down x t X ∘ₒ g = ((x.red t).obj X).id) :
    g = v.into x t X := by
  rw [← (h.selector (v.isLocal_red t X)).left (x.isLocal_red t X) g, ← h.into_down,
    Hom.assoc, hg]
  rfl

theorem Branch.into_comp (h : v.Branch x) (k : x.Branch y) (m : v.Branch y)
    (t : ℝ) (X : A.C.Obj) :
    v.into x t X ∘ₒ x.into y t X = v.into y t X := by
  apply m.eq_into
  rw [← h.each.down_comp k.each, Hom.assoc, ← Hom.assoc (v.down ..), h.down_into]
  exact k.down_into t X

end BarePlace

end OAI.NumberTheory.BSD.AC
