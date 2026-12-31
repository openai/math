module

public import OAI.NumberTheory.Langlands.PPDefs
public import OAI.NumberTheory.Langlands.ModelA.Pair
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Elements realizing predicates

`S.model` for a sound PP system. With any model `M : S.Model`,
`M.mem p x` expresses that `x` is in predicate `p`.
`pp_chase` simp set for reducing to elements.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} {X Y : C}

namespace RawPP.Model

variable {S : RawPP C} (M : S.Model)

attribute [pp_chase] mem_top mem_bot mem_inf mem_sup mem_map mem_pre mem_neg
attribute [simp] mem_top mem_bot mem_inf mem_pre mem_neg

theorem eq_iff (p q : S.pred X) :
    p = q ↔ ∀ x, M.mem p x ↔ M.mem q x := by
  constructor
  · rintro rfl _; rfl
  · intro h
    apply le_antisymm
    · exact (M.le_iff ..).mpr fun x => (h x).mp
    · exact (M.le_iff ..).mpr fun x => (h x).mpr

theorem mono {p q : S.pred X} (h : p ≤ q) {x} : M.mem p x → M.mem q x :=
  (M.le_iff ..).mp h x

@[simp, pp_chase] theorem zero_mem (p : S.pred X) : M.mem p 0 :=
  M.mono bot_le ((M.mem_bot _).mpr rfl)

variable {p : S.pred X} {x y : M.El X}

theorem neg_mem (hx : M.mem p x) : M.mem p (-x) := (M.mem_neg ..).mpr hx

theorem add_mem (hx : M.mem p x) (hy : M.mem p y) : M.mem p (x + y) :=
  M.mono (sup_le le_rfl le_rfl) ((M.mem_sup ..).mpr ⟨x, y, hx, hy, rfl⟩)

theorem sub_mem (hx : M.mem p x) (hy : M.mem p y) : M.mem p (x - y) :=
  sub_eq_add_neg x y ▸ M.add_mem hx (M.neg_mem hy)

/-- The subgroup of solutions. -/
def subgroup (p : S.pred X) : AddSubgroup (M.El X) where
  carrier := {x | M.mem p x}
  zero_mem' := M.zero_mem p
  add_mem' := M.add_mem
  neg_mem' := M.neg_mem

@[simp] theorem mem_subgroup : x ∈ M.subgroup p ↔ M.mem p x := Iff.rfl

theorem map_mem (f : Mor X Y) (hx : M.mem p x) : M.mem (S.map f p) (M.act f x) :=
  (M.mem_map ..).mpr ⟨_,hx,rfl⟩

end RawPP.Model

namespace PP

universe u

/-- A canonical choice of realization. -/
noncomputable def model {C : Ac.{u}} (S : PP C) : RawPP.Model.{u,u} S.toRawPP :=
  Classical.choice S.sound

variable (S : PP C)

/-- Reduce inequality to elements. -/
@[pp_chase] theorem le_iff (p q : S.pred X) :
    p ≤ q ↔ ∀ x, S.model.mem p x → S.model.mem q x := S.model.le_iff p q

/-- Reduce equality to elements. -/
@[pp_chase] theorem eq_iff (p q : S.pred X) :
    p = q ↔ ∀ x, S.model.mem p x ↔ S.model.mem q x := S.model.eq_iff p q

end PP

end OAI.NumberTheory.Langlands
