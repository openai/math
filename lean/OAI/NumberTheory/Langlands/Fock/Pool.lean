module

public import OAI.NumberTheory.Langlands.AF.Verdier

/-!
# Coordinatewise precategory

Abstract some data of a bounded ultraproduct, independent of DG. For
convenience we use the same objects on the nose (families satisfying
a predicate); `fixTri` implements this even abstractly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock
namespace Fix

open CategoryTheory Limits

section

variable {α : Type} {T : TriCat} (h : α = T.Obj)

@[instance_reducible] def cat : Category α :=
  h.symm ▸ T.cat

@[instance_reducible]
def fixTri : TriCat where
  Obj := α
  cat := cat h
  preadditive := by subst α; exact T.preadditive
  hasZero := by subst α; exact T.hasZero
  tri := by subst α; exact T.tri
  comp' := by subst α; exact T.comp'
  of_iso' := by subst α; exact T.of_iso'
  iso₁' := by subst α; exact T.iso₁'
  iso₂' := by subst α; exact T.iso₂'
  cone := by subst α; exact T.cone
  fiber := by subst α; exact T.fiber
  susp' := by subst α; exact T.susp'
  oct' := by subst α; exact T.oct'
  coct' := by subst α; exact T.coct'
  split := by subst α; exact T.split

end

variable {C D : Ac.{0}}

@[instance_reducible]
def fixAF (F : AF C D) {f : C → D} (h : F.obj = f) : AF C D where
  obj := f
  map := by subst f; exact F.map
  map_seq := by subst f; exact F.map_seq
  map_add := by subst f; exact F.map_add
  map_aid := by subst f; exact F.map_aid

end Fix

variable (I : Type) (C R : TriCat.{0})

/-- A constant-input category of representatives with evaluations and
a functor to a target category. -/
structure Pool where
  bulk : (I → C.ac) → Prop
  T : TriCat.{0}
  rep : Subtype bulk = T.Obj
  q : AF (Fix.fixTri rep).ac R.ac
  eval : I → AF (Fix.fixTri rep).ac C.ac
  eval_obj (i) : (eval i).obj = fun X => X.1 i

namespace Pool

variable {I C R} (v : Pool I C R)

abbrev preTri : TriCat := Fix.fixTri v.rep
abbrev pre : Ac := v.preTri.ac

@[instance_reducible]
def spot (i : I) : AF v.pre C.ac :=
  Fix.fixAF (v.eval i) (v.eval_obj i)

/-- Evaluation and quotient hypotheses for categorical descent. -/
structure Valid : Prop where
  quotient : v.q.TV
  ext {X Y : v.pre} {f g : Mor X Y} : (∀ i, (v.spot i).map f = (v.spot i).map g) → f = g
  full {X Y : v.pre} (f : ∀ i, Mor (v.spot i X) (v.spot i Y)) :
    ∃ g : Mor X Y, ∀ i, (v.spot i).map g = f i
  tri {X Y Z : v.pre} (f : Mor X Y) (g : Mor Y Z) :
    v.preTri.tri f.untri g.untri ↔
    ∀ i, C.tri ((v.spot i).map f).untri ((v.spot i).map g).untri

end Pool
end OAI.NumberTheory.Langlands.Fock
