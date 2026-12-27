module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Canon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {F : C ⥤ D} [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable {X Y Z : Sh I T C} {U V W : Sh I T D}
variable (x : (Sh.push F).obj X = U) (y : (Sh.push F).obj Y = V) (z : (Sh.push F).obj Z = W)
variable {ps qs rs : List (Cut T)} {d e : T}

def canonCast
    (f : Sat (QSlot X ps) (QSlot Y qs) d) :
    Sat (QSlot U ps) (QSlot V qs) d := by
  subst U V
  exact f.pushSlot F

variable (f : Sat (QSlot X ps) (QSlot Y qs) d)

lemma rel_canonCast :
    (canonSlot F x ps).Rel (canonSlot F y qs) f (canonCast x y f) := by
  subst U V
  rw [canonSlot_refl, canonSlot_refl]
  exact rel_pushSlot F f

lemma canonCast_comp (g : Sat (QSlot Y qs) (QSlot Z rs) e) :
    canonCast x z (f.comp g) =
      (canonCast x y f).comp (canonCast y z g) := by
  subst U V W
  exact Sat.pushSlot_comp F f g


lemma canonCast_id :
    canonCast x x (Sat.id (QSlot X ps)) = Sat.id _ := by
  subst U
  exact Sat.pushSlot_id F

omit [Finite I] [LinearOrder I] in
lemma canonCast_relax (h : d ≤ e) :
    canonCast x y (f.relax h) = (canonCast x y f).relax h := by
  subst U V
  exact Sat.ext fun _ _ _ => rfl

lemma canonCast_add [F.Additive] (g : Sat (QSlot X ps) (QSlot Y qs) d) :
    canonCast x y (f + g) = canonCast x y f + canonCast x y g := by
  subst U V
  change (f + g).pushSlot F = f.pushSlot F + g.pushSlot F
  apply (Sat.pushSlot_eq ..).mpr
  ext a b h
  rw [Sat.append_app, Sat.prepend_app, Sat.add_app, Preadditive.comp_add,
      ← Sat.pushSlot_square, ← Sat.pushSlot_square, ← Preadditive.add_comp]
  simp only [Sat.push, Sat.map_app, Sat.add_app, Functor.map_add]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn
