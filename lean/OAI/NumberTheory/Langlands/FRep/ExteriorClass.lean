module

public import OAI.NumberTheory.Langlands.FRep.ClassDefs
public import OAI.NumberTheory.Langlands.FRep.ExteriorDefs
import OAI.NumberTheory.Langlands.FRep.ExteriorBasic

/-!
# Isomorphism class of exterior power
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FRep

variable {k : Type} [Field k] {G : Type*} [Group G]

/-- Exterior power. -/
noncomputable def Class.exterior (x : Class k G) (n : ℕ) : Class k G :=
  (x.out.exterior n).cl

@[simp]
lemma cl_exterior (X : FRep k G) (n : ℕ) :
    (X.exterior n).cl = X.cl.exterior n :=
  (X.out_cl.exterior n).cl.symm

@[simp]
lemma Class.exterior_zero (x : Class k G) : x.exterior 0 = 1 :=
  x.out.exterior_zero.cl

@[simp]
lemma Class.exterior_one (x : Class k G) : x.exterior 1 = x :=
  x.out.exterior_one.cl.trans x.cl_out

end OAI.NumberTheory.Langlands.FRep
