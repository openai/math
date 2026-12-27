module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Paths and loops (travel order)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath

variable {X : Type} [TopologicalSpace X]

abbrev Arc (a b : X) := Path.Homotopic.Quotient a b

open Path.Homotopic.Quotient

variable {a b : X}

/-- Fundamental group, multiplying loops in travel order. -/
def Loop (a : X) := Arc a a

def Loop.arc : Loop a ≃ Arc a a := Equiv.refl _

instance : Group (Loop a) where
  one := Loop.arc.symm (.refl a)
  mul x y := Loop.arc.symm ((Loop.arc x).trans (Loop.arc y))
  inv x := Loop.arc.symm ((Loop.arc x).symm)
  one_mul x := refl_trans _
  mul_one x := trans_refl _
  mul_assoc x y z := trans_assoc ..
  inv_mul_cancel x := symm_trans _

@[simp]
theorem Loop.arc_one : Loop.arc (1 : Loop a) = .refl a := rfl

@[simp]
theorem Loop.arc_mul (g h : Loop a) :
    Loop.arc (g*h) = (Loop.arc g).trans (Loop.arc h) := rfl

@[simp]
theorem Loop.arc_inv (g : Loop a) :
    Loop.arc g⁻¹ = (Loop.arc g).symm := rfl

instance : MulAction (Loop a) (Arc a b) where
  smul g p := (Loop.arc g).trans p
  one_smul _ := refl_trans _
  mul_smul _ _ _ := trans_assoc ..

theorem smul_def (g : Loop a) (p : Arc a b) : g • p = (Loop.arc g).trans p := rfl

theorem transitive (p q : Arc a b) : ∃ g : Loop a, g • p = q :=
  ⟨Loop.arc.symm (q.trans p.symm), by simp [smul_def, trans_assoc]⟩

variable {c : X}

@[simp]
theorem symm_trans_assoc (p : Arc a b) (q : Arc b c) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc]; simp

@[simp]
theorem trans_symm_assoc (p : Arc a b) (q : Arc a c) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc]; simp

variable {Y : Type} [TopologicalSpace Y]

theorem map_trans (p : Arc a b) (q : Arc b c) (f : C(X,Y)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind; induction q using Path.Homotopic.Quotient.ind
  simp [← mk_trans, ← mk_map, Path.map_trans]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath
