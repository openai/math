module
public import OAI.NumberTheory.BSD.RADCOM.C05.Generation.Clean
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Ops
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Transport
import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Map

/-!
# Stability of cleanness

Preserved by tensor with constant factors and plugging in a fixed external point.
-/

public section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Generation

open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {k : Kinds} {s : Finset ℕ}

section
variable [C.Tensor] [C.Linear KB] [C.Rectangle] [C.Reg]
   [C.Biexact] [C.Compatible KB] [T.BasicLaws] {X : Grid T C}

theorem Clean.tensorLeft (h : Clean k s X) (A : C.Ob) :
    Clean k s (X.tensorLeft A) where
  toRegular := h.toRegular.tensorLeft closed A
  freeze v a := (h.freeze v a).map A.tensorLeft wd_closed
    (h.wall v.of_insert).typed (h.wall v).typed

theorem Clean.tensorRight (h : Clean k s X) (A : C.Ob) :
    Clean k s (X.tensorRight A) where
  toRegular := h.toRegular.tensorRight closed A
  freeze v a := (h.freeze v a).map A.tensorRight wd_closed
    (h.wall v.of_insert).typed (h.wall v).typed
end

/-- Disjoint axes with a common ambient. -/
structure Parts (s t u : Finset ℕ) : Prop where
  left : s ⊆ u
  right : t ⊆ u
  disjoint : Disjoint s t

variable {t u : Finset ℕ} {H : Face} {B : HMat ℕ}

theorem Parts.of_union (d : Disjoint s t) : Parts s t (s ∪ t) :=
  ⟨Finset.subset_union_left, Finset.subset_union_right, d⟩

theorem Parts.symm (p : Parts s t u) : Parts t s u :=
  ⟨p.right, p.left, p.disjoint.symm⟩

theorem Parts.plug (p : Parts s t u)
    (h : (wd k s).IsFace H) (b : k.Valid s true B) :
    (gd k t).Freeze H B (gd k u) where
  node v := (h.kunion v p.disjoint).kmono (Finset.union_subset p.left p.right)
  valid a := (b.mono p.left).add (Kinds.Valid.mono a p.right)
  step e := e.kmono p.right
  allows e := e.mono p.right

theorem Clean.plug [C.Linear KB] {Z : Grid T C} (z : Clean k u Z)
    (p : Parts s t u) (h : (wd k s).IsFace H) (b : k.Valid s true B) :
    Clean k t (Z.freeze H B) where
  toRegular := z.toRegular.freeze (p.plug h b)
  freeze {F q} v a := by
    have w := (p.plug h b).node v
    have d := h.kdisjoint v p.disjoint
    have m : q ∉ H ∪ F := by
      rw [Finset.mem_union]
      exact not_or.mpr ⟨Finset.disjoint_right.mp d (Finset.mem_insert_self ..), a⟩
    rw [Finset.union_insert] at w
    have g := z.freeze w m
    rw [← Finset.union_insert] at g
    exact g.shift (show (wd k t).Shift (wd k u) B from
      ⟨(p.plug h b).valid, fun v => Kinds.RayOn.mono v p.right, fun e => e⟩)

end OAI.NumberTheory.BSD.RADCOM.C05.Generation
