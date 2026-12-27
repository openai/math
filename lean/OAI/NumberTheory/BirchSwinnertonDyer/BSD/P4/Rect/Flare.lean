module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Awning
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ward.WardJet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Jet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.See
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Flint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Grants
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Nominal.Spark

/-!
# Ignition on a column

Horizontal activation on a singleton step is characterized at finite
fibres by restricting a jet column to its leg. We identify
the arithmetic step via its slot projection; use `send` for the
slot evaluation in any regular boxes.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect

open _root_.CategoryTheory CategoryTheory P2 SharedCat P3.Stars Log
open scoped ObjLinear

open P3.Raw (Sheet)

variable {C : Context}

/-- Finite fibre calculation in boxes seeing the leg. -/
theorem ignite_jet (P : Pool C) (Y : Primary) {i : ℝ}
    (hi : i ∈ C.model.axes) (fresh : i ∉ P.active)
    (I : Slab) {c : ℝ} (hc : I.hi ≤ c)
    (p : Nat.Primes) (v : Y.dR p)
    {W : WX C} [Subsingleton W.α] {u : W.α} {ps : List (Cut W.T)} {d : W.T} {x : W.I}
    (place : W.k u x = i)
    (h : W.Ward ps x c)
    (s : ((W.shelf ps 1).box d).SeesG (.towerPlus _ p) u
      ((Backdrop.nominal C).legging_zero Y.height (Aster.single i) I))
    (t : ((W.shelf ps (W.voice Y x c)).box d).SeesG (.towerPlus _ p) u
      ((Backdrop.nominal C).legging Y (Aster.single i) I c 0)) :
    ((Sheet.base C).lampDress.res
        ((Backdrop.nominal C).legging_zero Y.height (Aster.single i) I)).finite p ≫
      s.send t ((Γmap ((h.jet Y p).col v)).app d) ≫
      ((Backdrop.nominal C).stepMap Y (Aster.single i) I c 0).toFinite p =
      (Sheet.flame C).hom.finite p ≫
      (P.jetJ Y p).col (Y.tan p v) ≫
      (ignite P Y i I).toFinite p := by
  exact Backdrop.Nominal.ignite_jet P Y hi fresh I hc p v place h s t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect
