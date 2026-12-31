module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes

/-!
# Restrictions of symbol families

When the mask constrains only the parameters, freezing parameters
gives an unrestricted symbol; freezing the fiber preserves the mask.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

variable {ι κ : Type}

theorem Mask.map_inr_left (m : Mask ι) (w : List κ) : w.map Sum.inr ∈ m.left := by
  rw [Mask.mem_via]; simp

theorem Mask.map_inl_left (m : Mask ι) (w : List ι) :
    w.map Sum.inl ∈ (m.left : Mask (ι ⊕ κ)) ↔ w ∈ m := by
  rw [Mask.mem_via]; simp

namespace Gauge

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {P : Gauge} {k : ℕ∞} {x : ℋ E} {y : ℋ F}
  {c : ℋ (ι → ℝ)} {d : ℋ (κ → ℝ)} {s : ℋ ℝ} {m : Mask ι}
  {h : ℋ (E × F → G)}

theorem Drift.onFiber (hh : P.Drift k h (x, y) (Sum.elim c d) s m.left) :
    P.Drift k (fun z => h (x, z)) y d s :=
  hh.curryRight fun w _ => m.map_inr_left w

theorem Drift.onBase (hh : P.Drift k h (x, y) (Sum.elim c d) s m.left) :
    P.Drift k (fun z => h (z, y)) x c s m :=
  hh.curryLeft fun w => (m.map_inl_left w).mpr

theorem Sym.onFiber (hh : P.Sym k h (x, y) (Sum.elim c d) s m.left) :
    P.Sym k (fun z => h (x, z)) y d s :=
  hh.curryRight fun w _ => m.map_inr_left w

theorem Sym.onBase (hh : P.Sym k h (x, y) (Sum.elim c d) s m.left) :
    P.Sym k (fun z => h (z, y)) x c s m :=
  hh.curryLeft fun w => (m.map_inl_left w).mpr

end Gauge

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
