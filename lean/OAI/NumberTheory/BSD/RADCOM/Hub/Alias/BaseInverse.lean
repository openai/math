module
public import OAI.NumberTheory.BSD.RADCOM.C03.Strict.Signature
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Quasi

/-!
# Base change: going back

Suppose after changing the generic sheet along p, we have a comparison
from the original to the new coherent category, preserving the generic
square through p. We can invert and adjust.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Coh.Alias

open Sheet Ob Arr
variable {D W : Coh} [D.Strict] [W.Strict]
  (p : D.G.Map W.G) [p.Total] [p.PP] [p.Sym] [p.Strict]
  (J : W.C.Map D.C) [J.Total] [J.PP] [J.Sym]

structure Forward : Prop where
  rk (X) : (p.ob X).rk = X.rk
  bun (A) : D.Bundle (J.ob A) ↔ W.Bundle A
  deg (A) : D.d (J.ob A) = W.d A
  ob (A) : p.ob (D.η.ob (J.ob A)) = W.η.ob A
  arr (f) : p.arr (D.η.arr (J.arr f)) = W.η.arr f
  unit : p.arr (D.η.arr J.unit) = 1
  split (A B) :
    p.arr (D.η.arr (J.split A B)) = (W.η.ob A * W.η.ob B).id

namespace Forward
variable {p J}

omit [J.PP] in
theorem canAdjust (h : Forward p J)
    (c : D.C.Map W.C) [c.Total] [c.Sym]
    (ε : (J.comp c).Trans D.C.idMap) (i : ε.IsIso) (m : ε.Monoidal) :
    CanAdjust c p (fun X => p.arr (D.η.arr (ε.app X))) where
  rk := h.rk
  bundle {A} a := (h.bun _).mp ((D.bundle_iso (ε.on A) (by wt)).mpr a)
  d A := (h.deg _).symm.trans (D.d_iso (ε.on A) (by wt))
  on A := by rw [← h.ob]; wt
  iso _ := by wt
  natural f := by
    rwₒ [← h.arr, ← Map.arr_comp, ← Map.arr_comp, ← Map.arr_comp, ← Map.arr_comp,
      ← J.comp_arr, ← ε.natural]
    rfl
  unit := by
    have u := m.unit
    rwₒ [Map.unit_eq_one, one_comp, Map.comp_unit] at u
    rwₒ [u, Map.arr_comp, Map.arr_comp, h.unit, h.arr, one_comp]
  split A B := by
    have s := m.split A B (by wt) (by wt)
    rwₒ [Map.split_id, id_comp, Map.comp_split] at s
    rwₒ [s, Map.arr_comp, Map.arr_comp, Map.arr_mul, Map.arr_comp, Map.arr_comp,
      Map.arr_mul, h.split, h.arr, id_comp]

theorem inverse [Strictifier] [J.IsEquiv] (h : Forward p J) :
    ∃ F : D.Map W, F.Over p ∧ F.c.IsEquiv := by
  obtain ⟨F, α, o, i, -, -⟩ := Strictifier.adjust
    (h.canAdjust J.quasi _ J.isIso_quasiTarget J.monoidal_quasiTarget)
  have z := Map.Trans.isIso_inv i (fun _ _ => by wt)
  exact ⟨F, o, z.isEquiv z.respects (fun _ _ => by wt)⟩

end Forward

end OAI.NumberTheory.BSD.RADCOM.Coh.Alias
