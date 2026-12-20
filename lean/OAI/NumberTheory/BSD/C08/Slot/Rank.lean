module

public import OAI.NumberTheory.BSD.C08.Slot.Action
public import OAI.NumberTheory.BSD.Cat.Arrow.Proj

public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot
open Obj HeckeWeil.AR

variable {C : Stage} [C.Tensor] [C.TensorVol] [C.Strict]
variable {X Y S : C.Obj} {s : Slot X Y}

theorem Backed.rk_end (hs : s.Backed S) (f : X ⟶ₒ X) :
    (s.end f).rk = f.rk * S.vol := by
  rw [Hom.rk_eq, ← s.cut_range, hs.len_cut]
  rfl

theorem rk_end (s : Slot X Y) (f : X ⟶ₒ X) :
    (s.end f).rk = f.rk * s.aux.vol :=
  s.backed_aux.rk_end _

theorem rk_iso_end (e : X ≅ₒ Y) (f : X ⟶ₒ X) :
    ((iso e).end f).rk = f.rk := by
  have h : (iso e).Backed C.unit := backed_of _
  rw [h.rk_end, TensorVol.vol_unit, mul_one]

omit [C.TensorVol] [C.Strict] in
theorem isProj (s : Slot X Y) {U : X.Cut} {f : X ⟶ₒ X} (h : f.IsProj U) :
    (s.end f).IsProj (s.cut U) :=
  ⟨by rw [← map_mul, h.sq], by rw [← s.cut_range, h.range]⟩

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
