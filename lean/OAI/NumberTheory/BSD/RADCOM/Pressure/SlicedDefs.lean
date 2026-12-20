module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Defs

/-!
# Degree sliced along an interval
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Deg
open Sheet

variable {C : Sheet} {V : Type*} [Sub V]

/-- `E` on object `s.obj` is induced by `D` along `s`. -/
structure Sliced (D : Deg C.Cut V) (s : C.Slice) (E : Deg C.Cut V) : Prop where
  valid : s.Valid
  lo : D.Reg s.lo
  hi : D.Reg s.hi
  reg (x) : E.Reg x ↔ x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg {x} : E.Reg x → E.deg x = D.deg (s.pull x) - D.deg s.lo

@[expose] noncomputable def slice (D : Deg C.Cut V) (s : C.Slice) : Deg C.Cut V where
  Reg x := x ≤ s.obj.full ∧ D.Reg (s.pull x)
  deg x := D.deg (s.pull x) - D.deg s.lo

lemma sliced_slice {D : Deg C.Cut V} {s : C.Slice} (hs : s.Valid)
    (hlo : D.Reg s.lo) (hhi : D.Reg s.hi) :
    D.Sliced s (D.slice s) :=
  ⟨hs, hlo, hhi, fun _ => .rfl, fun _ => rfl⟩

end OAI.NumberTheory.BSD.RADCOM.Deg
