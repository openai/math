module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row.Reg.RegFrames
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Rig

/-!
# The family Rig
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row

open CategoryTheory MonoidalCategory H2

variable {I : Type} [Nonempty I]

@[instance_reducible]
def Menu.rig (m : Menu I) (R : Type) [CommRing R] [CharZero R] : Rig where
  Ob := Reg m R
  count := Reg.cnt
  pos' := Reg.cnt_pos
  mul' _ _ := rfl
  unit' := rfl
  iso' e := (Reg.of_iso e).2
  rel x y := x.grade = y.grade
  equiv' := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  single' x := by obtain ⟨y,h,e⟩ := x.exists_bare; exact ⟨y,e.symm,h⟩
  sum' {x y} h := ⟨x.add y h, rfl, ⟨Reg.frame h⟩⟩
  has_iso' := Reg.iso_of
  nz' := Reg.nonzero
  sparse' f h := of_not_not fun g => h (Reg.cross g f)

variable {m : Menu I} {R : Type} [CommRing R] [CharZero R]

theorem rig_cnt (X : m.rig R) : cnt X = Reg.cnt X := rfl

theorem rig_gd (X Y : m.rig R) : Gd X Y ↔ Reg.grade X = Reg.grade Y := Iff.rfl




/-- Type ascription as object of rig. -/
abbrev Reg.obj (X : Reg m R) : m.rig R := X

namespace Menu

variable {X Y : m.rig R}

/-- Canonical sum as rig object, to help inference. Use `Menu.sum` or
`(X.add Y h).obj`. -/
abbrev sum (X Y : m.rig R) (h : X.grade = Y.grade) : m.rig R := X.add Y h

abbrev frame (h : X.grade = Y.grade) : SumFrame X Y (sum X Y h) := Reg.frame h

abbrev perm (e : Reg.Renum X Y) : X ≅ Y := Reg.perm e

end Menu
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Row
