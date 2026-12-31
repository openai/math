module

import OAI.NumberTheory.Langlands.Active.ActiveBasic
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Bend
public import OAI.NumberTheory.Langlands.LatticeModifications.Shank
public import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Reeling a bent entry
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

namespace Icarus
open scoped Ac

section

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
    {R : Graded N G} {F : AF N C} {A : Active F}
    {X X' Y Y' : N} {g h : G}
    (a : Mor X' X) (b : Mor Y Y')

theorem bend_zero :
    bend a b (0 : Car R A g X Y) = 0 := by
  apply Car.ext
  rw [bend_arr, Car.arr_zero, Car.arr_zero, Mor.zero_seq, Mor.seq_zero]

theorem bent (f : Ent R A ⟨g,X⟩ ⟨h,Y⟩) :
    Ent.seq (x := ⟨g,X'⟩) (y := ⟨g,X⟩) (z := ⟨h,Y'⟩)
      (Ent.ofEq R A rfl (F.map a)) (Ent.seq f (Ent.ofEq R A rfl (F.map b))) =
      bend a b f := by
  unfold Ent.seq Ent.ofEq
  rw [Car.regrade_thenTo, Car.thenTo_regrade]
  rfl

theorem whiskL_bend (Z : N) (f : Car R A g X Y) :
    (bend a b f).whiskL Z = bend (Z ◁ₐ a) (Z ◁ₐ b) (f.whiskL Z) := by
  unfold bend
  rw [Car.whiskL_thenTo, Car.whiskL_thenTo, Car.whiskL_pure,
    Car.whiskL_pure, A.wl_passive, A.wl_passive]

theorem whiskR_bend (Z : N) (f : Car R A g X Y) :
    (bend a b f).whiskR Z = bend (a ▷ₐ Z) (b ▷ₐ Z) (f.whiskR Z) := by
  unfold bend
  rw [Car.whiskR_thenTo, Car.whiskR_thenTo, Car.whiskR_pure,
    Car.whiskR_pure, A.wr_passive, A.wr_passive]

theorem wl_bend (z : Atom N G) (f : Ent R A ⟨g,X⟩ ⟨h,Y⟩) :
    Ent.wl (x := ⟨g,X'⟩) (y := ⟨h,Y'⟩) z (bend a b f) =
      bend (z.aux ◁ₐ a) (z.aux ◁ₐ b) (Ent.wl z f) := by
  unfold Ent.wl
  rw [whiskL_bend]
  exact (bend_regrade ..).symm

theorem wr_bend (z : Atom N G) (f : Ent R A ⟨g,X⟩ ⟨h,Y⟩) :
    Ent.wr (x := ⟨g,X'⟩) (y := ⟨h,Y'⟩) (bend a b f) z =
      bend (a ▷ₐ z.aux) (b ▷ₐ z.aux) (Ent.wr f z) := by
  unfold Ent.wr
  rw [whiskR_bend]
  exact (bend_regrade ..).symm

end
