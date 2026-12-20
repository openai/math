module

public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Cancel
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom

public section

namespace OAI.NumberTheory.BSD.RADCOM.C11.XY
open Sheet

lemma direct {C : Sheet} [C.Length] [C.Ranked] (W : C.Ob) :
    IsDedekindFiniteMonoid W.End := by
  constructor
  intro a b h
  have m : b.arr.Mono := Arr.mono_of_left_inv (g := a.arr) (by
    rw [b.src_arr]
    exact congrArg Ob.Hom.arr h)
  have e : b.arr.Epi := by
    rw [Arr.mono_iff_len,b.src_arr] at m
    rwa [Arr.epi_iff_len,b.tgt_arr]
  exact Ob.Hom.ext (e.cancel (by simp) (by simp)
    (congrArg Ob.Hom.arr (show b * a * b = 1 * b by rw [mul_assoc,h,mul_one,one_mul])))

end OAI.NumberTheory.BSD.RADCOM.C11.XY
