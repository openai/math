module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FirstTape

/-!
# Literal folding at one modulus

Each additive operation between sheets at the same modulus acts
by literal reduction; the
reduction may be computed on arbitrary lifts.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField ALab
open scoped Ac

variable {o : OrdFrame} {m l k : o.Axes} {U W : o.Width} {n : ℕ}
  {F K L : Type} [Field F] [Field K] [Field L]

lemma printSheet_zero {x : sheet F m n} :
    printSheet W n x = 0 ↔ ∃ y, x = (W.L n : ℕ) • y := by
  constructor
  · intro e
    have h (i) := OKMod.mk_eq_zero.mp (congrFun e i)
    choose y hy using h
    exact ⟨y,funext fun i => by rw [Pi.smul_apply,nsmul_eq_mul,hy]⟩
  · rintro ⟨y,rfl⟩
    funext i
    apply OKMod.mk_eq_zero.mpr
    rw [Pi.smul_apply,nsmul_eq_mul]
    exact dvd_mul_right ..

lemma printSheet_congr {x y : sheet F m n} (f : sheet F m n →+ sheet K l n)
    (e : printSheet W n x = printSheet W n y) :
    printSheet W n (f x) = printSheet W n (f y) := by
  rw [← sub_eq_zero,← map_sub,printSheet_zero] at *
  obtain ⟨z,e⟩ := e
  exact ⟨f z, by rw [← map_sub,e,map_nsmul]⟩

variable [NumberField F]

lemma operate_print (f : Op F m K l) (x : sheet F m n) :
    operate W W f n (printSheet W n x) = printSheet W n (f n x) :=
  printSheet_congr _ (print_write ..)

def operateAdd (W : o.Width) (f : Op F m K l) (n : ℕ) :
    vec F m W n →+ vec K l W n :=
  AddMonoidHom.mk' (operate W W f n) (by
    intro x y
    rw [← print_write _ x, ← print_write _ y, ← map_add, operate_print, operate_print,
      operate_print,map_add,map_add])

variable [NumberField K] [NumberField L]

lemma arrow_comp_fold (f : Op F m K l) (g : Op K l L k) :
    arrow W W g ≫ₐ arrow U W f = arrow U W (fun n => (g n).comp (f n)) := by
  rw [arrow_dual, arrow_dual, arrow_dual, ← Plan.Wire.dual_comp]
  congr 1
  apply Approx.ext
  intro x
  obtain ⟨x,rfl⟩ := o.U.cls_surjective x
  exact o.U.cls_eq.mpr (Filter.Eventually.of_forall (fun _ => operate_print ..))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
