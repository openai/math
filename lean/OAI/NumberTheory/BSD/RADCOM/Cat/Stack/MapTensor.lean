module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Tensor

/-! Transport tensor products of stacks under strict maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} {ι κ : Type*}
open scoped Classical


namespace Map

variable {D : Sheet} [C.Tensor] [D.Tensor] (F : C.Map D) [F.Sym] [F.StrictMul]
  [Finite ι] [Finite κ] (s : C.Stack ι) (t : C.Stack κ)

theorem send_tensor (d : ∀ i, F.Dom (s.part i)) (e : ∀ j, F.Dom (t.part j)) :
    (s.tensor t).send F (fun i => F.dom_mul (d i.1) (e i.2)) =
      (s.send F d).tensor (t.send F e) := by
  refine Stack.ext_inc _ _ (funext fun i => F.ob_mul (d i.1) (e i.2))
    (F.ob_mul (F.dom_total s d) (F.dom_total t e)) (funext fun i => ?_)
  simp only [Stack.tensor_inc, Stack.send_inc]
  rw [F.arr_mul] <;> simp [d,e,F.dom_total s d,F.dom_total t e]

theorem map_tensor [F.Total] :
    (s.tensor t).map F = (s.map F).tensor (t.map F) :=
  F.send_tensor s t (fun _ => F.dom_all _) (fun _ => F.dom_all _)

theorem via_tensor (d : ∀ i, F.Dom (s.part i)) (e : ∀ j, F.Dom (t.part j)) :
    (s.tensor t).via F = (s.via F).tensor (t.via F) := by
  rw [s.via_eq_send F d, t.via_eq_send F e, ← F.send_tensor, Stack.via_eq_send]

variable (X : C.Ob)

theorem send_tensorRight (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X) :
    (s.tensorRight X).send F (fun i => F.dom_mul (d i) e) =
      (s.send F d).tensorRight (F.ob X) := by
  refine Stack.ext_inc _ _ (funext fun i => F.ob_mul (d i) e)
    (F.ob_mul (F.dom_total s d) e) (funext fun i => ?_)
  simp only [Stack.tensorRight_inc, Stack.send_inc]
  rw [F.arr_mul, F.arr_id e] <;> simp [d,e,F.dom_total s d]

theorem map_tensorRight [F.Total] :
    (s.tensorRight X).map F = (s.map F).tensorRight (F.ob X) :=
  F.send_tensorRight s X (fun _ => F.dom_all _) (F.dom_all _)

theorem via_tensorRight (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X) :
    (s.tensorRight X).via F = (s.via F).tensorRight (F.ob X) := by
  rw [s.via_eq_send F d, ← F.send_tensorRight s X d e, Stack.via_eq_send]

theorem send_tensorLeft (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X) :
    (s.tensorLeft X).send F (fun i => F.dom_mul e (d i)) =
      (s.send F d).tensorLeft (F.ob X) := by
  refine Stack.ext_inc _ _ (funext fun i => F.ob_mul e (d i))
    (F.ob_mul e (F.dom_total s d)) (funext fun i => ?_)
  simp only [Stack.tensorLeft_inc, Stack.send_inc]
  rw [F.arr_mul, F.arr_id e] <;> simp [d,e,F.dom_total s d]

theorem map_tensorLeft [F.Total] :
    (s.tensorLeft X).map F = (s.map F).tensorLeft (F.ob X) :=
  F.send_tensorLeft s X (fun _ => F.dom_all _) (F.dom_all _)

theorem via_tensorLeft (d : ∀ i, F.Dom (s.part i)) (e : F.Dom X) :
    (s.tensorLeft X).via F = (s.via F).tensorLeft (F.ob X) := by
  rw [s.via_eq_send F d, ← F.send_tensorLeft s X d e, Stack.via_eq_send]

end Map
end OAI.NumberTheory.BSD.RADCOM.Sheet
