module
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Whiskers
public import OAI.NumberTheory.BSD.RADCOM.C03.Carpet.Simulate.Rank
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringTask
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Carpet simulation
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Carpet

open Builder Sheet Arr Ob
variable {S : Studio} {P : Carpet S} {C : Sheet} {F : P.toSeed.Display C}
variable {A B Z : S.Obj}

namespace Operations

open OAI.NumberTheory.HeckeWeil.AR
variable (h : F.Simulation)

theorem realizes [C.Tensor] [C.Rectangle]
    (e : (ops h).Extended h.wires) : P.Realizes F where
  obj_one := e.one.symm
  obj_mul A B := by rw [e.mul, prod]
  arr_braid A B := by rw [e.swap, braid]
  arr_tensor f g := by
    rw [mul_eq_comp, F.tgt_arr, F.src_arr,
      e.right _ (F.wire f), e.left _ (F.wire g), right, left,
      Studio.whisker, ← F.arr_comp, S.tensor_comp_id]
  cut_right x B := by rw [e.cylR _ (F.cut_full x), cylR]

theorem productLength [C.Length] [C.Tensor] [C.Rectangle]
    (p : P.Pure) (v : P.PreservesLen F)
    (e : (ops h).Extended h.wires) : C.ProductLength where
  len_one := by
    rw [← Rectangle.full_one, e.one, unit, ← F.cut_top, v, P.rk_one]
  len_mul hu hv := by rw [e.rect hu hv, rankTest h p v hu hv]

end Operations

open Operations

theorem simulate [Whiskering.Available] (p : P.Pure) : P.HasSimulation := by
  obtain ⟨C,_,F,h,z,v,_⟩ := simulateRank P
  obtain ⟨t,r,u,e⟩ := Whiskering.Available.hasExtension (laws h) (rankTest h p v)
  exact ⟨C,t,r,inferInstance,F,u,inferInstance,productLength h p v e,h,z,realizes h e,v⟩

end OAI.NumberTheory.BSD.RADCOM.Carpet
