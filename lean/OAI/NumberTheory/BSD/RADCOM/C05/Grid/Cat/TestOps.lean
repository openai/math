module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.ResTest
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Stack
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Grid
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Map
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors

/-!
# Restriction tests: sums and functors

Kernel lengths add under stacking and scale under tensor amplification.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05

open Sheet Grid
open scoped Classical

variable {C : Sheet}

variable {T : Tower} {W : Grid T C} {τ : ResTest} {A : HMat ℕ} {D : GridDom}

namespace ResTest

theorem transp_inc {ι κ : Type*} [Finite ι] [Finite κ]
    (s : C.Stack ι) (r : ι → C.Stack κ) (c : κ → C.Stack ι)
    (hr : ∀ i, s.part i = (r i).total)
    (h : ∀ i j, (r i).part j = (c j).part i) (j : κ) :
    (s.transp r c hr h).inc j = (c j).diag s (fun i => (r i).inc j) := by
  refine (c j).inc_ext (X := s.total) ?_ (by wt) fun i => ?_
  · exact (s.transp r c hr h).inc_on j
  · rw [Stack.transp_inc_inc, Stack.diag_inc]
    intro i
    rw [← h, hr]
    wt

namespace Valid

section
variable [C.Length] {ι : Type*} [Fintype ι] {Z : ι → Grid T C}

/-- Kernel lengths add if objects form stacks and injections commute with
the tested restrictions. -/
theorem len_sum {d : Face → Prop} (h : τ.Valid d) {B : ι → HMat ℕ}
    (s : Face → C.Stack ι)
    (p : ∀ ⦃F⦄, d F → ∀ i, (s F).part i = (Z i).X F (B i))
    (t : ∀ ⦃F⦄, d F → (s F).total = W.X F A)
    (inc : ∀ i, ResHom d (Z i) (B i) W A (fun F => (s F).inc i)) :
    τ.len W A = ∑ i, τ.len (Z i) (B i) := by
  let a := (τ.domain W A).transp (fun j => s (τ.src j)) (fun i => τ.domain (Z i) (B i))
    (fun j => (t (h.src j)).symm) (fun j => p (h.src j))
  let b := (τ.range W A).transp (fun j => s (τ.tgt j)) (fun i => τ.range (Z i) (B i))
    (fun j => (t (h.tgt j)).symm) (fun j => p (h.tgt j))
  let f (i : ι) := τ.matrix (Z i) (B i)
  have hf (i) : f i :ₒ a.part i ⟶ b.part i := matrix_on ..
  have e : τ.matrix W A = a.diag b f := by
    have on : τ.matrix W A :ₒ a.total ⟶ b.total := matrix_on ..
    refine a.inc_ext on (by wt) fun i => ?_
    rw [a.diag_inc b hf]
    unfold a b
    rw [transp_inc, transp_inc]
    exact (h.matrix_naturality (inc i)).symm
  unfold len ker
  rw [e, a.ker_diag b hf]
  exact a.len_box (fun i => ker_le ..)

theorem len_stacked (h : τ.Valid D.Node) (a : D.Valid A) {S}
    (w : W.Stacked D Z S) :
    τ.len W A = ∑ i, τ.len (Z i) A :=
  h.len_sum (fun F => S F A) (fun F _ => w.part F A) (fun F _ => w.total F A)
    (fun i => (w.inc i).resHom a)

theorem len_stack (h : τ.Valid D.Node) (a : D.Valid A)
    (s : C.StackShape ι) (w : ∀ i, (Z i).Typed D) :
    τ.len (Grid.stack s Z) A = ∑ i, τ.len (Z i) A :=
  h.len_stacked a (stack_stacked s w)

end
end Valid

section

variable {E : Sheet} (φ : C.Map E) [φ.Total]

theorem entry_map (τ : ResTest) (W : Grid T C) (A : HMat ℕ) (j i) :
    τ.entry (W.map φ) A j i = φ.arr (τ.entry W A j i) := by
  unfold entry
  cases τ.coef j i with
  | zero => rw [φ.arr_zeroT]; rfl
  | pos => rfl
  | neg => rw [φ.arr_negT]; rfl

namespace Valid

theorem len_map_ker [E.Length] (h : τ.Valid D.Node) (w : W.Typed D) (a : D.Valid A) :
    τ.len (W.map φ) A = OAI.NumberTheory.HeckeWeil.AR.len (φ.arr (τ.matrix W A)).ker := by
  unfold len ker matrix
  have e : τ.entry (W.map φ) A = fun j i => φ.arr (τ.entry W A j i) :=
    funext fun _ => funext fun _ => entry_map ..
  rw [φ.arr_matT _ _ (h.entry_on w a), e]
  exact ResSq.len_mat_ker _ _ _ _ (fun j i => φ.arr_on (h.entry_on w a j i)) rfl rfl

theorem len_map [C.Length] [E.Length] [φ.PP] [φ.LengthPreserving]
    (h : τ.Valid D.Node) (w : W.Typed D) (a : D.Valid A) :
    τ.len (W.map φ) A = τ.len W A := by
  rw [h.len_map_ker φ w a, ← φ.cut_kerT, φ.len_cut (φ.dom_all _) (Arr.ker_le_full _)]
  rfl

end Valid

end

namespace Valid

variable [C.Tensor] [C.Rectangle] [C.Length] [C.ProductLength]

theorem len_tensorLeft (h : τ.Valid D.Node) (w : W.Typed D) (a : D.Valid A) (X : C.Ob) :
    τ.len (W.tensorLeft X) A = X.rk * τ.len W A := by
  refine (h.len_map_ker X.tensorLeft w a).trans ?_
  unfold len ker
  apply add_left_cancel (a := OAI.NumberTheory.HeckeWeil.AR.len (X.id * τ.matrix W A))
  rw [Ob.tensorLeft_arr, Arr.len_add_ker, Arr.len_mul, Ob.len_id,
    ← mul_add, Arr.len_add_ker, Arr.src_mul, Ob.rk_mul, Ob.src_id]

theorem len_tensorRight (h : τ.Valid D.Node) (w : W.Typed D) (a : D.Valid A) (X : C.Ob) :
    τ.len (W.tensorRight X) A = τ.len W A * X.rk := by
  refine (h.len_map_ker X.tensorRight w a).trans ?_
  unfold len ker
  apply add_left_cancel (a := OAI.NumberTheory.HeckeWeil.AR.len (τ.matrix W A * X.id))
  rw [Ob.tensorRight_arr, Arr.len_add_ker, Arr.len_mul, Ob.len_id,
    ← add_mul, Arr.len_add_ker, Arr.src_mul, Ob.rk_mul, Ob.src_id]

end Valid

section

variable [C.Length] {U : Face → HMat ℕ → C.Cut}

theorem Valid.len_sub_le [C.Reg] (h : τ.Valid D.Node)
    (w : W.Typed D) (a : D.Valid A) (u : W.Stable D U) :
    τ.len (W.sub U) A ≤ τ.len W A :=
  h.len_le ((u.incl w).resHom a) (fun _ _ => Ob.mono_incl ..)

theorem Valid.len_le_add_quot [C.Ab] (h : τ.Valid D.Node)
    (w : W.Typed D) (a : D.Valid A) (u : W.Stable D U) :
    τ.len W A ≤ τ.len (W.sub U) A + τ.len (W.quot U) A :=
  h.len_le_add ((u.incl w).resHom a) ((u.proj w).resHom a)
    (fun _ _ => Ob.mono_incl ..)
    (fun _ _ => Ob.exact_incl_proj ..)

end

end ResTest
end OAI.NumberTheory.BSD.RADCOM.C05
