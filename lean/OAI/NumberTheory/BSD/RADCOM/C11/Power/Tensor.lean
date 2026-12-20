module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Tensor
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Defs
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Reindex
public import OAI.NumberTheory.BSD.RADCOM.C11.Power.Append
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Tensor

/-!
# Tensor product and lexicographic product

Two filtrations with identical grading objects and a cellwise
comparison covering identities. Lexicographic product preserves
chainability; literal tensor product preserves `Over`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
variable {C : Sheet} [C.Tensor]

namespace Slice
@[simp, wt] theorem host_lex (s t : C.Slice) : (s.lex t).host = s.host * t.host := rfl
@[simp, wt] theorem obj_lex (s t : C.Slice) : (s.lex t).obj = s.obj * t.obj := rfl

namespace Valid
variable [C.Reg] [C.Biexact] {s t : C.Slice} (hs : s.Valid) (ht : t.Valid)
include hs ht

theorem flatten_lex :
    Flatten (s * t.host.whole) (s.obj.whole * t) (s.lex t) :=
  (hs.mul t.host.valid_whole).flatten (s.obj.valid_whole.mul ht) rfl

theorem lex : (s.lex t).Valid := (hs.flatten_lex ht).tot

theorem over_lex :
    (s * t).Over (s.lex t) (s.host * t.host).id (s.obj * t.obj).id :=
  hs.flatten_whole.over_mul ht.whole_flatten (hs.flatten_lex ht)

variable [C.Rectangle]

omit ht in
private theorem pull_strip {Y : C.Ob} {V : C.Cut} (hv : V ≤ Y.full) :
    (s * Y.whole).pull (s.obj.full * V) = s.lo * Y.full ⊔ s.hi * V := by
  rw [hs.pull_mul Y.valid_whole le_rfl hv, hs.lo_mul_whole,
    hs.pull_full, Ob.pull_whole, inf_eq_left.mpr hv, sup_comm]

theorem lo_lex : (s.lex t).lo = s.lo * t.host.full ⊔ s.hi * t.lo := by
  rw [(hs.flatten_lex ht).lo, ht.lo_whole_mul, hs.pull_strip ht.lo_le]

theorem hi_lex : (s.lex t).hi = s.lo * t.host.full ⊔ s.hi * t.hi := by
  rw [(hs.flatten_lex ht).hi, hi_mul, Ob.hi_whole, hs.pull_strip ht.hi_le]

end Valid
end Slice

namespace Fil
variable {α β : Type} [Finite α] [Finite β] (f : C.Fil α) (g : C.Fil β)

def tensor : C.Fil (α × β) where
  base := f.base * g.base
  cell i := f.cell i.1 * g.cell i.2
  stack := f.stack.tensor g.stack

@[simp, wt] theorem tensor_base : (f.tensor g).base = f.base * g.base := rfl
@[simp] theorem tensor_gr : (f.tensor g).gr = f.gr * g.gr := rfl
@[simp] theorem tensor_stack : (f.tensor g).stack = f.stack.tensor g.stack := rfl
@[simp] theorem tensor_cell (i : α × β) :
    (f.tensor g).cell i = f.cell i.1 * g.cell i.2 := rfl

def lex : C.Fil (α × β) where
  base := f.base * g.base
  cell i := (f.cell i.1).lex (g.cell i.2)
  stack := f.stack.tensor g.stack

@[simp, wt] theorem lex_base : (f.lex g).base = f.base * g.base := rfl
@[simp] theorem lex_gr : (f.lex g).gr = f.gr * g.gr := rfl
@[simp] theorem lex_stack : (f.lex g).stack = f.stack.tensor g.stack := rfl
@[simp] theorem lex_cell (i : α × β) :
    (f.lex g).cell i = (f.cell i.1).lex (g.cell i.2) := rfl

variable {f g} [C.Biexact]

theorem Valid.tensor (hf : f.Valid) (hg : g.Valid) : (f.tensor g).Valid where
  cell i := (hf.cell i.1).mul (hg.cell i.2)
  host i := by simp [hf.host, hg.host]
  obj i := by simp [hf.obj, hg.obj]

theorem Valid.lex [C.Reg] (hf : f.Valid) (hg : g.Valid) : (f.lex g).Valid where
  cell i := (hf.cell i.1).lex (hg.cell i.2)
  host i := by simp [hf.host, hg.host]
  obj i := by simp [hf.obj, hg.obj]

theorem Over.tensor {f' : C.Fil α} {g' : C.Fil β} {x y z w : C.Arr}
    (hf : f.Over f' x y) (hg : g.Over g' z w) :
    (f.tensor g).Over (f'.tensor g') (x * z) (y * w) := by
  refine (hf.src.tensor hg.src).over_of_inc (hf.tgt.tensor hg.tgt)
    (hf.arr.mul hg.arr) (hf.gr.mul hg.gr)
    (k := fun i => f.cellAct f' x i.1 * g.cellAct g' z i.2)
    (fun i => (hf.cell_over i.1).mul (hg.cell_over i.2)) ?_
  intro i
  have := hf.gr
  have := hg.gr
  have := hf.cell_on i.1
  have := hg.cell_on i.2
  rwₒ [tensor_stack, tensor_stack, Stack.tensor_inc, Stack.tensor_inc,
    ← Arr.comp_mul_comp, hf.inc, hg.inc, Arr.comp_mul_comp]

theorem Valid.over_lex [C.Reg] (hf : f.Valid) (hg : g.Valid) :
    (f.tensor g).Over (f.lex g) (f.base * g.base).id (f.gr * g.gr).id := by
  refine (hf.tensor hg).over_of_inc (hf.lex hg) (by simp) (by simp)
    (k := fun i => ((f.stack.tensor g.stack).part i).id) ?_ ?_
  · intro i
    simpa [hf.host, hg.host, hf.obj, hg.obj] using
      (hf.cell i.1).over_lex (hg.cell i.2)
  · intro i
    rw [tensor_stack, lex_stack]
    exact (Arr.id_comp ((f.stack.tensor g.stack).tgt_inc i)).trans
      (Arr.comp_id ((f.stack.tensor g.stack).src_inc i)).symm

theorem Amp.tensor {ι κ : Type*} [Finite ι] [Finite κ] {a b : C.Stack ι}
    {c d : C.Stack κ} {f' : C.Fil α} {g' : C.Fil β}
    (hf : f.Amp f' a b) (hg : g.Amp g' c d) :
    (f.tensor g).Amp (f'.tensor g') (a.tensor c) (b.tensor d) where
  src := hf.src.tensor hg.src
  valid _ := hf.src.tensor hg.src
  total := hf.total.tensor hg.total
  base := by simp [hf.base, hg.base]
  gr := by simp [hf.gr, hg.gr]
  base_part _ := by simp [hf.base_part, hg.base_part]
  gr_part _ := by simp [hf.gr_part, hg.gr_part]
  inc i := by
    rw [Stack.tensor_inc, Stack.tensor_inc]
    exact (hf.inc i.1).tensor (hg.inc i.2)
  pr i := by
    rw [Stack.tensor_pr, Stack.tensor_pr]
    exact (hf.pr i.1).tensor (hg.pr i.2)

variable [C.Rectangle]

theorem Valid.tensor_cut [C.PureRects] (hf : f.Valid) (hg : g.Valid) {U V : C.Cut}
    (hu : U ≤ f.base.full) (hv : V ≤ g.base.full) :
    (f.tensor g).cut (U * V) = f.cut U * g.cut V := by
  rw [cut, cut, cut, tensor_stack, ← Stack.tensor_box _ _ (hf.push_le U) (hg.push_le V)]
  refine congrArg _ (funext fun i => ?_)
  exact (hf.cell i.1).push_mul_any (hg.cell i.2)
    (by rwa [hf.host]) (by rwa [hg.host])

variable [C.Reg]

theorem Valid.lex_lo (hf : f.Valid) (hg : g.Valid) (i : α × β) :
    (f.lex g).lo i = f.lo i.1 * g.base.full ⊔ f.hi i.1 * g.lo i.2 := by
  rw [lo, lex_cell, (hf.cell i.1).lo_lex (hg.cell i.2), hg.host]

theorem Valid.lex_hi (hf : f.Valid) (hg : g.Valid) (i : α × β) :
    (f.lex g).hi i = f.lo i.1 * g.base.full ⊔ f.hi i.1 * g.hi i.2 := by
  rw [hi, lex_cell, (hf.cell i.1).hi_lex (hg.cell i.2), hg.host]

theorem Chainable.lex (hf : f.Chainable) (hg : g.Chainable) : (f.lex g).Chainable := by
  obtain ⟨_, hf⟩ := hf
  obtain ⟨_, hg⟩ := hg
  let X := f.base * g.base
  let c := hf.fchain.append (fun _ => hg.fchain) X X.id (by simp [X]) (by wt)
  let e : α × β ≃ c.ι := {
    toFun := fun i => toLex ⟨i.1, i.2⟩
    invFun := fun z => ((ofLex z).1, (ofLex z).2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  have h := hf.toValid.lex hg.toValid
  refine h.chainable c e (fun i => ?_) (fun i => ?_)
  · change _ = X.id.map (f.lo i.1 * g.base.full ⊔ f.hi i.1 * g.lo i.2)
    rw [← hf.lex_lo hg.toValid i, Ob.map_id]
    exact (inf_eq_left.mpr (h.lo_le i)).symm
  · change _ = X.id.map (f.lo i.1 * g.base.full ⊔ f.hi i.1 * g.hi i.2)
    rw [← hf.lex_hi hg.toValid i, Ob.map_id]
    exact (inf_eq_left.mpr (h.hi_le i)).symm

theorem Valid.lex_rowsTensor [C.PureRects] (hf : f.Valid) (hg : g.Valid)
    (ι κ : Type*) [Finite ι] [Finite κ] {U V : C.Cut}
    (hu : U ≤ (f.base.cols ι).full) (hv : V ≤ (g.base.cols κ).full) :
    f.gr.rowsTensor g.gr ι κ ((f.cols ι).cut U) ((g.cols κ).cut V) ≤
      ((f.lex g).cols (ι × κ)).cut (f.base.rowsTensor g.base ι κ U V) := by
  have t := (hf.cols ι).tensor (hg.cols κ)
  have h : ((f.cols ι).tensor (g.cols κ)).Over ((f.lex g).cols (ι × κ))
      (f.base.tensorJoin g.base ι κ) (f.gr.tensorJoin g.gr ι κ) := by
    unfold Ob.tensorJoin
    refine ((hf.lex hg).cols_spec (ι × κ)).over_lift t ?_
    intro i
    have h := ((hf.cols_spec ι).pr i.1).tensor ((hg.cols_spec κ).pr i.2)
    have hh := (hf.over_lex hg).comp h
    erw [Arr.id_comp h.arr.tgt, Arr.id_comp h.gr.tgt] at hh
    exact hh
  rw [Ob.rowsTensor, ← (hf.cols ι).tensor_cut (hg.cols κ) hu hv]
  exact h.map_cut_le le_rfl

end Fil
end OAI.NumberTheory.BSD.RADCOM.Sheet
