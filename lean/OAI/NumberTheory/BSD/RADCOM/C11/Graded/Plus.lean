module
public import OAI.NumberTheory.BSD.RADCOM.C11.Graded.BundleMk
public import OAI.NumberTheory.BSD.RADCOM.Cat.Slice.Plus

/-!
# Binary direct sums and grading
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Fil

variable {C : Sheet} {γ : Type} [Finite γ] {f g f' g' : C.Fil γ}
    {x y x' y' : C.Arr}

namespace Valid
variable (hf : f.Valid) (hg : g.Valid)
include hf hg

theorem plus : (f ⊞ g).Valid where
  cell i := (hf.cell i).plus (hg.cell i)
  host i := by rw [plus_cell, Slice.host_plus, plus_base, hf.host, hg.host]
  obj i := by rw [plus_cell, Slice.obj_plus, plus_stack_part, hf.obj, hg.obj]

theorem over_inl :
    f.Over (f ⊞ g) (f.base.inl g.base) (f.gr.inl g.gr) := by
  refine hf.over_of_inc (hf.plus hg) (by simp) (by simp)
    (k := fun i => (f.stack.part i).inl (g.stack.part i)) ?_ ?_
  · intro i
    rw [← hf.obj, ← hg.obj, ← hf.host i, ← hg.host i]
    exact (hf.cell i).over_inl (hg.cell i)
  · intro i
    simp [plus_stack, gr]

theorem over_inr :
    g.Over (f ⊞ g) (f.base.inr g.base) (f.gr.inr g.gr) := by
  refine hg.over_of_inc (hf.plus hg) (by simp) (by simp)
    (k := fun i => (f.stack.part i).inr (g.stack.part i)) ?_ ?_
  · intro i
    rw [← hf.obj, ← hg.obj, ← hf.host i, ← hg.host i]
    exact (hf.cell i).over_inr (hg.cell i)
  · intro i
    simp [plus_stack, gr]

theorem over_fst :
    (f ⊞ g).Over f (f.base.fst g.base) (f.gr.fst g.gr) := by
  refine (hf.plus hg).over_of_pr hf (by simp) (by simp)
    (k := fun i => (f.stack.part i).fst (g.stack.part i)) ?_ ?_
  · intro i
    rw [← hf.obj, ← hg.obj, ← hf.host i, ← hg.host i]
    exact (hf.cell i).over_fst (hg.cell i)
  · intro i
    simp [plus_stack, gr]

theorem over_snd :
    (f ⊞ g).Over g (f.base.snd g.base) (f.gr.snd g.gr) := by
  refine (hf.plus hg).over_of_pr hg (by simp) (by simp)
    (k := fun i => (f.stack.part i).snd (g.stack.part i)) ?_ ?_
  · intro i
    rw [← hf.obj, ← hg.obj, ← hf.host i, ← hg.host i]
    exact (hf.cell i).over_snd (hg.cell i)
  · intro i
    simp [plus_stack, gr]

theorem bundle_pair :
    Bundle (fun b => cond b g f) (f ⊞ g)
      (Stack.pair f.base g.base) (Stack.pair f.gr g.gr) where
  valid
    | false => hf
    | true => hg
  total := hf.plus hg
  base := rfl
  gr := rfl
  base_part := by intro i; cases i <;> rfl
  gr_part := by intro i; cases i <;> rfl
  inc
    | false => hf.over_inl hg
    | true => hf.over_inr hg
  pr
    | false => hf.over_fst hg
    | true => hf.over_snd hg

theorem plus_lo (i : γ) :
    (f ⊞ g).lo i = f.base.box g.base (f.lo i) (g.lo i) := by
  rw [(hf.bundle_pair hg).lo, Stack.pair_box]
  rfl

theorem plus_hi (i : γ) :
    (f ⊞ g).hi i = f.base.box g.base (f.hi i) (g.hi i) := by
  rw [(hf.bundle_pair hg).hi, Stack.pair_box]
  rfl

theorem plus_cut (U V : C.Cut) :
    (f ⊞ g).cut (f.base.box g.base U V) = f.gr.box g.gr (f.cut U) (g.cut V) := by
  have h := (hf.bundle_pair hg).cut_box (fun b => cond b V U)
  rw [Stack.pair_box, Stack.pair_box] at h
  exact h

theorem plus_pull (U V : C.Cut) (i : γ) :
    (f ⊞ g).pull i (f.gr.box g.gr U V) = f.base.box g.base (f.pull i U) (g.pull i V) := by
  have h := (hf.bundle_pair hg).pull_box (fun b => cond b V U) i
  rw [Stack.pair_box, Stack.pair_box] at h
  exact h

end Valid

theorem Chain.plus [LinearOrder γ] (hf : f.Chain) (hg : g.Chain) : (f ⊞ g).Chain :=
  (hf.bundle_pair hg.toValid).chain (by rintro (_|_); exact hf; exact hg)

namespace Over

theorem pair (h : f.Over g x y) (h' : f.Over g' x' y') :
    f.Over (g ⊞ g') (x.pair x') (y.pair y') := by
  have H := (h.tgt.bundle_pair h'.tgt).over_lift h.src
    (x := fun b => cond b x' x) (y := fun b => cond b y' y)
    (by rintro (_|_); exact h; exact h')
  rw [Stack.pair_lift, Stack.pair_lift] at H
  · exact H
  · rintro (_|_); exact h.gr; exact h'.gr
  · rintro (_|_); exact h.arr; exact h'.arr

theorem copair (h : f.Over g x y) (h' : f'.Over g x' y') :
    (f ⊞ f').Over g (x.copair x') (y.copair y') := by
  have H := (h.src.bundle_pair h'.src).over_desc h.tgt
    (x := fun b => cond b x' x) (y := fun b => cond b y' y)
    (by rintro (_|_); exact h; exact h')
  rw [Stack.pair_desc, Stack.pair_desc] at H
  · exact H
  · rintro (_|_); exact h.gr; exact h'.gr
  · rintro (_|_); exact h.arr; exact h'.arr

theorem plus (h : f.Over g x y) (h' : f'.Over g' x' y') :
    (f ⊞ f').Over (g ⊞ g') (x ⊞ x') (y ⊞ y') := by
  have H := (h.src.bundle_pair h'.src).over_diag (h.tgt.bundle_pair h'.tgt)
    (x := fun b => cond b x' x) (y := fun b => cond b y' y)
    (by rintro (_|_); exact h; exact h')
  rw [Stack.pair_diag, Stack.pair_diag] at H
  · exact H
  · rintro (_|_); exact h.gr; exact h'.gr
  · rintro (_|_); exact h.arr; exact h'.arr

theorem im_le_cut (h : f.Over g x y) : y.im ≤ g.cut x.im := by
  rw [← Arr.map_full h.gr.src, ← h.src.cut_full]
  exact h.map_cut_le (Arr.map_full h.arr.src).le

theorem cut_le_ker (h : f.Over g x y) : f.cut x.ker ≤ y.ker := by
  apply (Arr.map_eq_bot_iff (h.gr.src ▸ f.cut_le _)).mp
  exact bot_unique ((h.map_cut_le x.map_ker.le).trans h.tgt.cut_bot.le)

theorem cut_graph (h : f.Over g x y) : (f ⊞ g).cut x.graph = y.graph := by
  apply le_antisymm
  · rw [x.graph_eq_ker, y.graph_eq_ker, h.arr.tgt, h.gr.tgt]
    exact (h.copair h.tgt.over_id.neg).cut_le_ker
  · rw [Arr.graph, Arr.graph, h.arr.src, h.gr.src]
    exact (h.src.over_id.pair h).im_le_cut

end Over

variable {ι κ : Type*} [Finite ι] [Finite κ] {a b : C.Stack ι}

theorem Bundle.plus {a' b' : C.Stack κ}
    {m : ι → C.Fil γ} {n : κ → C.Fil γ} (h : Bundle m f a b) (h' : Bundle n g a' b') :
    Bundle (Sum.elim m n) (f ⊞ g) (a.plus a') (b.plus b') where
  total := h.total.plus h'.total
  valid
    | .inl i => h.valid i
    | .inr j => h'.valid j
  base := by simp [h.base, h'.base]
  gr := by simp [h.gr, h'.gr]
  base_part
    | .inl i => h.base_part i
    | .inr j => h'.base_part j
  gr_part
    | .inl i => h.gr_part i
    | .inr j => h'.gr_part j
  inc := by
    rw [Stack.plus_inc, Stack.plus_inc, h.base, h'.base, h.gr, h'.gr]
    rintro (i|j)
    · exact (h.total.over_inl h'.total).comp (h.inc i)
    · exact (h.total.over_inr h'.total).comp (h'.inc j)
  pr := by
    rw [Stack.plus_pr, Stack.plus_pr, h.base, h'.base, h.gr, h'.gr]
    rintro (i|j)
    · exact (h.pr i).comp (h.total.over_fst h'.total)
    · exact (h'.pr j).comp (h.total.over_snd h'.total)

theorem Amp.plus {a' b' : C.Stack κ} (h : Amp f g a b) (h' : Amp f g' a' b') :
    Amp f (g ⊞ g') (a.plus a') (b.plus b') := by
  refine ⟨?_, h.src⟩
  simpa using h.toBundle.plus h'.toBundle

theorem Bundle.pointPlus {a' b' : C.Stack ι}
    {m n : ι → C.Fil γ} (h : Bundle m f a b) (h' : Bundle n g a' b') :
    Bundle (fun i => m i ⊞ n i) (f ⊞ g) (a.pointPlus a') (b.pointPlus b') where
  total := h.total.plus h'.total
  valid i := (h.valid i).plus (h'.valid i)
  base := by simp [h.base, h'.base]
  gr := by simp [h.gr, h'.gr]
  base_part i := by simp [h.base_part, h'.base_part]
  gr_part i := by simp [h.gr_part, h'.gr_part]
  inc i := by
    rw [Stack.pointPlus_inc, Stack.pointPlus_inc]
    exact (h.inc i).plus (h'.inc i)
  pr i := by
    rw [Stack.pointPlus_pr, Stack.pointPlus_pr]
    exact (h.pr i).plus (h'.pr i)

theorem Amp.pointPlus {a' b' : C.Stack ι} (h : Amp f g a b) (h' : Amp f' g' a' b') :
    Amp (f ⊞ f') (g ⊞ g') (a.pointPlus a') (b.pointPlus b') :=
  ⟨h.toBundle.pointPlus h'.toBundle, h.src.plus h'.src⟩

end OAI.NumberTheory.BSD.RADCOM.Sheet.Fil
