module
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Restrict
public import OAI.NumberTheory.BSD.RADCOM.C05.Grid.Cat.Arrows
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.BlockDiag
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Mat

/-!
# Stacks of grids

`Stacked`: W decomposes pointwise into parts Z, with block diagonal edges.
Use `stack_stacked s h` for `Grid.stack`. Then access theorems
`.typed`, `.block`, `.inc`, `.pr`, `.mat`, `.diag`, ...
Also covers e.g. tensoring a grid with a coefficient stack.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05
open Sheet
open scoped Classical

variable {T : Tower} {C : Sheet} {D : GridDom}
  {W V : Grid T C} {f g : Face → HMat ℕ → C.Arr}
  {F G : Face} {A B : HMat ℕ} {e : Grid.Edge T} {p : Wall ℤ}

namespace Grid

variable {ι κ : Type*} [Finite ι] [Finite κ]
  {Z : ι → Grid T C} {S : Face → HMat ℕ → C.Stack ι}

/-- Pointwise stack decomposition. Part and total equalities required everywhere,
commuting squares required only in-domain. -/
structure Stacked (W : Grid T C) (D : GridDom) (Z : ι → Grid T C)
    (S : Face → HMat ℕ → C.Stack ι) : Prop where
  part (F : Face) (A : HMat ℕ) (i) : (S F A).part i = (Z i).X F A
  total (F : Face) (A : HMat ℕ) : (S F A).total = W.X F A
  block {e : Edge T} : D.Active e →
    (S e.srcF e.srcA).BlockDiag (S e.tgtF e.tgtA) (fun i => (Z i).arrow e) (W.arrow e)

theorem stackAt_part (s : C.StackShape ι) (Z : ι → Grid T C) (F A i) :
    (stackAt s Z F A).part i = (Z i).X F A := rfl

theorem stack_stacked (s : C.StackShape ι) (h : ∀ i, (Z i).Typed D) :
    (stack s Z).Stacked D Z (stackAt s Z) where
  part _ _ _ := rfl
  total _ _ := rfl
  block he := by
    refine ⟨fun i => h i he, ?_⟩
    simp only [stack_arrow, Sheet.StackShape.block,
      fun i => (h i he).src, fun i => (h i he).tgt]
    rfl

theorem stack_freeze (s : C.StackShape ι) (Z : ι → Grid T C) (F A) :
    (stack s Z).freeze F A = stack s (fun i => (Z i).freeze F A) := rfl

theorem stack_shift (s : C.StackShape ι) (Z : ι → Grid T C) (A) :
    (stack s Z).shift A = stack s (fun i => (Z i).shift A) := rfl

namespace Stacked

variable (h : W.Stacked D Z S)
include h

theorem typed : W.Typed D := by
  intro e he
  rw [← h.total, ← h.total]
  exact (h.block he).on

theorem part_typed (i) : (Z i).Typed D := by
  intro e he
  rw [← h.part, ← h.part]
  exact (h.block he).part i

theorem d (n : D.Node F) (a : D.Valid A) (s : D.Step p) :
    (S F A).BlockDiag (S F (A + p.wt)) (fun i => (Z i).d F p A) (W.d F p A) :=
  h.block (.wall n a s)

theorem mark {t} (n : D.Node F) (a : D.Valid A) (b : D.Allows B) (ht : t ∈ T.H B) :
    (S F A).BlockDiag (S F (A + B)) (fun i => (Z i).mark F B A t) (W.mark F B A t) :=
  h.block (.mark n a b ht)

theorem res (n : D.Node F) (m : D.Node G) (r : G.Refines F) (a : D.Valid A) :
    (S F A).BlockDiag (S G A) (fun i => (Z i).res F G A) (W.res F G A) :=
  h.block (.res n m r a)

theorem restrict {E : GridDom} (le : E ≤ D) : W.Stacked E Z S where
  part := h.part
  total := h.total
  block he := h.block (le.active he)

theorem freeze {E : GridDom} (r : E.Freeze F A D) :
    (W.freeze F A).Stacked E (fun i => (Z i).freeze F A) (fun G B => S (F ∪ G) (A + B)) where
  part _ _ _ := h.part ..
  total _ _ := h.total ..
  block he := by simpa [freeze_arrow] using h.block (he.freeze r)

theorem inc (i) : (Z i).Hom D W (fun F A => (S F A).inc i) where
  on _ _ := by rw [← h.part, ← h.total]; wt
  comm he := ((h.block he).inc i).symm

theorem pr (i) : W.Hom D (Z i) (fun F A => (S F A).pr i) where
  on _ _ := by rw [← h.part, ← h.total]; wt
  comm he := (h.block he).pr i

theorem mat {Z' : κ → Grid T C} {S'} (h' : V.Stacked D Z' S')
    {φ : κ → ι → Face → HMat ℕ → C.Arr}
    (k : ∀ j i, (Z i).Hom D (Z' j) (φ j i)) :
    W.Hom D V (fun F A => (S F A).mat (S' F A) (fun j i => φ j i F A)) where
  on _ _ := by rw [← h.total, ← h'.total]; wt
  comm he := by
    rw [(h.block he).diag, (h'.block he).diag,
      Stack.mat_diag _ _ _ _ (h.block he).part, Stack.diag_mat _ _ _ (h'.block he).part]
    exact congrArg _ (funext fun j => funext fun i => (k j i).comm he)

variable {u : ι → Face → HMat ℕ → C.Arr}

theorem lift (v : V.Typed D) (k : ∀ i, V.Hom D (Z i) (u i)) :
    V.Hom D W (fun F A => (S F A).lift (V.X F A) (fun i => u i F A)) where
  on _ _ := by rw [← h.total]; wt
  comm he := by
    rw [(h.block he).diag, Stack.lift_comp _ (v he), Stack.diag_lift _ _ (h.block he).part]
    exact congrArg _ (funext fun i => (k i).comm he)

theorem desc (v : V.Typed D) (k : ∀ i, (Z i).Hom D V (u i)) :
    W.Hom D V (fun F A => (S F A).desc (V.X F A) (fun i => u i F A)) where
  on _ _ := by rw [← h.total]; wt
  comm he := by
    rw [(h.block he).diag, Stack.desc_diag _ _ _ _ (h.block he).part, Stack.comp_desc _ (v he)]
    exact congrArg _ (funext fun i => (k i).comm he)

variable {Z' : ι → Grid T C} {S' : Face → HMat ℕ → C.Stack ι}

theorem diag (h' : V.Stacked D Z' S') (k : ∀ i, (Z i).Hom D (Z' i) (u i)) :
    W.Hom D V (fun F A => (S F A).diag (S' F A) (fun i => u i F A)) where
  on _ _ := by rw [← h.total, ← h'.total]; wt
  comm he := by
    rw [(h.block he).diag, (h'.block he).diag,
      Stack.diag_comp_diag _ _ _ (h.block he).part, Stack.diag_comp_diag]
    · exact congrArg _ (funext fun i => (k i).comm he)
    · intro i
      rw [h.part, h'.part]
      exact (k i).src he

theorem diag_iso (h' : V.Stacked D Z' S') (k : ∀ i, (Z i).Iso D (Z' i) (u i)) :
    W.Iso D V (fun F A => (S F A).diag (S' F A) (fun i => u i F A)) where
  toHom := h.diag h' (fun i => (k i).toHom)
  iso n a := by
    rw [Stack.iso_diag_iff]
    · exact fun i => (k i).iso n a
    · intro i
      rw [h.part, h'.part]
      exact (k i).on n a

theorem compare (h' : V.Stacked D Z S') : W.Iso D V (fun F A => (S F A).compare (S' F A)) := by
  simp only [Stack.compare, h.part]
  exact h.diag_iso h' (fun i => .refl (h.part_typed i))

theorem box {P : ι → Face → HMat ℕ → C.Cut} (hp : ∀ i, (Z i).Stable D (P i)) :
    W.Stable D (fun F A => (S F A).box (fun i => P i F A)) where
  le _ _ := by rw [← h.total]; exact Stack.box_le_full ..
  map he := by
    rw [(h.block he).map]
    exact Stack.box_mono _ fun i => (hp i).map he

theorem cuts (d : D.Closed) (hz : ∀ i, (Z i).Cuts D) : W.Cuts D := by
  intro F A p n m a hp hi
  have hd := h.d n (d.wall.back a hp) hp
  rw [sub_add_cancel] at hd
  exact ⟨hd.mono fun i => (hz i n m a hp hi).1,
    hd.exact (h.res n m (Face.refines_insert ..) a) fun i => (hz i n m a hp hi).2⟩

end Stacked

theorem Cuts.stack (s : C.StackShape ι) (d : D.Closed) (h : ∀ i, (Z i).Typed D)
    (hc : ∀ i, (Z i).Cuts D) : (stack s Z).Cuts D :=
  (stack_stacked s h).cuts d hc

theorem Typed.stack (s : C.StackShape ι) (h : ∀ i, (Z i).Typed D) : (stack s Z).Typed D :=
  (stack_stacked s h).typed

/-! ## Stacks under tensor -/

variable [C.Tensor]

theorem Stacked.tensorLeft (h : W.Stacked D Z S) (X : C.Ob) :
    (W.tensorLeft X).Stacked D (fun i => (Z i).tensorLeft X)
      (fun F A => (S F A).tensorLeft X) where
  part _ _ _ := by rw [Stack.tensorLeft_part, h.part, tensorLeft_X]
  total _ _ := by rw [Stack.tensorLeft_total, h.total, tensorLeft_X]
  block he := by
    simp only [tensorLeft_arrow]
    exact (h.block he).tensorLeft_id _

theorem Typed.tensorLeft_stacked (w : W.Typed D) (s : C.Stack ι) :
    (W.tensorLeft s.total).Stacked D (fun i => W.tensorLeft (s.part i))
      (fun F A => s.tensorRight (W.X F A)) where
  part _ _ _ := rfl
  total _ _ := rfl
  block he := by
    simp only [tensorLeft_arrow]
    exact (Stack.BlockDiag.id s).tensorRight (w he)

theorem Stacked.tensorRight (h : W.Stacked D Z S) (X : C.Ob) :
    (W.tensorRight X).Stacked D (fun i => (Z i).tensorRight X)
      (fun F A => (S F A).tensorRight X) where
  part _ _ _ := by rw [Stack.tensorRight_part, h.part, tensorRight_X]
  total _ _ := by rw [Stack.tensorRight_total, h.total, tensorRight_X]
  block he := by
    simp only [tensorRight_arrow]
    exact (h.block he).tensorRight_id _

theorem Typed.tensorRight_stacked (w : W.Typed D) (s : C.Stack ι) :
    (W.tensorRight s.total).Stacked D (fun i => W.tensorRight (s.part i))
      (fun F A => s.tensorLeft (W.X F A)) where
  part _ _ _ := rfl
  total _ _ := rfl
  block he := by
    simp only [tensorRight_arrow]
    exact (Stack.BlockDiag.id s).tensorLeft (w he)

end Grid
end OAI.NumberTheory.BSD.RADCOM.C05
