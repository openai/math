module
public import OAI.NumberTheory.BSD.RADCOM.Hub.Alias.Edge
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Exact

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias

open Ob Arr Filter

-- Keep uniform hypotheses.
set_option linter.unusedSectionVars false

variable {C D : Sheet} [C.Ab] [C.Tensor] [C.Tag] [D.Ab] [D.Tensor] [D.Tag]
  [C.StrictZero] [D.StrictZero] [C.Biexact]
variable {I : Type 1} (l : Filter I) (F : I → C.Map D) (H : C.Map D)
  [∀ i, (F i).Total] [∀ i, (F i).PP] [∀ i, (F i).Sym]
  [H.Total] [H.PP] [H.Sym] [H.Strict]

structure Basis where
  Base : C.Ob → Links F → Prop
  pass {X x} : Base X x → Pass l H X x
  one : Base 1 (fun _ => 1)
  plus {X Y x y} : Base X x → Base Y y → Base (X ⊞ Y) (fun i => x i ⊞ y i)
  mul {X Y x y} : Base X x → Base Y y → Base (X * Y) (fun i => x i * y i)
  spans (X) : ∃ Y y K j p, Base Y y ∧ (j :ₒ K ⟶ Y) ∧ j.Mono ∧ (p :ₒ K ⟶ X) ∧ p.Epi

namespace Basis
variable {l F H} (B : Basis l F H)

def Supported (X : C.Ob) (x : Links F) : Prop :=
  ∃ Y y K k j p, B.Base Y y ∧ Edge l H K k Y y j ∧ j.Mono ∧ Edge l H K k X x p ∧ p.Epi

theorem exists_supported (X : C.Ob) : ∃ x, B.Supported X x := by
  obtain ⟨_, _, _, _, _, y, j, m, p, e⟩ := B.spans X
  obtain ⟨_, k⟩ := (B.pass y).exists_left j m
  obtain ⟨_, h⟩ := (k.pass_left m (B.pass y)).exists_right p e
  exact ⟨_, _, _, _, _, _, _, y, k, m, h, e⟩

variable {X Y : C.Ob} {x y : Links F}

theorem supported (a : B.Base X x) : B.Supported X x := by
  have j := Edge.refl (B.pass a).toRow
  exact ⟨_, _, _, _, _, _, a, j, by wt, j, by wt⟩

namespace Supported
variable {B}

theorem congr (a : B.Supported X x) (s : ∀ i, (y i).src = X)
    (e : ∀ᶠ i in l, x i = y i) : B.Supported X y := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, k⟩ := a
  exact ⟨_, _, _, _, _, _, h, j, m, p.congr_right s e, k⟩

theorem pass (a : B.Supported X x) : Pass l H X x := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, k⟩ := a
  exact p.pass_right k (j.pass_left m (B.pass h))

theorem plus (a : B.Supported X x) (b : B.Supported Y y) :
    B.Supported (X ⊞ Y) (fun i => x i ⊞ y i) := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, e⟩ := a
  obtain ⟨_, _, _, _, _, _, h', j', m', p', e'⟩ := b
  exact ⟨_, _, _, _, _, _, B.plus h h', j.plus j', m.plus m', p.plus p', e.plus e'⟩

theorem mul (a : B.Supported X x) (b : B.Supported Y y) :
    B.Supported (X * Y) (fun i => x i * y i) := by
  obtain ⟨_, _, _, _, _, _, h, j, m, p, e⟩ := a
  obtain ⟨_, _, _, _, _, _, h', j', m', p', e'⟩ := b
  exact ⟨_, _, _, _, _, _, B.mul h h', j.mul j', m.mul m', p.mul p', e.mul e'⟩

theorem arr (a : B.Supported X x) (b : B.Supported Y y) {f : C.Arr}
    (h : f :ₒ X ⟶ Y) : ∀ᶠ i in l, (x i).arr (y i) f = H.arr f :=
  (edge_of_pass_plus a.pass.toRow b.pass.toRow (a.plus b).pass h).arr

theorem unique (a : B.Supported X x) (b : B.Supported X y) :
    ∀ᶠ i in l, x i = y i := by
  filter_upwards [a.arr b (f := X.id) (by wt), a.pass.tgt] with i h t
  have := a.pass.src i; have := b.pass.src i
  apply Link.eq_of_cmp (by wt)
  rwₒ [Link.arr_id_cmp, Map.arr_id] at h
  rwa [t]

theorem zero (B : Basis l F H) : B.Supported 0 (fun _ => 0) := by
  obtain ⟨x,a⟩ := B.exists_supported 0
  exact a.congr (fun i => by wt)
    (Eventually.of_forall fun i => Link.eq_zero_of_src (a.pass.src i))

theorem sub_of (a : B.Supported X x) {U : C.Cut} (u : U ≤ X.full) :
    B.Supported (X.sub U) (fun i => (x i).sub U) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.sub U)
  apply b.congr
  · intro i; rwₒ [Link.src_sub, a.pass.src]
  filter_upwards [b.arr a (f := X.incl U) (by wt), a.pass.tgt, a.pass.cut u] with i h t c
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_sub (by wt)
  rwₒ [s, h, t, c, Map.arr_incl]

theorem sub (a : B.Supported X x) (U : C.Cut) :
    B.Supported (X.sub U) (fun i => (x i).sub U) := by
  have e : (fun i => (x i).sub (U ⊓ X.full)) = fun i => (x i).sub U := by
    funext i
    rw [← a.pass.src i, Link.sub_inf]
  rw [← e, ← X.sub_inf U]
  exact a.sub_of inf_le_right

theorem quot_of (a : B.Supported X x) {U : C.Cut} (u : U ≤ X.full) :
    B.Supported (X.quot U) (fun i => (x i).quot U) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.quot U)
  apply b.congr
  · intro i; rwₒ [Link.src_quot, a.pass.src]
  filter_upwards [a.arr b (f := X.proj U) (by wt), a.pass.tgt, a.pass.cut u] with i h t c
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_quot (by wt)
  rwₒ [s, h, t, c, Map.arr_proj]

theorem quot (a : B.Supported X x) (U : C.Cut) :
    B.Supported (X.quot U) (fun i => (x i).quot U) := by
  have e : (fun i => (x i).quot (U ⊓ X.full)) = fun i => (x i).quot U := by
    funext i
    rw [← a.pass.src i, Link.quot_inf]
  rw [← e, ← X.quot_inf U]
  exact a.quot_of inf_le_right

theorem tag (a : B.Supported X x) (r : ℝ) :
    B.Supported (X.tag r) (fun i => (x i).tag r) := by
  obtain ⟨y,b⟩ := B.exists_supported (X.tag r)
  apply b.congr
  · intro i; rwₒ [Link.src_tag, a.pass.src]
  filter_upwards [a.arr b (f := X.enter r) (by wt), a.pass.tgt] with i h t
  have s := a.pass.src i; have := b.pass.src i
  apply Link.eq_tag (by wt)
  rwₒ [s, h, t, Map.arr_enter]

end Supported

theorem closed :
    Shape.FamilyClosed (fun i => (F i).linkShape) B.Supported where
  obj a := a.pass.src
  zero := Supported.zero B
  one := B.supported B.one
  plus := Supported.plus
  mul := Supported.mul
  tag := Supported.tag
  sub := Supported.sub
  quot := Supported.quot

variable [C.FreeShape]
theorem exists_section :
    ∃ s : ∀ i, (F i).Section, (∀ i, (s i).IsStrict) ∧
      ∀ X, B.Supported X (fun i => (s i).l X) := by
  obtain ⟨t, h, p⟩ := B.closed.exists_sections B.exists_supported
  exact ⟨_, fun i => (F i).isStrict_of_shape (h i), p⟩

end Basis

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.Alias
