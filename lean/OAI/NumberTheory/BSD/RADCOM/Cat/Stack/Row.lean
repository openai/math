module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.ColsLength
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Functors
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.MapTotal
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Sigma
import OAI.NumberTheory.BSD.RADCOM.Cat.Stack.Plus
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Total

/-!
# The property that arrows exhibit direct sum

For a finite family of arrows with common source and target.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet

open OAI.NumberTheory.HeckeWeil.AR

variable {C D : Sheet} {ι κ : Type*}

/-- Arrows exhibit a direct sum of copies of X. -/
def StackRow [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) : Prop :=
  ∃ s : C.Stack ι, (∀ i, s.part i = X) ∧ s.total = Y ∧ ∀ i, s.inc i = f i

/-- Arrows give a monic embedding of a direct sum of copies of X. -/
def SubRow [Finite ι] (X Y : C.Ob) (f : ι → C.Arr) : Prop :=
  ∃ (s : C.Stack ι) (e : C.Arr), (∀ i, s.part i = X) ∧ (e :ₒ s.total ⟶ Y) ∧ e.Mono ∧
    ∀ i, e ⊚ s.inc i = f i

variable {X Y Z : C.Ob} {f : ι → C.Arr}

namespace StackRow

theorem unique (ι : Type*) [Unique ι] (X : C.Ob) : StackRow X X (fun _ : ι => X.id) :=
  ⟨Stack.unique ι X, fun _ => rfl, rfl, fun _ => rfl⟩

theorem pair (g : Bool → C.Arr) (hg : ∀ i, g i :ₒ X ⟶ Y)
    (hi : ((g false).copair (g true)).Iso) :
    StackRow X Y g := by
  have h0 := hg false
  have h1 := hg true
  have h : (g false).copair (g true) :ₒ (Stack.pair X X).total ⟶ Y := by
    rw [Stack.pair_total]
    wt
  refine ⟨(Stack.pair X X).push _ _ h hi, fun _ => by simp, rfl, ?_⟩
  rintro (_|_)
  · exact Arr.copair_inl (by wt) (by wt)
  · exact Arr.copair_inr (by wt) (by wt) (by wt)

variable [Finite ι] [Finite κ] (h : StackRow X Y f)
include h

theorem on (i : ι) : f i :ₒ X ⟶ Y := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  rw [← hf]
  simpa only [hs] using s.inc_on i

theorem desc {g : ι → C.Arr} (hg : ∀ i, g i :ₒ X ⟶ Z) :
    ∃ a : C.Arr, (a :ₒ Y ⟶ Z) ∧ ∀ i, a ⊚ f i = g i := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  refine ⟨s.desc Z g, by wt, fun i => ?_⟩
  rw [← hf, s.desc_inc]
  simpa only [hs] using hg

theorem cancel {a b : C.Arr} (ha : a :ₒ Y ⟶ Z) (hb : b :ₒ Y ⟶ Z)
    (eq : ∀ i, a ⊚ f i = b ⊚ f i) : a = b := by
  obtain ⟨s,_,rfl,hf⟩ := h
  exact s.inc_ext ha hb (by simpa only [hf])

theorem prod {g : κ → C.Arr} (hg : StackRow Z X g) :
    StackRow Z Y (fun p : ι × κ => f p.1 ⊚ g p.2) := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  obtain ⟨t,ht,rfl,hg⟩ := hg
  exact ⟨s.prod (fun _ => t) hs, fun i => ht i.2, rfl, by simp [hf,hg]⟩

theorem reindex (e : κ ≃ ι) : StackRow X Y (fun j => f (e j)) := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  exact ⟨s.reindex e, fun j => hs (e j), rfl, fun j => hf (e j)⟩

theorem rk [C.Length] : Y.rk = Nat.card ι * X.rk := by
  obtain ⟨s,hs,rfl,_⟩ := h
  let := Fintype.ofFinite ι
  rw [s.rk_total]
  simp [hs,Nat.card_eq_fintype_card]

theorem map (F : C.Map D) [F.Total] :
    StackRow (F.ob X) (F.ob Y) (fun i => F.arr (f i)) := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  exact ⟨s.map F, by simp [hs], rfl, by simp [hf]⟩

theorem mul_left [C.Tensor] (A : C.Ob) :
    StackRow (A * X) (A * Y) (fun i => A.id * f i) :=
  h.map A.tensorLeft

theorem mul_right [C.Tensor] (A : C.Ob) :
    StackRow (X * A) (Y * A) (fun i => f i * A.id) :=
  h.map A.tensorRight

theorem comp {a : C.Arr} (ha : a :ₒ Y ⟶ Z) (hm : a.Mono) :
    SubRow X Z (fun i => a ⊚ f i) := by
  obtain ⟨s,hs,rfl,hf⟩ := h
  exact ⟨s, a, hs, ha, hm, by simp only [hf, implies_true]⟩

omit h in
theorem cols (X : C.Ob) : StackRow X (X.cols ι) (X.colsStack ι).inc :=
  ⟨X.colsStack ι, fun _ => rfl, rfl, fun _ => rfl⟩

end StackRow

namespace SubRow
variable [Finite ι] (h : SubRow X Y f)
include h

theorem on (i : ι) : f i :ₒ X ⟶ Y := by
  obtain ⟨s,a,hs,ha,_,hf⟩ := h
  rw [← hf, ← hs i]
  wt

theorem map (F : C.Map D) [F.Total] [F.MidExact] :
    SubRow (F.ob X) (F.ob Y) (fun i => F.arr (f i)) := by
  obtain ⟨s,a,hs,ha,hm,hf⟩ := h
  refine ⟨s.map F, F.arr a, by simp [hs], by wt, F.mono_arrT hm, fun i => ?_⟩
  rwₒ [Stack.map_inc, ← F.arr_compT, hf]

theorem mul_left [C.Tensor] [C.Biexact] (A : C.Ob) :
    SubRow (A * X) (A * Y) (fun i => A.id * f i) :=
  h.map A.tensorLeft

theorem mul_right [C.Tensor] [C.Biexact] (A : C.Ob) :
    SubRow (X * A) (Y * A) (fun i => f i * A.id) :=
  h.map A.tensorRight

end SubRow

/-- An arrow represented by a diagonal matrix. -/
theorem StackRow.ker_length [Fintype ι] [C.Length] {A : C.Ob} {g d : ι → C.Arr} {a : C.Arr}
    (hf : StackRow X Y f) (hg : SubRow A Z g) (hd : ∀ i, d i :ₒ X ⟶ A)
    (ha : a :ₒ Y ⟶ Z) (eq : ∀ i, a ⊚ f i = g i ⊚ d i) :
    len a.ker = ∑ i, len (d i).ker := by
  obtain ⟨s,hs,rfl,hf⟩ := hf
  obtain ⟨t,b,ht,hb,hm,hg⟩ := hg
  have hd' : ∀ i, d i :ₒ s.part i ⟶ t.part i := by simpa only [hs,ht]
  have e : a = b ⊚ s.diag t d := by
    refine s.inc_ext ha (by wt) (fun i => ?_)
    rw [Arr.comp_assoc, s.diag_inc t hd', hf, eq, ← hg, Arr.comp_assoc]
  rw [e, hm.ker_comp (by wt), s.ker_diag t hd', s.len_box]
  intro i
  have := hd' i
  wt

end OAI.NumberTheory.BSD.RADCOM.Sheet
