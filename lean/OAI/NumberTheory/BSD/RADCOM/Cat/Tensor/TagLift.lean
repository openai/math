module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Relabel
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TensorLift
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.TotalReflection
public import OAI.NumberTheory.BSD.RADCOM.Cat.SubTransfer

/-!
# Tagging on relabeled sheets

Tensor and tag lift along specified isomorphisms.
If zero-object labels are unique, can normalize (sub of full / quotient
by bottom) at the same time.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet
open Ob Arr

variable {D : Sheet} [D.Tensor]

structure TagData {ι : Type 1} [Monoid ι] (obj : ι → D.Ob) (split : ι → ι → D.Arr) where
  tag : ι → ℝ → ι
  enter : ι → ℝ → D.Arr
  enter_on (a r) : enter a r :ₒ obj a ⟶ obj (tag a r)
  enter_iso (a r) : (enter a r).Iso
  comm (a b) {r s} : r ≠ s → tag a r * tag b s = tag b s * tag a r
  swap (a b) {r s} : r ≠ s →
    (obj (tag a r)).swap (obj (tag b s)) ⊚ split (tag a r) (tag b s) = split (tag b s) (tag a r)

namespace Map

variable {C : Sheet} [C.Tensor] (F : C.Map D) [F.Total] [F.PP] [F.Sym] [F.Embeds]
variable (t : TagData F.ob F.split)

@[instance_reducible] def liftTag (t : TagData F.ob F.split) : C.Tag where
  tagged := t.tag
  enter X r := F.liftArr X (t.tag X r) (t.enter X r)
  enter_on X r := by wt
  enter_iso X r := by rw [← F.iso_arr_iffT, F.arr_liftArrT (t.enter_on X r)]; exact t.enter_iso X r
  apart X Y {r s} h := by
    have c := t.comm X Y h
    unfold Apart
    apply (F.arr_injT (by wt)).mp
    have hi : (F.split (t.tag Y s) (t.tag X r)).Iso := by wt
    apply hi.mono.cancel (by wt) (by wt)
    rwₒ [← F.split_swap, t.swap X Y h, F.arr_idT, comp_id]

theorem liftTag_enter (X r) : let := F.liftTag t; F.arr (X.enter r) = t.enter X r :=
  F.arr_liftArrT (t.enter_on X r)

end Map

theorem exists_tagged_of_labels [D.Ab]
    {ι : Type 1} [Monoid ι] (obj : ι → D.Ob)
    (s : Map.Splits (fun _ => True) obj)
    (t : TagData obj s.split)
    (ess : ∀ X : D.Ob, ∃ i f, (f :ₒ obj i ⟶ X) ∧ f.Iso)
    (z : ι) (hz : (obj z).full = ⊥) :
    ∃ (C : Sheet) (_ : C.Ab) (_ : C.Tensor) (_ : C.Tag)
      (F : C.Map D) (_ : F.Total) (_ : F.PP) (_ : F.Sym) (_ : F.IsEquiv),
      (∀ i, (obj i).full = ⊥ → i = z) → C.StrictZero := by
  choose idx f hf using ess
  let r : D.Relabel ι := {
    ob := obj, zero := z, full_zero := hz
    plus i j := idx (obj i ⊞ obj j)
    split i j := f (obj i ⊞ obj j)
    on_split _ _ := (hf _).1
    iso_split _ _ := (hf _).2
  }
  have he : r.F.IsEquiv := r.isEquiv (fun X => ⟨_, _, hf X⟩)
  obtain ⟨d,hd⟩ := r.F.exists_normal_subData
  obtain ⟨q,hq⟩ := r.F.exists_normal_quotData
  let : r.sheet.Ab := { toReg := d.reg, toCoker := q.coker }
  let : Monoid r.sheet.Ob := inferInstanceAs (Monoid ι)
  let S : Map.Splits r.F.Dom r.F.ob := s
  let := S.liftTensor
  let := S.liftSym

  refine ⟨r.sheet, inferInstance, inferInstance, r.F.liftTag t, r.F,
    inferInstance, inferInstance, inferInstance, he, fun h => ?_⟩
  refine ⟨fun X hX => h X ?_, fun X => d.incl_full X (hd X).1 (hd X).2,
    fun X => q.proj_bot X (hq X).1 (hq X).2⟩
  change (r.F.ob X).full = ⊥
  rw [← r.F.cut_fullT, hX, r.F.cut_bot]

end OAI.NumberTheory.BSD.RADCOM.Sheet
