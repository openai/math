module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Weave.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Wt

/-!
# Weaves: basic identities and grouping
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
open Arr Ob Finset
open scoped Classical
variable {C : Sheet} {ι κ : Type*}

variable {S T U : C.Weave ι}

section
variable [C.Tensor]

attribute [wt] Good.unit_iso Good.mul_iso

namespace Good

@[wt] theorem src_unit (h : S.Good) : S.unit.src = 1 := h.unit_on.src
@[wt] theorem tgt_unit (h : S.Good) : S.unit.tgt = S.obj ∅ := h.unit_on.tgt

@[wt] theorem src_mul (h : S.Good) (s t) :
    (S.mul s t).src = S.obj s * S.obj t := (h.mul_on s t).src

@[wt] theorem tgt_mul (h : S.Good) [DecidableEq ι] (s t) :
    (S.mul s t).tgt = S.obj (s ∪ t) := (h.mul_on s t).tgt

theorem mul_unit (h : S.Good) (s) :
    S.mul s ∅ ⊚ (S.obj s).id * S.unit = (S.obj s).id := by
  have hi : (S.obj s).id :ₒ S.obj s ⟶ S.obj s := by wt
  rwₒ [← h.comm (disjoint_empty_right s), comp_assoc, swap_nat_on hi h.unit_on,
     swap_one_right, comp_id, h.unit_mul]

end Good

theorem Good.hom_id (h : S.Good) : S.Hom S fun s => (S.obj s).id where
  typed _ := by wt
  unit := by rwₒ [id_comp]
  mul _ := by rwₒ [id_comp, ← id_mul, comp_id]

namespace Hom
variable {F G : Finset ι → C.Arr}

theorem src (h : S.Hom T F) (s) : (F s).src = S.obj s := (h.typed s).src
theorem tgt (h : S.Hom T F) (s) : (F s).tgt = T.obj s := (h.typed s).tgt

theorem comp (g : T.Hom U G) (f : S.Hom T F) :
    S.Hom U (fun s => G s ⊚ F s) where
  typed s := by have := g.typed s; have := f.typed s; wt
  unit := by rw [comp_assoc, f.unit, g.unit]
  mul d := by
    have := g.typed
    have := f.typed
    rwₒ [comp_assoc, f.mul d, ← comp_assoc, g.mul d, comp_assoc, comp_mul_comp]

theorem inv (f : S.Hom T F) (hs : S.Good) (ht : T.Good) (h : ∀ s, (F s).Iso) :
    T.Hom S (fun s => (F s).inv) where
  typed s := by have := f.typed s; wt
  unit := by
    have := f.typed
    rwₒ [← f.unit, ← comp_assoc, (h _).inv_comp, id_comp]
  mul {inst s t} d := by
    have := f.typed
    apply (h (s ∪ t)).mono.cancel (by wt) (by wt)
    rwₒ [← comp_assoc, (h _).comp_inv, id_comp, ← comp_assoc, f.mul d, comp_assoc,
      ← Iso.inv_mul, Iso.comp_inv, comp_id]

theorem empty (f : S.Hom T F) (hs : S.Good) :
    F ∅ = T.unit ⊚ S.unit.inv := by
  have := f.typed
  rwₒ [← f.unit, comp_assoc, Iso.comp_inv, comp_id]

theorem union (f : S.Hom T F) (hs : S.Good)
    [DecidableEq ι] {s t} (d : Disjoint s t) :
    F (s ∪ t) = T.mul s t ⊚ F s * F t ⊚ (S.mul s t).inv := by
  have := f.typed
  rwₒ [← comp_assoc, ← f.mul d, comp_assoc, Iso.comp_inv, comp_id]

/-- Property of a Hom on a given set, proved by induction. -/
theorem induct (f : S.Hom T F) (hs : S.Good)
    [DecidableEq ι] {s : Finset ι} (P : Finset ι → C.Arr → Prop)
    (single : ∀ i ∈ s, P {i} (F {i}))
    (empty : P ∅ (T.unit ⊚ S.unit.inv))
    (union : ∀ a b, Disjoint a b → a ⊆ s → b ⊆ s → P a (F a) → P b (F b) →
      P (a ∪ b) (T.mul a b ⊚ F a * F b ⊚ (S.mul a b).inv)) :
    P s (F s) := by
  suffices ∀ t ⊆ s, P t (F t) from this s Subset.rfl
  intro t h
  induction t using Finset.induction_on with
  | empty => rwa [f.empty hs]
  | @insert i t hi ih =>
    rw [← singleton_union, f.union hs (disjoint_singleton_left.mpr hi)]
    obtain ⟨hsingle, hsub⟩ := insert_subset_iff.mp h
    exact union _ _ (disjoint_singleton_left.mpr hi) (singleton_subset_iff.mpr hsingle)
      hsub (single i hsingle) (ih hsub)

theorem eq (f : S.Hom T F) (g : S.Hom T G) (hs : S.Good)
    {s : Finset ι} (h : ∀ i ∈ s, F {i} = G {i}) :
    F s = G s :=
  f.induct hs (fun t x => x = G t) h (g.empty hs).symm
    fun a b d _ _ ha hb => by rw [ha, hb,← g.union hs d]

theorem iso (f : S.Hom T F) (hs : S.Good) (ht : T.Good)
    {s : Finset ι} (h : ∀ i ∈ s, (F {i}).Iso) :
    (F s).Iso := by
  have := f.typed
  apply f.induct hs (fun _ x => x.Iso) h
  · wt
  intro a b d _ _ ha hb
  wt

end Hom
end

section Group
open scoped Function

theorem group_obj [DecidableEq ι] (S : C.Weave ι) (p : κ → Finset ι) (s : Finset κ) :
    (S.group p).obj s = S.obj (s.biUnion p) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) ‹DecidableEq ι›
  rfl

theorem group_mul [DecidableEq ι] (S : C.Weave ι) (p : κ → Finset ι) (s t : Finset κ) :
    (S.group p).mul s t = S.mul (s.biUnion p) (t.biUnion p) := by
  cases Subsingleton.elim (Classical.typeDecidableEq ι) ‹DecidableEq ι›
  rfl

theorem group_unit (S : C.Weave ι) (p : κ → Finset ι) :
    (S.group p).unit = S.unit := rfl

@[simp] theorem group_obj_singleton (S : C.Weave ι) (p : κ → Finset ι) (i : κ) :
    (S.group p).obj {i} = S.obj (p i) := by rw [group_obj, singleton_biUnion]

@[simp] theorem group_singletons (S : C.Weave ι) :
    S.group (fun i => {i}) = S := by
  ext <;> simp [group_unit, group_obj, group_mul]

theorem group_group {τ : Type*} [DecidableEq ι] (S : C.Weave ι)
    (p : κ → Finset ι) (q : τ → Finset κ) :
    (S.group p).group q = S.group (fun i => (q i).biUnion p) := by
  ext <;> simp [group_unit, group_obj, group_mul, biUnion_biUnion]

private theorem disj [DecidableEq ι] {p : κ → Finset ι} (hp : Pairwise (Disjoint on p))
    {s t : Finset κ} (d : Disjoint s t) :
    Disjoint (s.biUnion p) (t.biUnion p) := by
  rw [disjoint_left]
  intro i h k
  obtain ⟨a, ha, hia⟩ := mem_biUnion.mp h
  obtain ⟨b, hb, hib⟩ := mem_biUnion.mp k
  have hab : a ≠ b := by rintro rfl; exact disjoint_left.mp d ha hb
  exact disjoint_left.mp (hp hab) hia hib

variable [C.Tensor] {p : κ → Finset ι}

theorem Good.group (h : S.Good) (hp : Pairwise (Disjoint on p)) :
    (S.group p).Good where
  unit_on := by rw [group_unit, group_obj, biUnion_empty]; exact h.unit_on
  mul_on s t := by
    simp only [group_mul, group_obj, union_biUnion]
    exact h.mul_on _ _
  unit_iso := h.unit_iso
  mul_iso d := by rw [group_mul]; exact h.mul_iso (disj hp d)
  comm d := by simp only [group_obj, group_mul]; exact h.comm (disj hp d)
  unit_mul s := by rw [group_mul, group_unit, group_obj, biUnion_empty, h.unit_mul]
  assoc d e f := by
    simp only [group_obj, group_mul, union_biUnion]
    exact h.assoc (disj hp d) (disj hp e) (disj hp f)

theorem Hom.group {F : Finset ι → C.Arr} (h : S.Hom T F)
    (hp : Pairwise (Disjoint on p)) [DecidableEq ι] :
    (S.group p).Hom (T.group p) (fun s => F (s.biUnion p)) where
  typed _ := by rw [group_obj, group_obj]; exact h.typed _
  unit := by rw [group_unit, group_unit, biUnion_empty]; exact h.unit
  mul d := by rw [group_mul, group_mul, union_biUnion]; exact h.mul (disj hp d)

theorem IsRect.group [C.Rectangle] {G : Finset ι → C.Cut}
    (h : S.IsRect G) (hp : Pairwise (Disjoint on p)) [DecidableEq ι] :
    (S.group p).IsRect (fun s => G (s.biUnion p)) where
  le _ := by rw [group_obj]; exact h.le _
  empty := by rw [group_obj, biUnion_empty]; exact h.empty
  mul d := by rw [group_mul, union_biUnion]; exact h.mul (disj hp d)

end Group
end OAI.NumberTheory.BSD.RADCOM.Sheet.Weave
