module
public import OAI.NumberTheory.BSD.RADCOM.C11.World.Letter
public import OAI.NumberTheory.BSD.RADCOM.Cat.End
import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.ConjEndAlg
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenSheet
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Univ

/-!
# Word endomorphism calculus

* `diag`: tensor heterogeneous operators (one per position).
* `slot`: insert at one position.
* Algebra maps `slotAlg`, `renameAlg`, `leftAlg`, `rightAlg` (block insertions).
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.WordEnd
open Sheet
variable {C : Sheet} [C.Tensor] {W : C.Ob}
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

def diag : (I → W.End) →* (W.word I).End where
  toFun a := ⟨Finset.univ.ten (fun i => (a i).arr), Arr.ten_on (fun i _ => (a i).on)⟩
  map_one' := Ob.Hom.ext (Ob.id_ten _ _).symm
  map_mul' a b := Ob.Hom.ext (Arr.ten_comp_ten
    (fun i _ => ((b i).on.tgt).trans (a i).on.src.symm)).symm

theorem arr_diag (a : I → W.End) :
    (diag a).arr = Finset.univ.ten (fun i => (a i).arr) := by rfl

theorem rename_diag (e : I ≃ J) (a : J → W.End) :
    W.wordRename e ⊚ (diag a).arr = (diag (a ∘ e)).arr ⊚ W.wordRename e :=
  Ob.reTen_nat_on e fun j => (a j).on

theorem split_diag (e : I ⊕ J ≃ K) (a : K → W.End) :
    W.wordSplit e ⊚ (diag a).arr =
      ((diag (a ∘ e ∘ Sum.inl)).arr * (diag (a ∘ e ∘ Sum.inr)).arr) ⊚ W.wordSplit e :=
  Ob.splitTen_nat_on e fun k => (a k).on

theorem diag_unique [Subsingleton I] (a : I → W.End) (i) :
    (diag a).arr = (a i).arr :=
  Finset.ten_univ_unique _ i

def diagUnit (u : I → W.Endˣ) : (W.word I).Endˣ :=
  Units.map diag ⟨fun i => u i, fun i => ↑((u i)⁻¹),
    funext fun i => (u i).mul_inv, funext fun i => (u i).inv_mul⟩

theorem val_diagUnit (u : I → W.Endˣ) :
    (diagUnit u).val = diag (fun i => u i) := by rfl

section Slot
variable [DecidableEq I]

def slot (i : I) (a : W.End) : (W.word I).End :=
  diag (Pi.mulSingle i a)

theorem slot_eq (i : I) (a : W.End) :
    slot i a = diag (Pi.mulSingle i a) := by rfl

theorem slot_unique [Subsingleton I] (i : I) (a : W.End) :
    (slot i a).arr = a.arr := by
  rw [slot, diag_unique _ i, Pi.mulSingle_eq_same]

theorem slot_commute_of_ne {i j : I} (h : i ≠ j) (a b : W.End) :
    Commute (slot i a) (slot j b) := by
  refine Commute.map ?_ diag
  show _ * _ = _ * _
  funext k
  by_cases hk : k = i
  · subst k; simp [h]
  · simp [hk]

theorem rename_slot [DecidableEq J] (e : I ≃ J) (i : I) (a : W.End) :
    W.wordRename e ⊚ (slot (e i) a).arr = (slot i a).arr ⊚ W.wordRename e := by
  rw [slot, rename_diag, slot]
  have h : (Pi.mulSingle (e i) a : J → W.End) ∘ e = Pi.mulSingle i a :=
    funext fun _ => by simp [Pi.mulSingle_apply]
  rw [h]

end Slot

theorem split_slot_left [DecidableEq I] [DecidableEq K]
    (e : I ⊕ J ≃ K) (i : I) (a : W.End) :
    W.wordSplit e ⊚ (slot (e (.inl i)) a).arr =
      ((slot i a).arr * (W.word J).id) ⊚ W.wordSplit e := by
  let b : K → W.End := Pi.mulSingle (e (.inl i)) a
  have hl : b ∘ e ∘ Sum.inl = Pi.mulSingle i a :=
    funext fun _ => by simp [b, Pi.mulSingle_apply]
  have hr : b ∘ e ∘ Sum.inr = 1 := funext fun _ => by simp [b]
  rw [slot, split_diag, hl, hr, map_one]
  rfl

theorem split_slot_right [DecidableEq J] [DecidableEq K]
    (e : I ⊕ J ≃ K) (j : J) (a : W.End) :
    W.wordSplit e ⊚ (slot (e (.inr j)) a).arr =
      ((W.word I).id * (slot j a).arr) ⊚ W.wordSplit e := by
  let b : K → W.End := Pi.mulSingle (e (.inr j)) a
  have hl : b ∘ e ∘ Sum.inl = 1 := funext fun _ => by simp [b]
  have hr : b ∘ e ∘ Sum.inr = Pi.mulSingle j a :=
    funext fun _ => by simp [b, Pi.mulSingle_apply]
  rw [slot, split_diag, hl, hr, map_one]
  rfl

variable (k : Type*) [Field k] [C.Linear k]
open Arr

omit [C.Tensor] in
private theorem conj_iff {X Y : C.Ob} {f : C.Arr}
    (i : f.Iso) (t : f :ₒ X ⟶ Y) (a : X.End) (b : Y.End) :
    a = (i.conjEndAlg k t).symm b ↔ f ⊚ a.arr = b.arr ⊚ f := by
  have h : f ⊚ ((i.conjEndAlg k t).symm b).arr = b.arr ⊚ f := by
    rwₒ [Iso.conjEndAlg_symm_apply, Iso.arr_conjEnd_symm, ← comp_assoc,
      i.comp_inv, id_comp]
  rw [← h]
  exact ⟨by rintro rfl; rfl, fun e => Ob.Hom.ext (i.mono.cancel (by wt) (by wt) e)⟩

def renameAlg (e : I ≃ J) : (W.word I).End →ₐ[k] (W.word J).End :=
  ((W.wordRename_iso e).conjEndAlg k (W.wordRename_on e)).symm.toAlgHom

theorem renameAlg_iff (e : I ≃ J) {a : (W.word I).End} {b : (W.word J).End} :
    b = renameAlg k e a ↔ W.wordRename e ⊚ b.arr = a.arr ⊚ W.wordRename e :=
  conj_iff k (W.wordRename_iso e) (W.wordRename_on e) b a

theorem renameAlg_slot [DecidableEq I] [DecidableEq J] (e : I ≃ J) (i : I) (a : W.End) :
    renameAlg k e (slot i a) = slot (e i) a :=
  ((renameAlg_iff k e).mpr (rename_slot e i a)).symm

variable [C.Compatible k]

def leftAlg (e : I ⊕ J ≃ K) : (W.word I).End →ₐ[k] (W.word K).End :=
  ((W.wordSplit_iso e).conjEndAlg k (W.wordSplit_on e)).symm.toAlgHom.comp
    ((W.word I).endRightAlg (W.word J) k)

theorem leftAlg_iff (e : I ⊕ J ≃ K) {a : (W.word I).End} {b : (W.word K).End} :
    b = leftAlg k e a ↔
      W.wordSplit e ⊚ b.arr = (a.arr * (W.word J).id) ⊚ W.wordSplit e :=
  conj_iff k (W.wordSplit_iso e) (W.wordSplit_on e) b
    ((W.word I).endRight (W.word J) a)

theorem leftAlg_slot [DecidableEq I] [DecidableEq K]
    (e : I ⊕ J ≃ K) (i : I) (a : W.End) :
    leftAlg k e (slot i a) = slot (e (.inl i)) a :=
  ((leftAlg_iff k e).mpr (split_slot_left e i a)).symm

def rightAlg (e : I ⊕ J ≃ K) : (W.word J).End →ₐ[k] (W.word K).End :=
  ((W.wordSplit_iso e).conjEndAlg k (W.wordSplit_on e)).symm.toAlgHom.comp
    ((W.word J).endLeftAlg (W.word I) k)

theorem rightAlg_iff (e : I ⊕ J ≃ K) {a : (W.word J).End} {b : (W.word K).End} :
    b = rightAlg k e a ↔
      W.wordSplit e ⊚ b.arr = ((W.word I).id * a.arr) ⊚ W.wordSplit e :=
  conj_iff k (W.wordSplit_iso e) (W.wordSplit_on e) b
    ((W.word J).endLeft (W.word I) a)

theorem rightAlg_slot [DecidableEq J] [DecidableEq K]
    (e : I ⊕ J ≃ K) (i : J) (a : W.End) :
    rightAlg k e (slot i a) = slot (e (.inr i)) a :=
  ((rightAlg_iff k e).mpr (split_slot_right e i a)).symm

variable [DecidableEq I]

omit [Fintype I] in
theorem singleton_split (i : I) :
    ∃ e : Unit ⊕ {j // j ≠ i} ≃ I, e (.inl ()) = i := by
  let f := Equiv.ofUnique Unit {j // j = i}
  refine ⟨(Equiv.sumCongr f (Equiv.refl _)).trans (Equiv.sumCompl (· = i)), ?_⟩
  exact (f ()).property

private theorem exists_slotAlg (i : I) :
    ∃ f : W.End →ₐ[k] (W.word I).End, ∀ a, f a = slot i a := by
  let J := {j // j ≠ i}
  obtain ⟨e,he⟩ := singleton_split i
  refine ⟨((W.wordSplit_iso e).conjEndAlg k
    (W.wordPrepend_on e)).symm.toAlgHom.comp (W.endRightAlg (W.word J) k), fun a => ?_⟩
  symm
  apply (conj_iff k (W.wordSplit_iso e) (W.wordPrepend_on e)
    (slot i a) (W.endRight (W.word J) a)).mpr
  have h := split_slot_left e () a
  rw [he, slot_unique ()] at h
  exact h

def slotAlg (i : I) : W.End →ₐ[k] (W.word I).End :=
  (exists_slotAlg k i).choose

theorem slotAlg_apply (i : I) (a : W.End) :
    slotAlg k i a = slot i a :=
  (exists_slotAlg k i).choose_spec a

theorem slot_alg (i : I) (x : k) :
    slot i (algebraMap k W.End x) = algebraMap k (W.word I).End x := by
  rw [← slotAlg_apply k, AlgHom.commutes]

end OAI.NumberTheory.BSD.RADCOM.C11.WordEnd
