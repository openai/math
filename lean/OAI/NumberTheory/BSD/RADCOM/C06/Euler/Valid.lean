module
public import OAI.NumberTheory.BSD.RADCOM.C06.Euler.Basic
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.Pencil.Tens

/-!
# Valid and good tests

* `Joint.ep_split_rank`: product rule
* `Valid.tensorial`: test EP system is tensorial
* `Valid.good`: moments suffice for Good
* `Good.tuned`: tuned for rank (in biexact product length category)
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Eul
variable {T : Tower} {C : Sheet} [C.Tensor] [C.Linear KB]

namespace Pen
variable [T.Laws] [C.Length] [C.Rectangle] [C.ProductLength]
variable {F G H : Pen T C}

lemma Joint.ep_split_rank (j : H.Joint F G) (hf : F.Fine) (hg : G.Fine) (hh : H.Fine) :
    ∀ W U : HMat ℕ, W.On F.supp → U.On G.supp →
    H.ep Ob.rk (W+U) = F.ep Ob.rk W * G.ep Ob.rk U := by
  refine hf.cone.split hg.cone hh.shell_rank.pins.ink hf.shell_rank.pins.ink
    hg.shell_rank.pins.ink ?_
  intro W U hw hu
  rw [hh.ep_rank (j.mem hw hu), hf.ep_rank hw, hg.ep_rank hu, j.obj hw hu, Ob.rk_mul]

lemma IsOne.ep_eq_one (h : F.IsOne) : F.ep Ob.rk = 1 := by
  have hf : F.Fine := ⟨h.toEx, h.toLinear, by rw [h.dom]; exact Set.singleton_nonempty _⟩
  refine hf.sound_true.ep_eq_of additiveOn_rank .one ?_
  rw [h.dom]
  simpa [h.obj] using (Ob.rk_one (C := C))

end Pen

namespace Tests
variable {Y : Tests T C} {S : Finset Edge}

namespace Valid
variable (h : Y.Valid)
include h

lemma fine_single (e : Edge) : (Y {e}).Fine := h.fine (.singleton e)

lemma supp_single (e : Edge) : (Y {e}).supp = e.supp :=
  (h.supp (.singleton e)).trans (footprint_singleton e)

lemma disjoint {s : Finset ℕ} (hf : Fresh s S) : Disjoint s (Y S).supp :=
  h.supp hf.batch ▸ hf.disjoint

lemma sum_mem (hs : Batch S) (v : Edge → HMat ℕ)
    (hv : ∀ e ∈ S, v e ∈ (Y {e}).dom) : (∑ e ∈ S, v e) ∈ (Y S).dom := by
  induction S using Finset.induction with
  | empty => simp [h.emp.dom]
  | @insert e S he ih =>
    rw [Finset.sum_insert he, ← Finset.singleton_union]
    have hm := hv e (by simp)
    rw [← Finset.singleton_union] at hs
    have hs' : Batch S := hs.subset Finset.subset_union_right
    exact (h.product (.singleton e) hs'
      (hs.disjoint_footprint (by simpa))).mem hm
      (ih hs' (fun f hf => hv f (Finset.mem_insert_of_mem hf)))

lemma diag_mem (hs : Batch S) {r : ℚ} (hr : 0 < r) :
    r • HMat.diagId (footprint S) ∈ (Y S).dom := by
  have : HMat.diagId (footprint S) = ∑ e ∈ S, HMat.diagId e.supp := by
    simp_rw [HMat.diagId_eq_sum]
    exact Finset.sum_biUnion hs
  rw [this, Finset.smul_sum]
  apply h.sum_mem hs
  intro e _
  rw [Edge.supp, ← Finset.singleton_union, HMat.diagId_union (by simp [e.ne]), smul_add]
  exact h.diag _ (add_pos hr hr)

variable [T.Laws] [C.Length]

lemma shell (hs : Batch S) : (Y.J S).Shell (footprint S) :=
  h.supp hs ▸ (h.fine hs).shell_rank

lemma ep_rank (hs : Batch S) {W} (hw : W ∈ (Y S).dom) :
    Y.J S W = ((Y S).obj W).rk := (h.fine hs).ep_rank hw

lemma positive : PositiveAt ∅ Y.J 0 where
  «on» := by simp
  sunny hs := Poly.Sunny.of_eps (HMat.diagId (footprint _)) fun ε hε => by
    rw [zero_add]
    exact (h.fine hs.batch).sunny_rank (h.diag_mem hs.batch hε)

variable [C.Rectangle] [C.ProductLength]

lemma split (hs : Batch S) {A} (ha : Batch A) (hd : Disjoint (footprint S) (footprint A))
    {W U : HMat ℕ} (hw : W.On (footprint S)) (hu : U.On (footprint A)) :
    Y.J (S ∪ A) (W+U) = Y.J S W * Y.J A U :=
  (h.product hs ha hd).ep_split_rank (h.fine hs) (h.fine ha) (h.fine (hs.union ha hd)) W U
    (h.supp hs ▸ hw) (h.supp ha ▸ hu)

lemma tensorial : Tensorial Y.J ∅ Y.J where
  shell hs := by simpa using h.shell hs.batch
  split hs ht hw hu := by
    rw [Finset.empty_union] at ht hw
    exact h.split hs.batch ht.batch ht.disjoint hw hu

lemma emp_eq : Y.J ∅ = 1 := h.emp.ep_eq_one

lemma good (hm : Moments Y.J) : Y.Good := ⟨h, h.tensorial, hm, h.emp_eq⟩

end Valid

variable {J : PSys} {P : C.Ob → Prop} {ν : C.Ob → ℝ}

lemma Good.valid [C.Length] (h : Y.Good) : Y.Valid := h.toValid

namespace Tuned
variable (h : Y.Tuned J P ν)
include h

lemma valid : Y.Valid := h.toValid

lemma additiveOn : Pen.AdditiveOn P ν := h.toAdditiveOn

lemma kClosed : Pen.KClosed P := h.toKClosed

lemma restrict {Q : C.Ob → Prop} (hle : ∀ ⦃X⦄, Q X → P X) (hq : Pen.KClosed Q)
    (hc : ∀ ⦃X S u⦄, Q X → Batch S → u ∈ (Y S).dom → Q (X * (Y S).obj u)) :
    Y.Tuned J Q ν where
  toValid := h.valid
  toAdditiveOn := h.additiveOn.restrict hq hle
  test := h.test
  flat := h.flat
  pure := h.pure
  closed hx hs hu := hc hx hs hu
  scale hx := h.scale (hle hx)

lemma ready {F : Pen T C} (hf : F.Fine) (hs : Fresh F.supp S) :
    F.Ready (Y S) where
  disjoint := h.disjoint hs
  left := hf.lex
  right := (h.fine hs.batch).lex
  linear_left := hf.linear
  linear_right := (h.fine hs.batch).linear
  fits_left := .of_flat hf.lex (h.flat hs.batch)
  fits_right _ _ := ⟨(h.pure hs.batch _).toLex, fun _ => h.pure hs.batch _⟩

end Tuned

lemma Good.tuned [T.Laws] [C.Length] [C.Rectangle] [C.ProductLength] [C.Biexact]
    (h : Y.Good) : Y.Tuned Y.J (fun _ => True) Ob.rk where
  toValid := h.valid
  toAdditiveOn := Pen.additiveOn_rank
  test := h.test
  flat _ _ _ := Ob.flat _
  pure hs X := (h.fine hs).ex.tensR (Ob.flat _)
  closed _ _ _ := trivial
  scale _ hs hu := by rw [Ob.rk_mul, h.ep_rank hs hu]

end Tests
end OAI.NumberTheory.BSD.RADCOM
