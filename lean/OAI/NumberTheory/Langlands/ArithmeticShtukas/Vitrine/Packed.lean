module

public import Mathlib.Basic.Countable.Defs

public import OAI.NumberTheory.Langlands.LatticeModifications.Bind
public import OAI.NumberTheory.Langlands.LatticeModifications.BookMap
public import OAI.NumberTheory.Langlands.StoragePack
import OAI.NumberTheory.Langlands.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Spatter

/-!
# Fitting a countable family of independent spectators within one bank.
The pack joins give full coherence for all finite tuples.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine

open scoped Ac
open LatticeModifications

variable {S : Store.{0}} {K : ChartBook S} {N : Ac.{0}} [Tensor N]
variable {α : Type} [DecidableEq α]

theorem fold {P Q : Book N α}
    (p : ∀ w, P.Strong w) (q : ∀ w, Q.Strong w)
    (c : ∀ j, IsoA (P.v {j}) (Q.v {j})) :
    ∃ i : ∀ w, IsoA (P.v w) (Q.v w),
      ∀ w, Book.IsHom w P Q (fun A => (i A).hom) := by
  let f := fun j => (c j).hom
  let g := Soot.Spatter.map P Q f
  have h (w) : Book.IsHom w P Q g :=
    ⟨Soot.Spatter.unit f (p w),
      Soot.Spatter.mul f (p w) (q w).toValid⟩
  have iso (w) : (g w).IsIso := by
    induction w using Finset.induction_on with
    | empty =>
      refine Mor.IsIso.of_seq_right ?_ (p ∅).unit_iso
      rw [(h ∅).unit]
      exact (q ∅).unit_iso
    | @insert j w n ih =>
      have k : CatWords {j} w (insert j w) := ⟨by simpa using n, by simp⟩
      refine Mor.IsIso.of_seq_right ?_ ((p _).mul_iso k Finset.Subset.rfl)
      rw [(h _).mul k Finset.Subset.rfl]
      have : g {j} = (c j).hom :=
        Soot.Spatter.single f (p _) (q _).toValid (Finset.mem_singleton_self _)
      rw [this]
      exact ((c j).tensor ih.iso).hom_isIso.seq ((q _).mul_iso k Finset.Subset.rfl)
  exact ⟨fun w => (iso w).iso,h⟩



theorem single (P : PackOn K N) {r : N → ℝ} (h : P.Rich r) {b} (hb : S.Bank b)
    (X : N) (u : r X = 1) :
    ∃ j, K.loc j ≤ b ∧ Nonempty (IsoA (P.bat j) X) := by
  obtain ⟨i,⟨e⟩⟩ := h X u
  obtain ⟨m,hm⟩ := hb
  obtain ⟨j,g⟩ := K.exists_sends m i
  exact ⟨j, g ▸ (S.act_le m _).trans hm, ⟨(P.ren g).symm.trans e.symm⟩⟩

structure SocketList (K : ChartBook S) (α : Type) [DecidableEq α] where
  idx : Finset α → K.Chart
  root : idx ∅ = K.empty
  fork {A B C} : CatWords A B C → K.Split (idx A) (idx B) (idx C)

namespace SocketList

variable (d : SocketList K α) (P : PackOn K N)

open Classical in
def glued : Book N α where
  v A := P.bat (d.idx A)
  unit := d.root.symm ▸ P.unit.hom
  mul A B C := if h : CatWords A B C then (P.join (d.fork h)).hom else 0

theorem joined {A B C} (h : CatWords A B C) :
    (d.glued P).mul A B C = (P.join (d.fork h)).hom := by
  simp [glued, h]

private theorem unit_eq {i : K.Chart} (hi : i = K.empty) (j) (a : K.Split i j j) :
    let u : Mor (tUnit N) (P.bat i) := hi.symm ▸ P.unit.hom
    u.IsIso ∧
    u ▷ₐ P.bat j ≫ₐ (P.join a).hom = (tLUnit _).hom ∧
    P.bat j ◁ₐ u ≫ₐ (P.join a.symm).hom = (tRUnit _).hom := by
  subst i
  exact ⟨P.unit.hom_isIso, P.join_unit_left j, P.join_unit_right j⟩

theorem glued_strong (w) : (d.glued P).Strong w where
  mul_iso h _ := by rw [d.joined P h]; apply IsoA.hom_isIso
  assoc h i j k _ := by
    rw [d.joined P h, d.joined P i, d.joined P j, d.joined P k]
    apply P.join_assoc
  braid h _ := by
    rw [d.joined P h, d.joined P h.symm]
    exact (P.join_braid _).symm
  unit_iso := (unit_eq P d.root _ (d.fork (A := ∅) (B := ∅) (C := ∅) (deg_cat (by simp)))).1
  lunit {A} _ := by
    have h : CatWords ∅ A A := deg_cat (by simp)
    rw [d.joined P h]
    exact (unit_eq P d.root _ (d.fork h)).2.1
  runit {A} _ := by
    have h : CatWords ∅ A A := deg_cat (by simp)
    rw [d.joined P h.symm]
    exact (unit_eq P d.root _ (d.fork h)).2.2

private theorem spans (t : α → S.Region) (tiny : ∀ a, S.Tiny (t a))
    (diff : Pairwise fun a b => Disjoint (t a) (t b)) :
    ∃ d : SocketList K α, ∀ A, K.loc (d.idx A) = A.sup t := by
  have pick (A : Finset α) : ∃ i, K.loc i = A.sup t ∧ (A = ∅ → i = K.empty) := by
    by_cases z : A = ∅
    · subst A; exact ⟨_, by simp [K.loc_empty], fun _ => rfl⟩
    have small (B : Finset α) : S.Tiny (B.sup t) := by
      induction B using Finset.induction_on with
      | empty => simpa using S.tiny_bot
      | insert _ _ _ ih => rw [Finset.sup_insert]; exact (tiny _).sup ih
    obtain ⟨i,e⟩ := K.exists_loc (small A)
    exact ⟨i,e, fun a => (z a).elim⟩
  choose i e f using pick
  refine ⟨⟨i,f _ rfl,?_⟩,e⟩
  intro A B C h
  unfold ChartBook.Split
  rw [e, e, e, ← h.eq, Finset.sup_union]
  refine ⟨?_,rfl⟩
  simp only [Finset.disjoint_sup_left, Finset.disjoint_sup_right]
  intro a u b v
  apply diff
  intro eq; subst b
  exact Finset.disjoint_left.mp h.disj v u

end SocketList

/-- Place as batteries on literal slots. -/
theorem packed [Countable α] (P : PackOn K N) {r : N → ℝ} (h : P.Rich r)
    {b} (hb : S.Bank b)
    (Q : Book N α) (q : ∀ w, Q.Strong w) (l : ∀ a, r (Q.v {a}) = 1) :
    ∃ (d : SocketList K α)
      (i : ∀ w, IsoA ((d.glued P).v w) (Q.v w)),
      (∀ w, K.loc (d.idx w) ≤ b) ∧
      ∀ w, Book.IsHom w (d.glued P) Q (fun A => (i A).hom) := by
  obtain ⟨b',bank,inside,diff⟩ := S.reserves_nat.split hb
  obtain ⟨e,he⟩ := Countable.exists_injective_nat α
  choose j small i using fun a => single P h (bank (e a)) _ (l a)
  obtain ⟨d,f⟩ := SocketList.spans (K := K) (fun a => K.loc (j a))
    (fun _ => K.tiny _) (fun _ _ n => (diff (he.ne n)).mono (small _) (small _))
  have eq a : K.loc (d.idx {a}) = K.loc (j a) := by simp [f]
  obtain ⟨iso,w⟩ := fold (d.glued_strong P) q (fun a => (P.change (eq a)).trans (i a).some)
  refine ⟨d,iso,fun A => ?_,w⟩
  rw [f]
  exact Finset.sup_le fun a _ => (small _).trans (inside _)


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vitrine
