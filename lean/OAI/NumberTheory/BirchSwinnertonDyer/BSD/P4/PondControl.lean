module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PondBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pond.Step.Step

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Window.Control

/-!
# Control on ponds

Changing base respects pointwise bounds.
`Slice.Test.Control` is family control on tests:
arity polynomial, spoke times linear, fixed derivatives
exponential-linear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Pond.Step
open P3.Stars Slice

variable {ι M : Type} [DecidableEq ι] {p : Aster ι Unit → Prop}
variable {W : M → Window} {a b : Test p}

section
variable {κ : Type} [DecidableEq κ] {q : Aster κ Unit → Prop}
variable (R : Renaming p q) (e : Step p W a b)

@[simp] lemma rename_sector : (e.rename R).sector = renameSector R.e e.sector := by
  cases e <;> rfl

@[simp] lemma rename_feeTag : (e.rename R).feeTag = e.feeTag := by cases e <;> rfl

@[simp] lemma rename_advances : (e.rename R).advances = e.advances := by
  simp [advances]

@[simp] lemma rename_lo : (e.rename R).lo = e.lo := by simp [lo]

@[simp] lemma rename_hi : (e.rename R).hi = e.hi := by simp [hi]

lemma Simple.rename {e : Step p W a b} (h : e.Simple) : (e.rename R).Simple := by
  rw [Simple, rename_sector]
  exact RectSector.rename h R.e

end



section
variable {q : Aster ι Unit → Prop}
variable (R : p ≤ q) (e : Step p W a b)

@[simp] lemma restrict_sector : (e.restrict R).sector = e.sector := by cases e <;> rfl

@[simp] lemma restrict_feeTag : (e.restrict R).feeTag = e.feeTag := by cases e <;> rfl

@[simp] lemma restrict_advances : (e.restrict R).advances = e.advances := rfl

@[simp] lemma restrict_lo : (e.restrict R).lo = e.lo := rfl

@[simp] lemma restrict_hi : (e.restrict R).hi = e.hi := rfl

@[simp] lemma restrict_simple : (e.restrict R).Simple ↔ e.Simple := by
  rw [Simple, restrict_sector]; rfl

end

section
variable {N : Type} (R : N → M) (e : Step p (W ∘ R) a b)

@[simp] lemma relabel_sector : (e.relabel R).sector = e.sector := by cases e <;> rfl

@[simp] lemma relabel_feeTag : (e.relabel R).feeTag = e.feeTag.map R := by cases e <;> rfl

@[simp] lemma relabel_advances : (e.relabel R).advances = e.advances := rfl

@[simp] lemma relabel_lo : (e.relabel R).lo = e.lo := rfl

@[simp] lemma relabel_hi : (e.relabel R).hi = e.hi := rfl

@[simp] lemma relabel_simple : (e.relabel R).Simple ↔ e.Simple := by
  rw [Simple, relabel_sector]; rfl

end

end BSD.P4.Pond.Step


namespace BSD.P4
open P3.Stars _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

namespace Slice.Test

variable {ι : Type}

section

variable {p : Aster ι Unit → Prop}

open Classical in
/-- Window on a leaf; zero if not leaf. -/
def edge (a : Test p) (i : ι) : Window :=
  if a.Leaf i then a.wind i else 0

lemma edge_leaf {a : Test p} {i : ι} (h : a.Leaf i) : a.edge i = a.wind i :=
  _root_.ite_eq_left h

lemma edge_not_leaf {a : Test p} {i : ι} (h : ¬ a.Leaf i) : a.edge i = 0 :=
  _root_.ite_eq_right h

end

variable {I J : Type} {p : I → Aster ι Unit → Prop}

/-- Control of arity at u, geometry at v. -/
structure Control (u v : I → ℝ) (a : ∀ i, Test (p i)) : Prop where
  card : Poly u (fun i => (a i).face.card)
  edges : Window.Control (fun x : I × ι => v x.1) (fun x => (a x.1).edge x.2)


namespace Control

variable {u v : I → ℝ} {a b : ∀ i, Test (p i)}

lemma edge (h : Control u v a) (j : I → ι) :
    Window.Control v (fun i => (a i).edge (j i)) :=
  h.edges.comp (fun i => (i,j i))

lemma wind (h : Control u v a) {j : I → ι} (hj : ∀ i, (a i).Leaf (j i)) :
    Window.Control v (fun i => (a i).wind (j i)) := by
  simpa [edge_leaf (hj _)] using h.edge j

lemma comp (h : Control u v a) (f : J → I) :
    Control (u ∘ f) (v ∘ f) (fun j => a (f j)) :=
  ⟨h.card.comp f, h.edges.comp (fun y : J × ι => (f y.1,y.2))⟩

lemma mono (h : Control u v a) {s t : I → ℝ} (hu : Poly s u) (hv : Lin t v) :
    Control s t a :=
  ⟨h.card.mono hu, h.edges.mono (hv.comp Prod.fst)⟩

lemma congr (h : Control u v a) (he : ∀ i, a i = b i) : Control u v b :=
  funext he ▸ h

lemma incl (h : Control u v a) {q : I → Aster ι Unit → Prop} (r : ∀ i, p i ≤ q i) :
    Control u v (fun i => (a i).incl (r i)) :=
  ⟨h.card,h.edges⟩


lemma rename (h : Control u v a)
    {κ : Type} {q : I → Aster κ Unit → Prop}
    (r : ∀ i, Renaming (p i) (q i)) :
    Control u v (fun i => (a i).rename (r i)) := by
  classical
  refine ⟨?_,?_⟩
  · simpa using h.card
  have : ∀ i j, ∃ k, (a i).edge k = ((a i).rename (r i)).edge j := by
    intro i j
    by_cases hj : ((a i).rename (r i)).Leaf j
    · obtain ⟨k,hk,rfl⟩ := (a i).val.exists_of_rename_leaf _ hj
      exact ⟨k, by rw [edge_leaf hk, edge_leaf hj, wind_rename]⟩
    · exact ⟨(a i).center, by rw [edge_not_leaf (fun h => h.2 rfl), edge_not_leaf hj]⟩
  choose k hk using this
  exact (h.edges.comp fun y : I × κ => (y.1,k y.1 y.2)).congr fun y => hk ..



lemma of_leaf
    (card : Poly u (fun i => (a i).face.card))
    (leaves : Window.Control (fun x : Σ i, {j // (a i).Leaf j} => v x.1)
      (fun x => (a x.1).wind x.2)) :
    Control u v a := by
  refine ⟨card,?_⟩
  apply Window.Control.split (fun x => (a x.1).Leaf x.2)
  · exact (leaves.comp fun x : {x : I × ι // (a x.1).Leaf x.2} => ⟨x.val.1, x.val.2,x.property⟩).congr
      fun x => (edge_leaf x.property).symm
  · exact (Window.Control.zero _).congr fun x => (edge_not_leaf x.property).symm

lemma ite (ha : Control u v a) (hb : Control u v b) (d : I → Prop) [DecidablePred d] :
    Control u v (fun i => if d i then a i else b i) where
  card := (ha.card.ite d hb.card).congr fun _ => by split <;> rfl
  edges := (ha.edges.ite hb.edges (fun x => d x.1)).congr fun _ => by split <;> rfl

end Control
end Slice.Test

namespace Pond.Step
open Slice

variable {ι I : Type} [DecidableEq ι] {p : I → Aster ι Unit → Prop} {M : I → Type}
variable {W : ∀ i, M i → Window} {a b : ∀ i, Test (p i)}
variable {u v : I → ℝ}

lemma lin_range (e : ∀ i, Step (p i) (W i) (a i) (b i)) (hb : Test.Control u v b) :
    Lin v (fun i => (e i).lo) ∧ Lin v (fun i => (e i).hi) := by
  obtain ⟨L,hL,h⟩ := (hb.edge fun i => (a i).center).radius
  have aux (i) (x) (hx : x ∈ (e i).advances) : |x| ≤ |L i| := by
    by_cases he : (a i).center = (b i).center
    · rw [(e i).advances_same he] at hx
      simp only [Set.mem_singleton_iff] at hx
      simp [hx]
    · rw [(e i).advances_move he] at hx
      refine (h i x ?_).trans (le_abs_self _)
      dsimp only
      rw [Test.edge_leaf ⟨(e i).retained,he⟩]
      exact lt_of_le_of_ne (Window.nonneg ..) (Ne.symm hx)
  have lo (i) : -|L i| ≤ (e i).lo :=
    (e i).le_lo (fun x hx => (abs_le.mp (aux i x hx)).1) (fun _ => neg_nonpos.mpr (abs_nonneg _))
  have hi (i) : (e i).hi ≤ |L i| :=
    (e i).hi_le (fun x hx => (abs_le.mp (aux i x hx)).2) (fun _ => abs_nonneg _)

  constructor
  · exact hL.of_le fun i => abs_le.mpr ⟨lo i,(e i).lo_le_hi.trans (hi i)⟩
  · exact hL.of_le fun i => abs_le.mpr ⟨(lo i).trans (e i).lo_le_hi,hi i⟩

end Pond.Step
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
