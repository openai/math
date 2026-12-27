module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalTotal
public import OAI.NumberTheory.BirchSwinnertonDyer.Bounded
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.TermBounds
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CohomTotal

/-!
# Bounds and quasi-isomorphisms for formal operations

Term and cohomology bounds for formal operations, in terms of the
individual corners. Quasi-isomorphism criterion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open scoped List

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C]

namespace Formal
variable {I : Type*} [Preorder I] [Finite I] (F : Formal I T)

section
variable [Preadditive C] [HasFiniteBiproducts C]
    (Y : T ⥤ C) (R : ChDiagram T C) (t : T)

lemma strictlyBounded_cochain :
    ((F.cochain.obj Y).obj t).StrictlyBounded :=
  F.cell.strictlyBounded_cochain ((F.corners.obj Y).obj t)

lemma strictlyBounded (h : ∀ i, (R.obj (t + F.weight i)).StrictlyBounded) :
    ((F.act.obj R).obj t).StrictlyBounded :=
  F.cell.strictlyBounded_total ((F.corners.obj R).obj t) h

lemma isStrictlyGE_cochain_iff (a) :
    ((F.cochain.obj Y).obj t).IsStrictlyGE a ↔
      ∀ i, F.cell.deg i < a → IsZero (Y.obj (t + F.weight i)) :=
  F.cell.isStrictlyGE_cochain_iff ((F.corners.obj Y).obj t) a

lemma isStrictlyGE_iff (a) :
    ((F.act.obj R).obj t).IsStrictlyGE a ↔
      ∀ i, (R.obj (t + F.weight i)).IsStrictlyGE (a - F.cell.deg i) :=
  F.cell.isStrictlyGE_total_iff ((F.corners.obj R).obj t) a

lemma isStrictlyLE_cochain_iff (a) :
    ((F.cochain.obj Y).obj t).IsStrictlyLE a ↔
      ∀ i, F.cell.deg i > a → IsZero (Y.obj (t + F.weight i)) :=
  F.cell.isStrictlyLE_cochain_iff ((F.corners.obj Y).obj t) a

lemma isStrictlyLE_iff (a) :
    ((F.act.obj R).obj t).IsStrictlyLE a ↔
      ∀ i, (R.obj (t + F.weight i)).IsStrictlyLE (a - F.cell.deg i) :=
  F.cell.isStrictlyLE_total_iff ((F.corners.obj R).obj t) a

lemma isStrictlyGE_add (a b) (ha : ∀ i, a ≤ F.cell.deg i)
    (h : ∀ i, (R.obj (t + F.weight i)).IsStrictlyGE b) :
    ((F.act.obj R).obj t).IsStrictlyGE (a+b) :=
  F.cell.isStrictlyGE_total_add ((F.corners.obj R).obj t) a b ha h

lemma isStrictlyLE_add (a b) (ha : ∀ i, a ≥ F.cell.deg i)
    (h : ∀ i, (R.obj (t + F.weight i)).IsStrictlyLE b) :
    ((F.act.obj R).obj t).IsStrictlyLE (a+b) :=
  F.cell.isStrictlyLE_total_add ((F.corners.obj R).obj t) a b ha h

end

variable [Abelian C] [HasFiniteBiproducts C] (R : ChDiagram T C) (t : T)

lemma isGE_add (a b) (ha : ∀ i, a ≤ F.cell.deg i)
    (h : ∀ i, (R.obj (t + F.weight i)).IsGE b) :
    ((F.act.obj R).obj t).IsGE (a+b) :=
  F.cell.isGE_total_add ((F.corners.obj R).obj t) a b ha h

lemma isLE_add (a b) (ha : ∀ i, a ≥ F.cell.deg i)
    (h : ∀ i, (R.obj (t + F.weight i)).IsLE b) :
    ((F.act.obj R).obj t).IsLE (a+b) :=
  F.cell.isLE_total_add ((F.corners.obj R).obj t) a b ha h

lemma isGE (a)
    (h : ∀ i, (R.obj (t + F.weight i)).IsGE (a - F.cell.deg i)) :
    ((F.act.obj R).obj t).IsGE a :=
  F.cell.isGE_total ((F.corners.obj R).obj t) a h

lemma isLE (a)
    (h : ∀ i, (R.obj (t + F.weight i)).IsLE (a - F.cell.deg i)) :
    ((F.act.obj R).obj t).IsLE a :=
  F.cell.isLE_total ((F.corners.obj R).obj t) a h

lemma cohBounded (h : ∀ i, (R.obj (t + F.weight i)).CohBounded) :
    ((F.act.obj R).obj t).CohBounded :=
  F.cell.cohBounded_total ((F.corners.obj R).obj t) h

lemma exactAt (n)
    (h : ∀ i, (R.obj (t + F.weight i)).ExactAt (n - F.cell.deg i)) :
    ((F.act.obj R).obj t).ExactAt n :=
  F.cell.exactAt_total ((F.corners.obj R).obj t) n h

lemma acyclic (h : ∀ i, (R.obj (t + F.weight i)).Acyclic) :
    ((F.act.obj R).obj t).Acyclic :=
  F.cell.acyclic_total ((F.corners.obj R).obj t) h

variable {R} {S : ChDiagram T C}

lemma quasiIso (a : R ⟶ S) (h : ∀ i, QuasiIso (a.app (t + F.weight i))) :
    QuasiIso ((F.act.map a).app t) :=
  F.cell.quasiIso_totalMap ((F.corners.map a).app t) h

open HomologicalComplex

lemma quasiIsoAt (a : R ⟶ S) (n)
    (hp : ∀ i, Epi (homologyMap (a.app (t + F.weight i)) (n-1 - F.cell.deg i)))
    (h : ∀ i, QuasiIsoAt (a.app (t + F.weight i)) (n - F.cell.deg i))
    (hs : ∀ i, Mono (homologyMap (a.app (t + F.weight i)) (n+1 - F.cell.deg i))) :
    QuasiIsoAt ((F.act.map a).app t) n :=
  F.cell.quasiIsoAt_totalMap ((F.corners.map a).app t) n hp h hs

lemma dqRel (h : DQRel R S) : DQRel (F.act.obj R) (F.act.obj S) := by
  induction h with
  | step a h => exact .step (F.act.map a) (fun t => F.quasiIso t a (fun _ => h _))
  | symm _ h => exact h.symm
  | trans _ _ h k => exact h.trans k

end Formal

namespace Slot
variable (ps : List (Cut T))

lemma of_sublist (t : T) (P : T → ℤ → Prop)
    (h : ∀ qs, qs <+ ps → P (t - (qs.sum : T)) (-qs.length)) (i : Index ps) :
    P (t + (slotFormal ps).weight i) ((slotFormal ps).cell.deg i) := by
  obtain ⟨qs, hq, hw, hd⟩ := sublist ps i
  rw [hw,hd, ← sub_eq_add_neg]
  exact h qs hq

section
variable [Preadditive C] [HasFiniteBiproducts C]
    (Y : T ⥤ C) (R : ChDiagram T C) (t : T)

lemma isStrictlyGE_obj :
    (((slotObj ps).obj Y).obj t).IsStrictlyGE (-ps.length) :=
  ((slotFormal ps).isStrictlyGE_cochain_iff Y t _).mpr
    (fun i h => (not_lt_of_ge (degree_bounds ps i).1 h).elim)

lemma isStrictlyLE_obj :
    (((slotObj ps).obj Y).obj t).IsStrictlyLE 0 :=
  ((slotFormal ps).isStrictlyLE_cochain_iff Y t _).mpr
    (fun i h => (not_lt_of_ge (degree_bounds ps i).2 h).elim)

lemma isStrictlyGE (a)
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).IsStrictlyGE a) :
    (((slot ps).obj R).obj t).IsStrictlyGE (a - ps.length) := by
  rw [sub_eq_add_neg,add_comm]
  exact (slotFormal ps).isStrictlyGE_add R t _ a (fun i => (degree_bounds ps i).1)
    (of_sublist ps t (fun x _ => (R.obj x).IsStrictlyGE a) h)

lemma isStrictlyLE (a)
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).IsStrictlyLE a) :
    (((slot ps).obj R).obj t).IsStrictlyLE a := by
  rw [← zero_add a]
  exact (slotFormal ps).isStrictlyLE_add R t 0 a (fun i => (degree_bounds ps i).2)
    (of_sublist ps t (fun x _ => (R.obj x).IsStrictlyLE a) h)

lemma strictlyBounded
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).StrictlyBounded) :
    (((slot ps).obj R).obj t).StrictlyBounded :=
  (slotFormal ps).strictlyBounded R t
    (of_sublist ps t (fun x _ => (R.obj x).StrictlyBounded) h)

end

variable [Abelian C] [HasFiniteBiproducts C] (R : ChDiagram T C) (t : T)

lemma isGE (a)
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).IsGE a) :
    (((slot ps).obj R).obj t).IsGE (a - ps.length) := by
  rw [sub_eq_add_neg,add_comm]
  exact (slotFormal ps).isGE_add R t _ a (fun i => (degree_bounds ps i).1)
    (of_sublist ps t (fun x _ => (R.obj x).IsGE a) h)

lemma isLE (a)
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).IsLE a) :
    (((slot ps).obj R).obj t).IsLE a := by
  rw [← zero_add a]
  exact (slotFormal ps).isLE_add R t 0 a (fun i => (degree_bounds ps i).2)
    (of_sublist ps t (fun x _ => (R.obj x).IsLE a) h)

lemma cohBounded
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).CohBounded) :
    (((slot ps).obj R).obj t).CohBounded :=
  (slotFormal ps).cohBounded R t
    (of_sublist ps t (fun x _ => (R.obj x).CohBounded) h)

lemma exactAt (n)
    (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).ExactAt (n + qs.length)) :
    (((slot ps).obj R).obj t).ExactAt n :=
  (slotFormal ps).exactAt R t n
    (of_sublist ps t (fun x d => (R.obj x).ExactAt (n-d)) (by simpa))

lemma acyclic (h : ∀ qs, qs <+ ps → (R.obj (t - (qs.sum : T))).Acyclic) :
    (((slot ps).obj R).obj t).Acyclic :=
  fun n => exactAt ps R t n (fun _ hq => h _ hq _)

variable {R} {S : ChDiagram T C}

lemma quasiIso (a : R ⟶ S) (h : ∀ qs, qs <+ ps → QuasiIso (a.app (t - (qs.sum : T)))) :
    QuasiIso (((slot ps).map a).app t) :=
  (slotFormal ps).quasiIso t a (of_sublist ps t (fun x _ => QuasiIso (a.app x)) h)

lemma dqRel (h : DQRel R S) : DQRel ((slot ps).obj R) ((slot ps).obj S) :=
  (slotFormal ps).dqRel h

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
