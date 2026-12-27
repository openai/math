module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.X
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs

/-!
# Slots in a coefficient sensor

We work with ordinary (nonderived) cokernel slots, dropping no twists
and **before taking sections**. Slot restriction is automatic
when you extend the cut list, but we need also, for instance, when a
pin narrows. The notation `S.Restr` requests the relevant restriction
for every word at once.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory CategoryTheory.Limits

namespace BSD.P4

open P2 P3 SharedCat
open scoped SharedCat.Cut

variable {R : Realization} [R.World] {p : Nat.Primes} {I : Type}

namespace Sense

variable [Finite I] [LinearOrder I] (S : Sense R p I)
variable {ps qs rs : List (Cut (STw p I))} {q r : Cut (STw p I)}

/-- Slot diagram, ordinary cokernels. -/
abbrev slot (x : Wrd I) (ps : List (Cut (STw p I))) :=
  QSlot (S.X x) ps

/-- A cut that dies on the whole slot, for every word. -/
def Killed (ps : List (Cut (STw p I))) (q : Cut (STw p I)) :=
  ∀ x, QSlot.Killed (S.slot x ps) q

/-- The second slot restricts from the first, for every word. -/
def Restr (ps qs : List (Cut (STw p I))) :=
  ∀ x, QSlot.Restr (S.X x) ps qs

/-- Quotient projection. -/
abbrev π (x : Wrd I) (ps : List (Cut (STw p I))) : S.X x ⟶ S.slot x ps :=
  QSlot.π _ _

/-- Slot restriction. -/
abbrev res (x : Wrd I) (h : S.Restr ps qs) : S.slot x ps ⟶ S.slot x qs :=
  QSlot.res _ _ _ (h x)

/-- Isomorphism given mutual restriction. -/
abbrev resIso (x : Wrd I) (h : S.Restr ps qs) (k : S.Restr qs ps) :
    S.slot x ps ≅ S.slot x qs :=
  QSlot.resIso _ _ _ (h x) (k x)

lemma killed (h : q ∈ ps) : S.Killed ps q :=
  fun _ => QSlot.killed _ h

lemma restr_iff : S.Restr ps qs ↔ ∀ q ∈ ps, S.Killed qs q :=
  ⟨fun h q m x => h x q m, fun h x q m => h q m x⟩

lemma restr (h : ps ⊆ qs) : S.Restr ps qs :=
  fun _ => QSlot.killed_of_subset _ h

@[simp] lemma restr_self (ps : List (Cut (STw p I))) : S.Restr ps ps :=
  S.restr (fun _ => id)

@[simp] lemma restr_nil (ps : List (Cut (STw p I))) : S.Restr [] ps :=
  S.restr (by simp)

@[simp] lemma restr_cons :
    S.Restr (q :: ps) qs ↔ S.Killed qs q ∧ S.Restr ps qs := by
  simp [restr_iff]

@[simp] lemma restr_append :
    S.Restr (ps ++ qs) rs ↔ S.Restr ps rs ∧ S.Restr qs rs := by
  simp only [restr_iff,List.mem_append,or_imp,forall_and]

section Uniform
variable {S}

lemma Killed.mono (h : S.Killed ps q) (le : q ≤ r) : S.Killed ps r :=
  fun _ => (h _).mono le

lemma Killed.res (h : S.Killed ps q) (k : S.Restr ps qs) : S.Killed qs q :=
  fun _ => (h _).res (k _)

lemma Restr.killed (h : S.Restr ps qs) (m : q ∈ ps) : S.Killed qs q :=
  (S.killed m).res h

lemma Restr.trans (h : S.Restr ps qs) (k : S.Restr qs rs) : S.Restr ps rs :=
  fun _ => (h _).trans (k _)

lemma Restr.append (h : S.Restr ps qs)
    {ps' qs' : List (Cut (STw p I))} (k : S.Restr ps' qs') :
    S.Restr (ps ++ ps') (qs ++ qs') :=
  S.restr_append.mpr
    ⟨h.trans (S.restr fun _ => List.mem_append_left _),
     k.trans (S.restr fun _ => List.mem_append_right _)⟩

end Uniform

lemma restr_of_le (h : ∀ q ∈ ps, ∃ r ∈ qs, r ≤ q) :
    S.Restr ps qs :=
  S.restr_iff.mpr fun q pm =>
    let ⟨_,m,l⟩ := h q pm
    (S.killed m).mono l

variable (x : Wrd I)

@[reassoc]
lemma π_res (h : S.Restr ps qs) :
    S.π x ps ≫ S.res x h = S.π x qs :=
  QSlot.π_res ..

@[reassoc]
lemma π_res_app (h : S.Restr ps qs) (t) :
    (S.π x ps).app t ≫ (S.res x h).app t = (S.π x qs).app t :=
  QSlot.π_res_app ..

lemma res_self (h : S.Restr ps ps) :
    S.res x h = 𝟙 _ :=
  QSlot.res_self ..

lemma nil (x) : S.slot x [] = S.X x := rfl

lemma π_nil : S.π x [] = 𝟙 _ := rfl

lemma res_nil (h : S.Restr [] ps) :
    S.res x h = S.π x ps := by
  exact (Category.id_comp (S.res x h)).symm.trans (S.π_res x h)

@[reassoc]
lemma res_comp (h : S.Restr ps qs) (k : S.Restr qs rs) :
    S.res x h ≫ S.res x k = S.res x (h.trans k) :=
  QSlot.res_comp ..

@[reassoc]
lemma res_comp_app (h : S.Restr ps qs) (k : S.Restr qs rs) (t) :
    (S.res x h).app t ≫ (S.res x k).app t =
      (S.res x (h.trans k)).app t :=
  NatTrans.congr_app (S.res_comp x h k) t

lemma resIso_hom (h : S.Restr ps qs) (k : S.Restr qs ps) :
    (S.resIso x h k).hom = S.res x h := rfl

lemma resIso_inv (h : S.Restr ps qs) (k : S.Restr qs ps) :
    (S.resIso x h k).inv = S.res x k := rfl

lemma isIso_res (h : S.Restr ps qs) (k : S.Restr qs ps) : IsIso (S.res x h) :=
  inferInstanceAs (IsIso (S.resIso x h k).hom)

end Sense
end BSD.P4

end OAI.NumberTheory.BirchSwinnertonDyer
