module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.FrameDefs
public import Mathlib.Data.List.Perm.Subperm

/-!
# Slot conditions and corner tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]

/-- Condition on all corners of ps at d. -/
def Corners (ps : List (Cut T)) (d : T) (P : T → Prop) : Prop :=
  ∀ qs : List (Cut T), qs <+~ ps → P (d - (qs.sum : T))

variable {d : T} {P Q : T → Prop} {ps qs : List (Cut T)}

namespace Corners

lemma mono (h : Corners ps d P) (f : ∀ x, P x → Q x) : Corners ps d Q :=
  fun _ hp => f _ (h _ hp)

lemma subperm (h : Corners ps d P) (hq : qs <+~ ps) : Corners qs d P :=
  fun _ hp => h _ (hp.trans hq)

lemma of_sublist (h : ∀ qs : List (Cut T), qs <+ ps → P (d - (qs.sum : T))) :
    Corners ps d P := by
  rintro _ ⟨_,p,s⟩
  simpa only [p.sum_eq] using h _ s

lemma self (h : Corners ps d P) : P d := by
  simpa using h [] (List.nil_sublist _).subperm

lemma of_mem (h : Corners ps d P) {p} (hp : p ∈ ps) : P (d - (p : T)) := by
  simpa using h [p] (List.singleton_subperm_iff.mpr hp)


@[simp] lemma nil : Corners [] d P ↔ P d :=
  ⟨self,fun h => of_sublist (by simpa)⟩

@[simp] lemma cons (p : Cut T) :
    Corners (p :: ps) d P ↔ Corners ps d P ∧ Corners ps (d - (p : T)) P := by
  constructor
  · intro h
    refine ⟨h.subperm (List.sublist_cons_of_sublist _ (.refl _)).subperm,
      of_sublist (fun qs hs => ?_)⟩
    simpa [sub_sub] using h _ (hs.cons_cons p).subperm
  · rintro ⟨h,k⟩
    refine of_sublist (fun _ hs => ?_)
    rcases List.sublist_cons_iff.mp hs with hs|⟨_,rfl,ht⟩
    · exact h _ hs.subperm
    · simpa [sub_sub] using k _ ht.subperm

lemma append :
    Corners (ps ++ qs) d P ↔ Corners ps d (fun x => Corners qs x P) := by
  induction ps generalizing d with
  | nil => simp
  | cons _ _ ih => simp [ih]

lemma eventually {α : Type*} {l : Filter α} {P : T → α → Prop}
    (h : Corners ps d (fun x => ∀ᶠ a in l, P x a)) :
    ∀ᶠ a in l, Corners ps d (fun x => P x a) := by
  induction ps generalizing d with
  | nil => simpa using h
  | cons p ps ih =>
    rw [cons] at h
    exact ((ih h.1).and (ih h.2)).mono fun _ => (cons _).mpr

end Corners

variable {C : Type*} [Category* C] [Abelian C]
/-- Slot has no negative cohomology at any twist. -/
def SlotNonneg (R : ChDiagram T C) (ps : List (Cut T)) : Prop :=
  ∀ d, ((KSlot R ps).obj d).IsGE 0

def SlotAcyclic (R : ChDiagram T C) (ps : List (Cut T)) : Prop :=
  ∀ d, ((KSlot R ps).obj d).Acyclic

/-- Slot nonnegativity also for all sublists. -/
def Clean (R : ChDiagram T C) (ps : List (Cut T)) : Prop :=
  ∀ qs, qs <+~ ps → SlotNonneg R qs

variable {R : ChDiagram T C}

lemma Clean.subperm (h : Clean R ps) (hq : qs <+~ ps) : Clean R qs :=
  fun _ hp => h _ (hp.trans hq)

lemma Clean.nonneg (h : Clean R ps) : SlotNonneg R ps := h ps (.refl _)

lemma SlotAcyclic.nonneg (h : SlotAcyclic R ps) : SlotNonneg R ps :=
  fun d => (CochainComplex.isGE_iff _ _).mpr (fun i _ => h d i)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
