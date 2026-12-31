module

public import OAI.CategoryTheory.Langlands.FreeAc.Free
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Presented categories: induction principles

In particular `leaf_induction`, when generators run between vertices. Every arrow
between vertices is generated from the identity at the source vertex by addition,
negation, taking zero, and postcomposing by generators.
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands.FreeAc

open NumberTheory.Langlands

open scoped Ac

variable {V : Type*} {G : Signature V} {E : Equations G}

/-- Induction on objects. -/
@[elab_as_elim]
theorem obj_induction {motive : cat E → Prop} (X : cat E)
    (zero : motive 0) (leaf : ∀ v, motive (FreeAc.leaf E v))
    (pair : ∀ X Y, motive X → motive Y → motive (bip X Y)) :
    motive X :=
  Word.rec (motive := motive) zero leaf pair X

/-- Induction on arrows. -/
@[elab_as_elim]
theorem mor_induction {motive : {X Y : cat E} → Mor X Y → Prop} {X Y : cat E}
    (f : Mor X Y)
    (gen : ∀ {X Y} (g : G X Y), motive (FreeAc.gen E g))
    (id : ∀ X, motive (aid X))
    (seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z), motive f → motive g → motive (f ≫ₐ g))
    (zero : ∀ X Y, motive (0 : Mor X Y))
    (add : ∀ {X Y} (f g : Mor X Y), motive f → motive g → motive (f + g))
    (neg : ∀ {X Y} (f : Mor X Y), motive f → motive (-f))
    (fst : ∀ X Y, motive (bip.fst : Mor (bip X Y) X))
    (snd : ∀ X Y, motive (bip.snd : Mor (bip X Y) Y))
    (inl : ∀ X Y, motive (bip.inl : Mor X (bip X Y)))
    (inr : ∀ X Y, motive (bip.inr : Mor Y (bip X Y))) :
    motive f := by
  suffices ∀ {X Y} (t : Term G X Y), motive (realize E t) by
    obtain ⟨t, rfl⟩ := realize_surjective (X := X) (Y := Y) E f
    exact this t
  intro X' Y' t
  induction t with
  | gen g => exact gen g
  | id X => exact id X
  | seq _ _ h h' => exact seq _ _ h h'
  | zero => exact zero _ _
  | add _ _ h h' => exact add _ _ h h'
  | neg _ h => exact neg _ h
  | fst X Y => exact fst X Y
  | snd X Y => exact snd X Y
  | inl X Y => exact inl X Y
  | inr X Y => exact inr X Y

/-- All generators are between vertices. -/
def LeafOnly (G : Signature V) : Prop :=
  ∀ {X Y}, G X Y → ∃ v w, X = .leaf v ∧ Y = .leaf w

/- We use a single probe: arrows from one fixed vertex. A predicate on these probes
with arbitrary targets is extended from predicates with vertex targets by testing all
components. This avoids explicit matrix expansions. -/

section

variable {v : V} (P : {w : V} → Mor (leaf E v) (leaf E w) → Prop)

private def Probe (X : cat E) : Mor (leaf E v) X → Prop :=
  Word.rec (motive := fun X => Mor (leaf E v) (obj E X) → Prop)
    (fun _ => True) (fun _ f => P f)
    (fun X Y l r (f : Mor _ (bip (obj E X) (obj E Y))) =>
      l (f ≫ₐ bip.fst) ∧ r (f ≫ₐ bip.snd))
    X

private theorem probe_bip (X Y : cat E) (f : Mor (leaf E v) (bip X Y)) :
    Probe (@P) (bip X Y) f ↔
      Probe (@P) X (f ≫ₐ bip.fst) ∧ Probe (@P) Y (f ≫ₐ bip.snd) := .rfl

private theorem probe_zero (h : ∀ w, P (0 : Mor _ (leaf E w))) (X : cat E) :
    Probe (@P) X 0 := by
  induction X using obj_induction with
  | zero => trivial
  | leaf w => exact h w
  | pair _ _ l r =>
    rw [probe_bip, Mor.zero_seq, Mor.zero_seq]; exact ⟨l, r⟩

private theorem probe_add (h : ∀ {w} (f g : Mor _ (leaf E w)), P f → P g → P (f + g))
    (X : cat E) (f g : Mor (leaf E v) X) :
    Probe (@P) X f → Probe (@P) X g → Probe (@P) X (f + g) := by
  induction X using obj_induction with
  | zero => intros; trivial
  | leaf => exact h f g
  | pair _ _ l r =>
    rw [probe_bip, probe_bip, probe_bip, Mor.add_seq, Mor.add_seq]
    exact fun a b => ⟨l _ _ a.1 b.1, r _ _ a.2 b.2⟩

private theorem probe_neg (h : ∀ {w} (f : Mor _ (leaf E w)), P f → P (-f))
    (X : cat E) (f : Mor (leaf E v) X) :
    Probe (@P) X f → Probe (@P) X (-f) := by
  induction X using obj_induction with
  | zero => intros; trivial
  | leaf => exact h f
  | pair _ _ l r =>
    rw [probe_bip, probe_bip, Mor.neg_seq, Mor.neg_seq]
    exact fun a => ⟨l _ a.1, r _ a.2⟩

end

theorem leaf_induction (hg : LeafOnly G) {v w : V}
    (P : {w : V} → Mor (leaf E v) (leaf E w) → Prop)
    (id : P (aid _))
    (zero : ∀ w, P (0 : Mor _ (leaf E w)))
    (add : ∀ {w} (f g : Mor _ (leaf E w)), P f → P g → P (f + g))
    (neg : ∀ {w} (f : Mor _ (leaf E w)), P f → P (-f))
    (post : ∀ {x y} (f : Mor _ (leaf E x)) (g : G (.leaf x) (.leaf y)),
      P f → P (f ≫ₐ gen E g))
    (f : Mor (leaf E v) (leaf E w)) :
    P f := by
  suffices ∀ {X Y : cat E} (g : Mor X Y) (k : Mor (leaf E v) X),
      Probe (@P) X k → Probe (@P) Y (k ≫ₐ g) by
    have h := this f (aid _) id
    rw [Mor.aid_seq] at h
    exact h
  intro X Y g
  induction g using mor_induction with
  | gen g =>
    obtain ⟨x, y, rfl, rfl⟩ := hg g
    exact fun k => post k g
  | id => intro k hk; rw [Mor.seq_aid]; exact hk
  | seq _ _ h h' => intro k hk; rw [← Mor.seq_assoc]; exact h' _ (h _ hk)
  | zero => intro k _; rw [Mor.seq_zero]; exact probe_zero _ zero _
  | add _ _ h h' =>
    intro k hk; rw [Mor.seq_add]
    exact probe_add _ add _ _ _ (h k hk) (h' k hk)
  | neg _ h =>
    intro k hk; rw [Mor.seq_neg]
    exact probe_neg _ neg _ _ (h k hk)
  | fst => intro k; rw [probe_bip]; exact And.left
  | snd => intro k; rw [probe_bip]; exact And.right
  | inl =>
    intro k hk
    rw [probe_bip, Mor.seq_assoc, bip.inl_fst, Mor.seq_aid,
      Mor.seq_assoc, bip.inl_snd, Mor.seq_zero]
    exact ⟨hk, probe_zero _ zero _⟩
  | inr =>
    intro k hk
    rw [probe_bip, Mor.seq_assoc, bip.inr_fst, Mor.seq_zero,
      Mor.seq_assoc, bip.inr_snd, Mor.seq_aid]
    exact ⟨probe_zero _ zero _, hk⟩

end OAI.CategoryTheory.Langlands.FreeAc
