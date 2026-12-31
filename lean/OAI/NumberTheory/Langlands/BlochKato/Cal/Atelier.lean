module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Chorus
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Layout
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Shuttle

/-!
# Loom construction data

Joint assembly from

* a level assignment by tag; two levels on external registers;
* ideal (scalar noise chart);
* pressure notes by tag;
* heat level;
* final wash (later: free proximal smoothing).

This file defines the chart for arbitrary layouts, using tensor assembly
and echo, then obtains the shuttle under purely structural hypotheses.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Probability.Langlands.Cov

variable {κ : Type} {E : κ → Type}
  {I J C D : Type}

namespace Stack

/-- Tag at coordinate. -/
def tag (S : Stack E I) (i : I) : κ :=
  (S.coord.symm i).1.kind

lemma tag_slot (S : Stack E I) (a : S.Slot) (x : E a.kind) :
    S.tag (a.emb x) = a.kind := by
  change (S.coord.symm (S.coord ⟨a,x⟩)).1.kind = a.kind
  rw [Equiv.symm_apply_apply]

lemma tag_sum [∀ k, Nonempty (E k)] (S : Stack E I) (T : Stack E J) :
    (S.sum T).tag = Sum.elim S.tag T.tag := by
  funext z
  cases z with
  | inl i =>
    obtain ⟨⟨a,x⟩,rfl⟩ := S.coord.surjective i
    exact ((S.sum T).tag_slot (S.slotsSum T (.inl a)) x).trans (S.tag_slot a x).symm
  | inr i =>
    obtain ⟨⟨a,x⟩,rfl⟩ := T.coord.surjective i
    exact ((S.sum T).tag_slot (S.slotsSum T (.inr a)) x).trans (T.tag_slot a x).symm

lemma tag_reindex (S : Stack E I) (e : I ≃ J) :
    (S.reindex e).tag = S.tag ∘ e.symm := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [Function.comp_apply, e.symm_apply_apply]
  obtain ⟨⟨a,x⟩,rfl⟩ := S.coord.surjective j
  exact ((S.reindex e).tag_slot (S.slotsReindex e a) x).trans (S.tag_slot a x).symm

end Stack

namespace Layout

def levels (L : Layout E I C) (t : κ → ℕ) (u : Bool → ℕ) : C → ℕ :=
  patch L.loc (u ∘ L.late) (t ∘ L.stack.tag)

variable (L : Layout E I C) (t : κ → ℕ) (u : Bool → ℕ)

lemma levels_loc (i : I) : L.levels t u (L.loc i) = t (L.stack.tag i) :=
  patch_at ..

lemma levels_free (x : C) (h : L.Free x) : L.levels t u x = u (L.late x) :=
  patch_off _ _ _ _ h

lemma levels_has {k : κ} {p : E k ↪ C} (h : L.Has k p) (i : E k) :
    L.levels t u (p i) = t k := by
  obtain ⟨s,b,rfl⟩ := h
  exact (L.levels_loc t u (s i)).trans (congrArg t (L.stack.tag_slot ⟨_,b⟩ i))

lemma levels_inner (S : Stack E I) : (inner S).levels t u = t ∘ S.tag :=
  funext ((inner S).levels_loc t u)

lemma levels_sum [∀ k, Nonempty (E k)] (M : Layout E J D) :
    (L.sum M).levels t u = Sum.elim (L.levels t u) (M.levels t u) := by
  unfold levels sum
  dsimp only
  rw [Stack.tag_sum,
    show u ∘ Sum.elim L.late M.late = catRub (u ∘ L.late,u ∘ M.late) from
      funext (by rintro (_|_) <;> rfl),
    show t ∘ Sum.elim _ _ = catRub (t ∘ L.stack.tag,t ∘ M.stack.tag) from
      funext (by rintro (_|_) <;> rfl),
    patch_sum]; rfl

end Layout

structure Atelier {κ : Type} (E : κ → Type) [∀ k, Finite (E k)]
    (G : Geo finiteKit) (W : Type) [Finite W] [CommRing W] where
  inner : κ → ℕ
  outer : Bool → ℕ
  ideal {C : Type} [Fintype C] : (C → ℕ) → Point C → Node G (Ribbon W C)
  notes (k : κ) : Node G (Pairline W (E k))
  u : ℝ
  wash {A : Lab finiteKit} : State G A → State G A

variable [∀ k, Finite (E k)] {G : Geo finiteKit} {W : Type} [Finite W] [CommRing W]

namespace Atelier

variable (A : Atelier E G W)

/-- Purely structural. -/
structure Sound : Prop where
  prod {C D : Type} [Fintype C] [Fintype D] (l : C → ℕ) (k : D → ℕ) (Q : Point C) (R : Point D) :
    A.ideal (Sum.elim l k) (Q.prod R) = sendBy catRub (tandem (A.ideal l Q) (A.ideal k R))
  reindex {C D : Type} [Fintype C] [Fintype D] (l : C → ℕ) (Q : Point C) (e : C ≃ D) :
    A.ideal (l ∘ e.symm) (Q.reindex e) = sendBy (unrub e) (A.ideal l Q)
  neg {C : Type} [Fintype C] (l : C → ℕ) (Q : Point C) :
    sendBy (Equiv.neg _) (A.ideal l Q) = A.ideal l Q
  even (k : κ) : sendBy (Equiv.neg _) (A.notes k) = A.notes k
  gates {X Y} (g : Lab.Gate X Y) (x) : A.wash (push g x) = push g (A.wash x)
  tensor {X Y} (x : State G X) (y : State G Y) :
    A.wash (x ⊗ₑ y) = (A.wash x ⊗ₑ A.wash y)

abbrev tier (L : Layout E I C) := L.levels A.inner A.outer

variable [Fintype C] [Fintype D] [∀ k, Nonempty (E k)]

def weave [Finite I] (L : Layout E I C) (Q : Point C) : Node G (Ribbon W C) :=
  A.wash (echo L.loc A.u (chorus A.notes L.stack) (A.ideal (A.tier L) Q))

variable {A} (h : A.Sound)
include h

omit [∀ k, Nonempty (E k)] in
lemma Sound.wash_send {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (x : Node G X) (e : X ≃ Y) :
    A.wash (sendBy e x) = sendBy e (A.wash x) := h.gates (regate e) x

omit [∀ k, Nonempty (E k)] in
lemma Sound.wash_tandem {X Y : Type} [Finite X] [Finite Y] [Nonempty X] [Nonempty Y]
    (x : Node G X) (y : Node G Y) :
    A.wash (tandem x y) = tandem (A.wash x) (A.wash y) := h.tensor x y

variable [IsCone G]

lemma Sound.sum [Split G] [Finite I] [Finite J] (L : Layout E I C) (M : Layout E J D)
    (Q : Point C) (R : Point D) :
    A.weave (L.sum M) (Q.prod R) =
      sendBy catRub (tandem (A.weave L Q) (A.weave M R)) := by
  unfold weave tier
  rw [Layout.levels_sum, h.prod]
  simp only [Layout.sum]
  rw [chorus_sum,echo_pair,h.wash_send,h.wash_tandem]

open Layout

lemma Sound.reindex_inner (S : Stack E C) (Q : Point C) (e : C ≃ D) :
    A.weave (Layout.inner (S.reindex e)) (Q.reindex e) =
      sendBy (unrub e) (A.weave (Layout.inner S) Q) := by
  unfold weave tier
  rw [levels_inner, levels_inner, Stack.tag_reindex, ← Function.comp_assoc, h.reindex]
  simp only [Layout.inner, chorus_reindex, unpair]
  rw [echo_inner (h := fun _ _ => rfl),h.wash_send]

lemma Sound.neg_inner (S : Stack E C) (Q : Point C) :
    sendBy (Equiv.neg _) (A.weave (Layout.inner S) Q) = A.weave (Layout.inner S) Q := by
  unfold weave
  simp only [Layout.inner]
  rw [← h.wash_send, ← echo_inner _ _ _ _ (fun v w => by
    change -(v-w) = -v - -w
    rw [neg_sub,neg_sub_neg]),h.neg]
  rw [show (Equiv.neg (Ribbon W C)).prodCongr (Equiv.neg _) = Equiv.neg _ from rfl,
    chorus_neg _ _ h.even]

omit h [∀ k, Nonempty (E k)] [∀ k, Finite (E k)] [Fintype C] [Fintype D] in
private lemma inner_sum (S : Stack E C) (T : Stack E D) :
    Layout.inner (S.sum T) = (Layout.inner S).sum (Layout.inner T) := by
  unfold Layout.inner Layout.sum
  congr 1
  · ext i
    cases i <;> rfl
  · funext i
    cases i <;> rfl

def shuttle [Split G] (h : A.Sound) : Shuttle E W G where
  weave S Q := A.weave (Layout.inner S) Q
  split S T Q P := by
    rw [inner_sum]
    exact h.sum (Layout.inner S) (Layout.inner T) Q P
  reindex S Q e := h.reindex_inner S Q e
  neg S Q := h.neg_inner S Q
end Atelier

end OAI.NumberTheory.Langlands.BlochKato.Cal
