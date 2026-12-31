module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Forcing-cost API

Convenience lemmas around `Point.cost` to express costs in real units, allow
adaptive witnesses, and sequence/coalesce budget claims without stability
hypotheses. Intended especially for the Y cap estimates.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open scoped ENNReal

/-- `E.Force c P`: imposing `P` on a move costs at most `c`. -/
def Force (E : Point) (c : ℝ) (P : E.M → Prop) : Prop :=
  0 ≤ c ∧ E.cost {m | P m} ≤ .ofReal c

variable {E : Point} {c d : ℝ} {P Q : E.M → Prop}

namespace Force

theorem mono (h : E.Force c P) (hcd : c ≤ d) : E.Force d P :=
  ⟨h.1.trans hcd, h.2.trans (ENNReal.ofReal_le_ofReal hcd)⟩

theorem imp (h : E.Force c P) (hpq : ∀ m, P m → Q m) : E.Force c Q :=
  ⟨h.1, (E.valid.anti hpq).trans h.2⟩

theorem residual (h : E.Force c P) (m : E.M) : E.Force c (fun n => P (n * m)) :=
  ⟨h.1, (E.valid.residual m _).trans h.2⟩

theorem zero (hp : ∀ m, P m) : E.Force 0 P := by
  simp only [Force, hp, Set.ofPred_true, E.valid.univ]
  exact ⟨le_rfl, bot_le⟩

theorem nonempty (h : E.Force c P) : ∃ m, P m := by
  by_contra! hf
  simp only [Force, hf, Set.ofPred_false, E.valid.empty] at h
  exact ENNReal.ofReal_lt_top.not_ge h.2

theorem step (hp : E.Force c P)
    (hq : ∀ m, P m → E.Force d (fun n => Q (n * m))) :
    E.Force (c + d) (fun m => P m ∧ Q m) := by
  obtain ⟨_, hm⟩ := hp.nonempty
  have hd := (hq _ hm).1
  refine ⟨add_nonneg hp.1 hd, ?_⟩
  rw [ENNReal.ofReal_add hp.1 hd]
  exact (E.valid.trans _ _).trans <|
    add_le_add hp.2 (iSup₂_le fun m hm => (hq m hm).2)

theorem bind (hp : E.Force c P)
    (hq : ∀ m, P m → E.Force d (fun n => Q (n * m))) :
    E.Force (c + d) Q :=
  (hp.step hq).imp fun _ h => h.2

theorem and (hp : E.Force c P) (hq : E.Force d Q) :
    E.Force (c + d) (fun m => P m ∧ Q m) :=
  hp.step fun _ _ => hq.residual _

theorem spend (hp : E.Force c P)
    (hq : ∀ m, P m → E.Force (d - c) (fun n => Q (n * m))) :
    E.Force d Q :=
  (hp.bind hq).mono (add_sub_cancel _ _).le

theorem finset {ι : Type*} (s : Finset ι) {P : ι → E.M → Prop} {c : ι → ℝ}
    (h : ∀ i ∈ s, E.Force (c i) (P i)) :
    E.Force (∑ i ∈ s, c i) (fun m => ∀ i ∈ s, P i m) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero (by simp)
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert, Finset.sum_insert hi] at h ⊢
    exact h.1.and (ih h.2)

theorem pi {ι : Type*} [Fintype ι] {P : ι → E.M → Prop} {c : ι → ℝ}
    (h : ∀ i, E.Force (c i) (P i)) :
    E.Force (∑ i, c i) (fun m => ∀ i, P i m) := by
  simpa only [Finset.mem_univ, forall_true_left] using finset Finset.univ fun i _ => h i

variable {X : Type} [MulAction E.M X] {A B : Set X} {x : X}

theorem of_h (hc : 0 ≤ c) (hh : E.h A B ≤ .ofReal c) (hx : x ∈ A) :
    E.Force c (fun m => m • x ∈ B) :=
  ⟨hc, (E.le_h hx B).trans hh⟩

theorem of_length [Zero X] (hc : 0 ≤ c) (hh : E.length X ≤ .ofReal c) (x : X) :
    E.Force c (fun m => m • x = 0) :=
  of_h hc hh (Set.mem_univ x)

theorem h_le (h : ∀ x ∈ A, E.Force c (fun m => m • x ∈ B)) :
    E.h A B ≤ .ofReal c :=
  E.h_le.mpr fun x hx => (h x hx).2

theorem reflect (h : E.Force 0 (fun m => m • x ∈ B)) (s : E.Stone X) (c : E.Compact B) :
    x ∈ B := by
  apply E.valid.reflect s c
  exact nonpos_iff_eq_zero.mp <| h.2.trans ENNReal.ofReal_zero.le

end Force

end OAI.NumberTheory.Langlands.BlochKato.TP.Point
