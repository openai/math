module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Concerto.Evaluation
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Collapse

/-!
# Fork amplification
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open Set Filter Scale Amp
open scoped NNReal ENNReal Topology

namespace Concerto

theorem seats_size : ∀ᶠ n in uf.f, n^4 ≤ Nat.card (seats n) :=
  .of_forall fun _ => by simp [seats]

namespace Fork

variable {E : Point} (T : Zoom E) {k : ℕ → ℕ}

private lemma cost_h (A : Set E.M) : E.cost A ≤ E.h univ A := by
  simpa using E.le_h (mem_univ (1 : E.M)) A

/-- It suffices to test any stable condition on the row-by-row
Arch action induced by a single batch of moves (a fork). -/
theorem cost (p : Probe k) {A : ℕ → Set E.M}
    (st : ∀ᶠ n in uf.f, E.Stable (A n))
    (play : ∀ m : Fork T seats, ∀ᶠ s in roll T seats, m s ∈ A s.n) :
    ∀ᶠ n in uf.f, E.cost (A n) ≤ debit (k n) :=
  (p.collapse T seats (fun _ => univ) A (.of_forall fun _ => Point.stable_univ)
    st seats_size (fun u _ => play (.raw u))).mono fun _ h => (cost_h _).trans h

/-- With a constant condition, this gives zero cost. -/
theorem free {A : Set E.M}
    (st : E.Stable A)
    (play : ∀ m : Fork T seats, ∀ᶠ s in roll T seats, m s ∈ A) :
    E.cost A = 0 :=
  le_antisymm ((cost_h _).trans_eq (collapse_zero T seats univ A Point.stable_univ st seats_size
    (fun u _ => play (.raw u)))) bot_le

private theorem through {X : Type} [MulAction E.M X] (x : X) {B : Set X} (st : E.Stable B) :
    E.Stable {m : E.M | m • x ∈ B} :=
  st.preimage (f := fun m : E.M => m • x) (fun a b => mul_smul a b _)

theorem separate {X : Type} [AddCommGroup X] [Module E.R X] (A : ACloud E X) (x)
    (play : ∀ m : Fork T seats, ∀ r : ℝ≥0, 0 < r →
      ∀ᶠ s in roll T seats, m s • x ∈ A.ball r) : x = 0 := by
  suffices x ∈ A.ball 0 by simpa only [A.sep,mem_singleton_iff] using this
  exact A.right fun r h => A.fee_zero_iff.mp (free T (through x (A.stable _))
    (fun m => play m _ h))

theorem fee (p : Probe k) {X : ℕ → Type} [∀ n, AddCommGroup (X n)] [∀ n, Module E.R (X n)]
    (A : ∀ n, ACloud E (X n)) (x : ∀ n, X n) (r : ℕ → ℝ≥0)
    (play : ∀ m : Fork T seats,
      ∀ᶠ s in roll T seats, m s • x s.n ∈ (A s.n).ball (r s.n)) :
    ∀ᶠ n in uf.f, (A n).fee (x n) (r n) ≤ debit (k n) :=
  cost T p (.of_forall fun n => through (x n) ((A n).stable (r n))) play

variable {C : Concerto E Amp.w} {P : Tactus C} {x y : ℕ}

theorem costGear (p : Probe k) (g : P.Steady) {e : ℕ → C.Edge x y} (d : P.Drive e k)
    (u : ℕ → C.Stream x) (v : ℕ → C.Stream y)
    (play : ∀ m : Fork T seats, C.AtGear e k
      ((m.act u).read k).val ((m.act v).read (C.later e k)).val) :
    ∀ᶠ n in uf.f, C.costGear (e n) (u n) (v n) (k n) ≤ debit (k n) :=
  cost T p (d.ok.mono fun n o =>
    through (u n (k n), v n (C.later e k n)) (g.stable o (k n)))
    (fun m => (((m.act u).read k).atGear _).mp (play m))

variable {f : C.Edge x y}

private theorem kick_stable (g : P.Steady) (o : P.OK f) {j z a}
    (h : C.Kick f j z a) (m : E.M) : C.Kick f j (m • z) (m • a) :=
  ⟨(C.voice _ _).stable _ m h.1,g.stable o _ m h.2⟩

theorem kick_start (p : Probe k) (g : P.Steady) (o : P.OK f) (z : ℕ → C.Score)
    (play : ∀ m : Fork T seats,
      ∀ᶠ s in roll T seats, ∃ a, C.Kick f (k s.n) (m s • z s.n) a) :
    ∀ᶠ n in uf.f, E.cost {m | ∃ a, C.Kick f (k n) (m • z n) a} ≤ debit (k n) := by
  refine cost T p (.of_forall ?_) play
  rintro n m b ⟨a,h⟩
  change ∃ a, C.Kick _ _ ((m*b) • _) a
  rw [mul_smul]
  exact ⟨_,kick_stable g o h m⟩

theorem kick (p : Probe k) (g : P.Steady) (o : P.OK f)
    (z : ℕ → C.Score) (a : ∀ n, C.X x (k n))
    (play : ∀ m : Fork T seats,
      ∀ᶠ s in roll T seats, C.Kick f (k s.n) (m s • z s.n) (m s • a s.n)) :
    ∀ᶠ n in uf.f, E.cost {m | C.Kick f (k n) (m • z n) (m • a n)} ≤ debit (k n) := by
  refine cost T p (.of_forall ?_) play
  intro n m b h
  change C.Kick _ _ ((m*b) • _) ((m*b) • _)
  rw [mul_smul,mul_smul]
  exact kick_stable g o h m

end Fork
