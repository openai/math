module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Rows
import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Cylinder

/-!
# Entropy filling

To impose a predicate in a batch on active rows of x, it suffices that
cost times support size is at most one. No control on inactive rows is
claimed in this lemma; often separately known (e.g. all-zero rows satisfy
the predicate at large enough index).

-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Amp

open Scale Filter
open scoped NNReal ENNReal

variable {E : Point} {κ : ℕ → Cardinal.{0}} {T : Transfer (fun _ => E) κ}
variable {I X : ℕ → Type} [∀ n, MulAction E.M (X n)] [∀ n, Nonempty (X n)]

variable {s : ∀ n, Finset (I n)} {x : T.Obj (fun n => I n → X n)}
  {A B : ∀ n, Set (X n)}

lemma fill (c : ℕ → ℝ) (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (size : ∀ᶠ n in uf.f, (s n).card * c n ≤ 1)
    (h : ∀ᶠ ω in T.env, ∀ i ∈ s (T.idx ω),
      E.cost {m | m • T.rep x ω i ∈ B (T.idx ω)} ≤ ENNReal.ofReal (c (T.idx ω))) :
    On T s B x := by
  let R n := cylinder (s n : Set (I n)) (B n)
  have hr : ∀ᶠ n in uf.f, E.Stable (R n) := b.mono fun _ => stable_cylinder _
  apply T.reflect_force hr
  filter_upwards [T.eventually size, h] with ω size h
  let n := T.idx ω
  have hf : ∀ i ∈ s n, E.Force (max 0 (c n)) (fun m => m • T.rep x ω i ∈ B n) :=
    fun i hi => ⟨le_max_left .., (h i hi).trans (ENNReal.ofReal_le_ofReal (le_max_right ..))⟩
  refine (Point.Force.finset _ hf).mono ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  rcases le_total 0 (c n) with hc|hc
  · rwa [max_eq_right hc]
  · simp [max_eq_left hc]

lemma On.fill (a : On T s A x) (c : ℕ → ℝ)
    (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (size : ∀ᶠ n in uf.f, (s n).card * c n ≤ 1)
    (h : ∀ᶠ n in uf.f, E.h (A n) (B n) ≤ ENNReal.ofReal (c n)) :
    On T s B x := by
  refine Amp.fill c b size ?_
  filter_upwards [a, T.eventually h] with ω ha h i hi
  exact (E.le_h (ha i hi) _).trans h

lemma Rows.fill [∀ n, Finite (I n)]
    (a : Rows T A x) (c : ℕ → ℝ)
    (b : ∀ᶠ n in uf.f, E.Stable (B n))
    (size : ∀ᶠ n in uf.f, Nat.card (I n) * c n ≤ 1)
    (h : ∀ᶠ n in uf.f, E.h (A n) (B n) ≤ ENNReal.ofReal (c n)) :
    Rows T B x := by
  let := fun n => Fintype.ofFinite (I n)
  apply active_univ.mp
  refine a.active.fill c b ?_ h
  simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using size

end OAI.NumberTheory.Langlands.BlochKato.TP.Amp
