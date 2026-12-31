module

public import OAI.NumberTheory.Langlands.Law.Basic
public import OAI.CategoryTheory.Langlands.BoxAc.AbelBox
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproDefs
import Mathlib.Algebra.BigOperators.Fin

/-! Arrow ranks on the box category can be tested (uniformly) as law observables. -/

public section

namespace OAI.CategoryTheory.Langlands.BoxAc

open NumberTheory.Langlands

open Law
open scoped Ac

variable {C A D E : Ac.{0}}

theorem exists_sum {X X' : C} {Y Y' : A}
    (a : Mor (box C A X Y) (box C A X' Y')) :
    ∃ (n : ℕ) (f : Fin n → Mor X X') (g : Fin n → Mor Y Y'),
      a = ∑ i, (box C A).map (f i) (g i) := by
  induction a using BoxAc.induction with
  | pure f g => exact ⟨1, fun _ => f, fun _ => g, by rw [Fin.sum_univ_one]⟩
  | add b c hb hc =>
    obtain ⟨n, f, g, rfl⟩ := hb
    obtain ⟨m, f', g', rfl⟩ := hc
    refine ⟨n+m, Fin.append f f', Fin.append g g', ?_⟩
    rw [Fin.sum_univ_add]
    simp

variable {X Y : cat C A}

@[expose] def Tests (t : Test C A) (f : Mor X Y) : Prop :=
  ∃ (i : Mor X (box C A t.left.src t.right.src)), ∃ r, ∃
    (j : Mor Y (box C A t.left.tgt t.right.tgt)), ∃ s,
    i ≫ₐ r = aid X ∧ j ≫ₐ s = aid Y ∧ r ≫ₐ f ≫ₐ j = t.pair (box C A)

theorem exists_test (f : Mor X Y) : ∃ t, Tests t f := by
  obtain ⟨U, V, i, r, hi⟩ := retract X
  obtain ⟨U', V', j, s, hj⟩ := retract Y
  obtain ⟨n, p, q, h⟩ := exists_sum (r ≫ₐ f ≫ₐ j)
  exact ⟨⟨n, ⟨U, U', p⟩, ⟨V, V', q⟩⟩, i, r, j, s, hi, hj, h⟩

variable [Abel D] [Measured D]

theorem observe_post (F : AF (cat C A) D) (t : Test C A) :
    observeBi ((box C A).post F) t = (len D).rk (F.map (t.pair (box C A))) := by
  rw [Test.pair, Fmt.pair, F.map_sum]
  rfl

theorem Tests.rk {f : Mor X Y} {t : Test C A} (h : Tests t f) (F : AF (cat C A) D) :
    (len D).rk (F.map f) = observeBi ((box C A).post F) t := by
  obtain ⟨i, r, j, s, hi, hj, h⟩ := h
  have hr : (F.map i ≫ₐ F.map r).Epic := by
    rw [← F.map_seq, hi, F.map_aid]
    exact (Mor.IsIso.aid _).epic
  have hm : (F.map j ≫ₐ F.map s).Monic := by
    rw [← F.map_seq, hj, F.map_aid]
    exact (Mor.IsIso.aid _).monic
  rw [observe_post, ← h, F.map_seq, F.map_seq,
      (len D).rk_epic_seq hr.of_seq, (len D).rk_seq_monic _ hm.of_seq]

theorem Tests.rk_lift {f : Mor X Y} {t : Test C A} (h : Tests t f)
    (F : BiAF C A D) : (len D).rk ((lift F).map f) = observeBi F t :=
  h.rk (lift F)

variable [Abel E] [Measured E]

theorem observe_rel_iff (F : AF (cat C A) D) (G : AF (cat C A) E)
    (R : ℝ → ℝ → Prop) :
    (∀ t, R (observeBi ((box C A).post F) t) (observeBi ((box C A).post G) t)) ↔
      ∀ ⦃X Y⦄ (f : Mor X Y), R ((len D).rk (F.map f)) ((len E).rk (G.map f)) := by
  constructor
  · intro h _ _ f
    obtain ⟨_, ht⟩ := exists_test f
    rw [ht.rk, ht.rk]
    exact h _
  · intro h t
    rw [observe_post, observe_post]
    exact h _

theorem observe_eq_iff (F : AF (cat C A) D) (G : AF (cat C A) E) :
    observeBi ((box C A).post F) = observeBi ((box C A).post G) ↔
      ∀ ⦃X Y⦄ (f : Mor X Y), (len D).rk (F.map f) = (len E).rk (G.map f) :=
  funext_iff.trans (observe_rel_iff F G Eq)

end OAI.CategoryTheory.Langlands.BoxAc
