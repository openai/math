module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Token
public import OAI.NumberTheory.Langlands.Tensor.Format.Legs
public import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Full-layout passive tensor tests

Bridge to reading Measurements L6046.
Price probes are ordered by comparison in all passive tensor backgrounds (`Trial`).
Here we show these can literally be taken to be full arrays.
Each tensor: one small leg per site in a finite set;
arbitrary finite alphabet and scores per leg, total score the sum;
certificate `Runs` for each entry. Uses usual port metadata (needn't
interpret color if the prices satisfy a colorless law).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed Tensor
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {H L : Type}

/-- Trial with one small leg per site in s. -/
def Trial.array {A B : Ports C} (a : A.Good good) (b : B.Good good)
    {s : Finset (H × ℝ)} {I : s → Type} [∀ i, Finite (I i)]
    (scores : ∀ i, I i → ℝ) (f : L → (∀ i, I i) → Mor A.obj B.obj)
    (runs : ∀ l j, Runs A B (f l j)) :
    Trial H good L where
  A := A
  B := B
  I := ∀ i, I i
  F := .legs Subtype.val
  s j := ∑ᶠ i, scores i (j i)
  f := f
  legal := ⟨a, b, Format.LocalSum.pi (fun _ => .single ..), runs⟩

variable [Zero H] [Finite L]

theorem Trial.exists_array (t : Trial H good L) :
    ∃ (s : Finset (H × ℝ)) (scores : ∀ i : s, t.F.Key i → ℝ), ∃ f runs,
      ∀ p : Scene C H good,
        p.ofTrial (Trial.array t.legal.source t.legal.target scores f runs) =
          p.ofTrial t := by
  classical
  let s := insert 0 t.F.support
  obtain ⟨c, c_key, total⟩ := t.legal.scores.distribute (s := s)
    (Finset.insert_nonempty ..) (t.F.on_support.mono <| Finset.subset_insert ..)
  let scores (i : s) := t.F.byKey i (c i) (c_key i)
  let places : s → H × ℝ := Subtype.val
  have hp x (hx : x ∈ t.F.support) : x ∈ Set.range places :=
    ⟨⟨x, Finset.mem_insert_of_mem hx⟩, rfl⟩
  let e := t.F.code places
  have inj := t.F.code_injective places hp
  let f (l) := Function.extend e (t.f l) 0
  have kept l i : f l (e i) = t.f l i := inj.extend_apply _ _ _
  have off l j (h : j ∉ Set.range e) : f l j = 0 :=
    Function.extend_apply' (f := e) (t.f l) 0 j h
  have runs l j : Runs t.A t.B (f l j) := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨i, rfl⟩ := h
      rw [kept]
      exact t.legal.runs ..
    · rw [off l j h]
      exact Runs.zero ..
  refine ⟨s, scores, f, runs, fun p => ?_⟩
  let padded := Trial.array t.legal.source t.legal.target scores f runs
  refine (p.token_eq padded.legal).symm.trans (Eq.trans ?_ (p.token_eq t.legal))
  refine p.token_pad t.legal e inj (t.F.code_fmt places hp) padded.legal.scores ?_ kept off
  intro i
  change (∑ᶠ x : s, c x i) = t.s i
  rw [finsum_eq_sum_of_fintype]
  exact (s.sum_attach (fun x => c x i)).trans (total i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
