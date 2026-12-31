module

public import OAI.NumberTheory.Langlands.BlochKato.Pump.Upper
import OAI.NumberTheory.Langlands.FinLaw.Map
import Mathlib.Tactic.LinearCombination

/-!
# Randomized tests, and billing expected reserve

Part of calibration pressure (`sr:th:11:pressure`). See Upper for the
key analytic estimate. This file puts it in a convenient form for
activation of apertures. A pulse consists of the degree increments upon a
single randomized activation. Test an arbitrary mixture of input pulses
against one output pulse, assumed compatible with each at some credit.
If the input perturbation on average gives the objective H and we are
settled there, we upper bound the mean credit in terms of the mean output
signal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Pump

open FinLaw

variable {X : Type*} [PseudoMetricSpace X]

/-- Add a term. -/
structure Adds (h : Concave X) (s : X → ℝ) (f : Concave X) : Prop where
  dom : f.dom = h.dom
  val (x) : x ∈ f.dom → f x = h x + s x

/-- One randomized activation. -/
structure Pulse (X : Type*) [PseudoMetricSpace X] where
  sample : FinLaw ℝ
  main : ℝ → Increment X
  spill : ℝ → Increment X

namespace Pulse

def signal (P : Pulse X) (x) := P.sample.expect fun i => P.main i x

variable [Zero X]

/-- Budget L for main signal and tiny budget B for spillover. -/
structure Test (P : Pulse X) (h : Concave X) (L B : ℝ) : Prop where
  zero (i) : P.main i 0 = 0
  zero_spill (i) : P.spill i 0 = 0
  cost : P.sample.expect (fun i => (P.main i).bound) ≤ L
  leak (i) : (P.spill i).bound ≤ B
  adds (i) : ∃ f, Adds h (P.main i) f

/-- Combining an input and an output activation achieves expected reserve c. -/
def Cross (P Q : Pulse X) (h v : Concave X) (c : ℝ) : Prop :=
  ∃ χ : ℝ → ℝ → ℝ,
    c ≤ Q.sample.expect (fun j => P.sample.expect (χ j)) ∧
    ∀ j i, ∃ d : DegreePair X, d.HasReserve (χ j i) ∧
      Adds h (fun x => P.main i x + Q.spill j x) d.h ∧
      Adds v (fun x => Q.main j x + P.spill i x) d.v

variable {P : Pulse X} {h v H : Concave X} {L B : ℝ}

theorem Test.nonneg (t : Test P h L B) : 0 ≤ L :=
  (P.sample.expect_nonneg fun i _ => (P.main i).nonneg).trans t.cost

theorem Test.lip (t : Test P h L B) (x y) :
    P.signal x - P.signal y ≤ L * dist x y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t.cost dist_nonneg)
  rw [signal, signal, ← expect_sub, ← expect_mul_const]
  exact expect_mono _ fun i _ => (P.main i).lip x y

theorem Test.lip_spill (t : Test P h L B) (i x y) :
    P.spill i x - P.spill i y ≤ B * dist x y :=
  ((P.spill i).lip ..).trans <| mul_le_mul_of_nonneg_right (t.leak _) dist_nonneg

/-- Mean credit upper bound. -/
theorem bill [CAT0 X] [CompleteSpace X]
    {ι : Type*} {p : FinLaw ι} {I : ι → Pulse X} {Q : Pulse X} {credit : ι → ℝ}
    {R ε : ℝ} {u : X}
    (z : (0:X) ∈ v.dom) (z' : v 0 = 0) (b : 0 < B)
    (ti : ∀ a, Test (I a) h L B) (to_ : Test Q v R B)
    (compat : ∀ a, Cross (I a) Q h v (credit a))
    (avg : Adds h (fun x => p.expect (fun a => (I a).signal x)) H)
    (good : Settled H v u ε) :
    p.expect credit ≤ v u + Q.signal u + ε +
      ((B + R)^2/2 + B * (2*(B + R) + 2*L + dist 0 u)) := by

  let r := p.bind fun a => (I a).sample.map (Prod.mk a)
  have er (f) : r.expect f = p.expect (fun a => (I a).sample.expect (fun i => f (a,i))) := by
    simp only [r, expect_bind, expect_map]

  choose c hc hdraw using compat
  let χ (j) (k : ι × ℝ) := c k.1 j k.2
  have hcredit : p.expect credit ≤ Q.sample.expect (fun j => r.expect (χ j)) := by
    refine (p.expect_mono fun a _ => hc a).trans_eq ?_
    rw [expect_comm]
    simp_rw [er]
    rfl
  choose D hr hh hv using (fun j (k : ι × ℝ) => hdraw k.1 j k.2)
  choose V hV using to_.adds

  -- Centered horizontal fluctuation.
  let δ (k : ι × ℝ) : Increment X := {
    toFun := fun x => (I k.1).main k.2 x - p.expect (fun a => (I a).signal x)
    bound := ((I k.1).main k.2).bound + L
    nonneg := add_nonneg ((I _).main _).nonneg (ti k.1).nonneg
    lip := fun x y => by
      rw [sub_sub_sub_comm, sub_eq_add_neg, neg_sub, add_mul]
      refine add_le_add (Increment.lip ..) ?_
      rw [← expect_sub, dist_comm]
      exact p.expect_le fun a _ => (ti a).lip ..
  }
  have cz (x) : r.expect (fun k => δ k x) = 0 := by
    simp only [er, δ, expect_sub, expect_const, signal, sub_self]
  have hd : r.expect (fun k => (δ k).bound) ≤ 2*L := by
    simp only [er, δ, expect_add, expect_const, two_mul]
    exact add_le_add (p.expect_le fun a _ => (ti a).cost) le_rfl

  have draws (j k) : Bounds (D j k) (χ j k) H v (V j) (δ k) B (Q.main j).bound := by
    have d := (hh j k).dom.trans avg.dom.symm
    have d' := (hv j k).dom.trans (hV j).dom.symm
    have zz := (hv j k).dom.symm ▸ z
    refine ⟨hr j k,zz,?_,d,(hv j k).dom,d',?_,?_,?_⟩
    · rw [(hv j k).val _ zz,z',to_.zero,(ti _).zero_spill,zero_add,zero_add]
    · intro x hx y hy
      rw [(hh j k).val _ hx,(hh j k).val _ hy,avg.val _ (d ▸ hx),avg.val _ (d ▸ hy),
          dist_comm]
      dsimp only [δ]
      linear_combination to_.lip_spill j x y
    · intro x hx y hy
      rw [(hv j k).val _ hx,(hv j k).val _ hy]
      linear_combination (Q.main j).lip x y + (ti k.1).lip_spill k.2 x y
    · intro x hx y hy
      rw [(hv j k).val _ hx,(hv j k).val _ hy,(hV j).val _ (d' ▸ hx),(hV j).val _ (d' ▸ hy)]
      linear_combination (ti k.1).lip_spill k.2 x y

  have endv :
      Q.sample.expect (fun j => r.expect (fun k => (D j k).v u)) ≤
        v u + (Q.signal u + B * dist 0 u) := by
    nth_rw 1 [signal]
    rw [← Q.sample.expect_const (v u), ← Q.sample.expect_const (B * dist 0 u),
      ← expect_add, ← expect_add]
    refine expect_mono _ fun j _ => r.expect_le fun k _ => ?_
    rw [(hv j k).val _ ((hv j k).dom.symm ▸ good.vu)]
    refine add_le_add le_rfl (add_le_add le_rfl ?_)
    simpa only [(ti _).zero_spill,sub_zero,dist_comm u] using (ti k.1).lip_spill k.2 u 0

  have nonneg := Q.sample.expect_nonneg fun j _ => (Q.main j).nonneg
  refine hcredit.trans <| (good.expect_upper _ _ _ _ _ _ _ b _
    (fun j => (Q.main j).nonneg) cz draws).trans ?_
  calc
    _ ≤ v u + (Q.signal u + B * dist 0 u) + ε + (B + R)^2/2 +
        (B + R)*(2*B) + B * (2*L) := by gcongr <;> exact to_.cost
    _ = _ := by ring

end Pulse

end OAI.NumberTheory.Langlands.BlochKato.Pump
