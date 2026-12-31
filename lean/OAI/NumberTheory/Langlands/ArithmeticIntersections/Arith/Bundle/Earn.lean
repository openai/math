module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.PayBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Gains from imposing conditions on varying cuts

For `transfer:successive`. We specify gains on *all* cuts below an envelope
to get a rule for composing gains.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle

open Filter
open scoped Topology

variable {R : Arith}

/-- Latitude: lower bound on `degree + ξ * rank` using approximants. -/
def Earns (A : R.Bundle) (ξ : ℝ) (Y : ℝ → A.Cut) (p : ℝ → ℝ) : Prop :=
  A.Pays Y (fun n => p n - ξ * rk (Y n))

/-- Intersecting with `S` gains enough to cover the latitude of the rank loss,
less a cost. For starting cuts within a given envelope `E`. -/
def Gain (A : R.Bundle) (ξ : ℝ) (E S : ℝ → A.Cut) (cost : ℝ → ℝ) : Prop :=
  ∀ ⦃Y : ℝ → A.Cut⦄ ⦃p : ℝ → ℝ⦄, Y ≤ E → A.Earns ξ Y p →
    A.Earns ξ (fun n => Y n ⊓ S n) (fun n => p n - cost n)

variable {A : R.Bundle} {ξ : ℝ} {E E' S S' Y : ℝ → A.Cut} {p q : ℝ → ℝ}

namespace Gain

lemma restrict (h : A.Gain ξ E S p) (he : E' ≤ E) : A.Gain ξ E' S p :=
  fun _ _ hy => h (hy.trans he)

lemma top : A.Gain ξ E (fun _ => ⊤) (fun _ => 0) := by
  intro _ _ _ h
  simpa only [inf_top_eq, sub_zero]

lemma inf (h : A.Gain ξ E S p) (h' : A.Gain ξ E S' q) :
    A.Gain ξ E (fun n => S n ⊓ S' n) (fun n => p n + q n) := by
  intro Y r hy hr
  simpa only [inf_assoc, sub_add_eq_sub_sub] using h' (fun n => inf_le_left.trans (hy n)) (h hy hr)

lemma finite {ι : Type*} {s : Finset ι} {S : ι → ℝ → A.Cut} {p : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, A.Gain ξ E (S i) (p i)) :
    A.Gain ξ E (fun n => s.inf fun i => S i n) (fun n => ∑ i ∈ s, p i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.sum_empty]
    exact top
  | @insert i s his ih =>
    simp only [Finset.inf_insert, Finset.sum_insert his]
    exact (h _ (Finset.mem_insert_self ..)).inf (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Gain

lemma Earns.exact_of (h : ∀ n, A.Rational (Y n)) :
    A.Earns ξ Y (fun n => (A.d (Y n)).toReal + ξ * rk (Y n)) :=
  Pays.exact_of (.of_forall fun n => by simp [(h n).d_eq])

lemma Earns.rank (h : A.Earns ξ Y p) (hA : A.Neutral) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, p n - ε ≤ ξ * rk (Y n) := by
  filter_upwards [h ε hε] with n hn
  obtain ⟨Z, _, hz⟩ := hn
  linarith [EReal.coe_nonpos.mp (hz.trans (hA.nonpos Z))]

lemma Earns.represent (h : A.Earns ξ Y p) :
    ∃ Z : ℝ → A.Cut, ∃ e : ℝ → ℝ, (∀ n, A.Rational (Z n)) ∧
      Tendsto (fun n => dist (Y n) (Z n)) atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n, p n - e n ≤ (A.d (Z n)).toReal + ξ * rk (Z n) := by
  obtain ⟨Z, e, hd, he, hz⟩ := h.exists_approx
  have hr (n) : A.Rational (Z n) :=
    d_ne_bot.mp ((EReal.bot_lt_coe _).trans_le (hz n)).ne'
  refine ⟨Z, fun n => e n + ξ * (rk (Y n) - rk (Z n)), hr, hd, ?_, ?_⟩
  · have ha : Tendsto (fun n => rk (Y n) - rk (Z n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using! hd.neg) hd
        (fun n => (abs_le.mp (abs_rk_sub_le_rdist _ _)).1)
        (fun n => (abs_le.mp (abs_rk_sub_le_rdist _ _)).2)
    simpa using he.add (ha.const_mul ξ)
  · intro n
    specialize hz n
    rw [(hr n).d_eq, EReal.coe_le_coe_iff] at hz
    rw [(hr n).d_eq, EReal.toReal_coe]
    linarith

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
