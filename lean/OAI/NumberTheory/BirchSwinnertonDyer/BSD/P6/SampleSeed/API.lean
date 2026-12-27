module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.SeedAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.APIImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.Pot

/-!
# Interpolation theorem for elliptic, Tate and Gaussian samples
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed

open CategoryTheory Common P4 Interpolation P5

variable (Y : SampleSeed) (B : Basin) {S : Finset Nat.Primes} (hs : Y.Here S)

open Filter in
lemma eventually_here : ∀ᶠ S in atTop, Y.Here S :=
  eventually_guarded.and Y.eventually_supports

/-- Use S itself if guarded. Otherwise use an auxiliary set. -/
lemma fallback (h : Y.Supports S) {A : Prop} (k : ∀ T, Y.Here T → A) : A := by
  by_cases e : Guarded S
  · exact k S ⟨e,h⟩
  obtain ⟨T,ht⟩ := Y.eventually_here.exists
  exact k T ht

include hs

lemma restores_coeff (X : Primary) (e : X.obj ≅ Y.coeff) :
    Restores B S X Y.euler Y.exponent (Y.pot B S) := by
  exact (Y.interpolation B hs).1 X e

open Filter
open scoped Topology

lemma ratio_pos {n : ℕ} (hn : 0 < n) :
    0 < ratio (Y.pot B S) Y.euler n := by
  exact (Y.interpolation B hs).2.1 n hn

lemma ratio_tendsto : Tendsto (ratio (Y.pot B S) Y.euler) atTop (𝓝 1) := by
  exact (Y.interpolation B hs).2.2.1

lemma ratio_of_realizes (h : Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1))
    {n : ℕ} (hn : 0 < n) :
    ratio (Y.pot B S) Y.euler n = 1 := by
  exact (Y.interpolation B hs).2.2.2.1 h n hn

lemma realizes_of_ratio (h : BoundedDenom (ratio (Y.pot B S) Y.euler)) :
    Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1) := by
  exact (Y.interpolation B hs).2.2.2.2 h

open MeasureTheory in
lemma restore_coeff (X : Primary) (e : X.obj ≅ Y.coeff) (hx : Entry S X) :
    restore Y.euler (sectionPotential B S hs.1 X hx) S =ᵐ[volume] Y.pot B S :=
  (Y.restores_coeff B hs X e).picks.choose_spec.choose_spec

lemma q_pos {n : ℕ} (hn : 0 < n) : 0 < Y.q B S n :=
  mul_pos (Y.ratio_pos B hs hn) (Real.exp_pos _)

lemma realizes_pow (a k : ℕ) (hk : 0 < k)
    (h : ∀ᶠ n in atTop, ∃ i : ℤ, Y.q B S (a+k*n) = (2:ℝ)^i) :
    Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1) := by
  let g n := (Y.w n : ℝ) * B.degree (GS.Gm ℚ)
  apply Y.realizes_of_ratio B hs
  refine BoundedDenom.binary (Y.ratio_tendsto B hs) g a k hk (g k - g 0) ?_ h
  intro n
  unfold g
  cases Y <;> simp only [w] <;> push_cast <;> ring

variable (hd : B.degree (GS.Gm ℚ) = 0)
include hd

omit hs in
lemma q_of_degree_zero : Y.q B S = ratio (Y.pot B S) Y.euler := by
  funext n
  simp [q,hd]

lemma q_of_realizes (h : Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1)) {n : ℕ} (hn : 0 < n) :
    Y.q B S n = 1 := by
  rw [Y.q_of_degree_zero B hd]
  exact Y.ratio_of_realizes B hs h hn

lemma realizes (h : BoundedDenom (Y.q B S)) :
    Realizes (Y.pot B S) Y.euler.L (Y.exponent + 1) :=
  Y.realizes_of_ratio B hs ((Y.q_of_degree_zero B hd) ▸ h)

lemma q_eq_one (h : BoundedDenom (Y.q B S)) {n : ℕ} (hn : 0 < n) :
    Y.q B S n = 1 :=
  Y.q_of_realizes B hs hd (Y.realizes B hs hd h) hn

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed
