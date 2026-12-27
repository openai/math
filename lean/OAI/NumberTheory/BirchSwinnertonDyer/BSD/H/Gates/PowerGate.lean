module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Power
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Boost
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Cube
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates.Square

@[expose] public section
noncomputable section

/-!
# Power gate

The wire y agrees on a thin band with a p-th power plus p times
a colored correction on a near-balanced input band. Polynomial
overhead. For p=2 no dependence on log input width in the overhead.
 -/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates

variable {W : Type} [CommRing W] [Shop W] [Digits W]

namespace Clock

/-- Polynomial overhead exponent, kept symbolic. -/
def cost (i : ℕ) := (show ∃ n : ℕ, n = 100^i from ⟨_,rfl⟩).choose

omit [Digits W] in
lemma start_read {N} (hN : base W ≤ N) (i) : start N hN i = N ^ cost i := by
  have : cost i = 100^i := (show ∃ n : ℕ, n = 100^i from ⟨_,rfl⟩).choose_spec
  rw [this]; rfl

end Clock

/-- Gate primes. -/
def PrimeChoice (p : ℕ) := p = 2 ∨ p = 3

lemma PrimeChoice.prime {p} (hp : PrimeChoice p) : p.Prime := by
  rcases hp with rfl|rfl <;> decide

omit [Digits W] in
private lemma offer_cube {N h B} (hN : base W ≤ N)
    (hf : Fine h) (hh : 1/N ≤ h)
    (hB : 1 ≤ B) (bl : Real.log B ≤ N) {x : W} (hx : Small x B) :
    Offers N (B^3*N^(Clock.cost 154)) (fun t y => Power 3 h (t x) (t y)) := by
  let M := Clock.start N hN
  have e : M 0 = N := Clock.start_zero ..
  have b : M.Nom 0 B := ⟨hB,by rwa [e]⟩
  have g := (cube_run (b.fits hx) hf (by rwa [e])).buys
  have w : M (0+154) = N ^ Clock.cost 154 := Clock.start_read hN 154
  rw [e,w] at g
  exact g

theorem uniform_power :
    ∃ c : ℕ, ∀ {W : Type} [CommRing W] [Shop W] [Digits W] {p} (_ : PrimeChoice p)
      {N h B}, base W ≤ N → Fine h → 1 / N ≤ h →
      1 ≤ B → (p = 3 → Real.log B ≤ N) →
      ∀ x : W, Small x B →
        Offers N (B^p*N^c) (fun t y => Power p h (t x) (t y)) := by
  refine ⟨max (Knob.exponent+1) (Clock.cost 154), ?_⟩
  intro W _ _ _ p hp N h B hn hf hh hb bl x hx
  have np : 1 ≤ N := le_trans (by norm_num) (Shop.base_ge.trans hn)
  rcases hp with rfl | rfl
  · exact (offer_square hn hf hh hb hx).mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ np (le_max_left _ _)) (by positivity))
  · exact (offer_cube hn hf hh hb (bl rfl) hx).mono (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ np (le_max_right _ _)) (by positivity))

def powerCost := uniform_power.choose

theorem powerGate {p} (hp : PrimeChoice p) {N h B}
    (hN : base W ≤ N) (hf : Fine h) (hh : 1/N ≤ h)
    (hB : 1 ≤ B) (bl : p = 3 → Real.log B ≤ N)
    {x : W} (hx : Small x B) :
    Offers N (B^p*N^powerCost) (fun t y => Power p h (t x) (t y)) :=
  uniform_power.choose_spec hp hN hf hh hB bl x hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Gates
