module

public import OAI.ArithmeticGeometry.Langlands.Pack.Prime
public import OAI.ArithmeticGeometry.Langlands.Pack.Box

/-!
# Transfer interface

Three geometric transfer results used by scalar arithmetic, here specified as
properties of a sequence.

* `Transfer`: band to powers (Paper 9 pos:hz:transfer strengthening Paper 7
  G:ratio; Paper 8 tile propagation).
* `Chain`: short-to-long transfer by the squared triangle argument. Hypotheses
  convert all of the desired height estimates exactly into small box
  expansion.
* For the more precise asymmetric integrality test, see separate API.
-/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.Pack
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands NumberTheory.Langlands
open Filter

variable {K : Type} [NormedField K]

/-- Symmetric small test at fine depth `4m`. -/
def Near (b : Box K) (cost : ℝ) (x : K) : Prop :=
  b.Small (4*b.m) cost x b.carrier

/-- Symmetric lower witness test at fine depth `4m`. -/
def Thin (b : Box K) (cost : ℝ) (x : K) : Prop :=
  b.Thin (4*b.m) cost x b.carrier

/-- Asymptotically admissible transfer problem at log-time T. -/
structure Ready {I : Type} (U : UFrame I) (T : I → ℝ) (B : I → Box K) : Prop where
  big : Huge (U.cls T)
  valid : ∀ᶠ i in U.f, (B i).Valid
  time : U.cls T ≺ₙ U.cls (fun i ↦ (B i).m)
  slack : U.cls (fun i ↦ (B i).err) ≺ₙ U.cls (fun i ↦ (B i).m)

/-- Prime interval used as source for power transfer. -/
def source (T : ℝ) : Finset Nat.Primes := band (T/8) (3*T/4)

/-- Uniformly on the source band outside exceptions of mass o(T), for
some cost o(m). -/
def OnBand {I : Type} (U : UFrame I) (T : I → ℝ) (B : I → Box K)
    (s : Seq K) (P : Box K → ℝ → K → Prop) : Prop :=
  ∃ (exc : I → Finset Nat.Primes) (cost : I → ℝ),
    U.cls (fun i ↦ mass (exc i)) ≺ₙ U.cls T ∧
    U.cls cost ≺ₙ U.cls (fun i ↦ (B i).m) ∧
    ∀ᶠ i in U.f, ∀ p ∈ source (T i), p ∉ exc i → P (B i) (cost i) (s p 1)

/-- Qualitative band→powers transfer. -/
def Transfer (s : Seq K) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (B : I → Box K),
    Ready U T B → OnBand U T B s Near →
    ∀ (p : I → Nat.Primes) (j : I → ℕ),
      (∀ᶠ i in U.f, InRange (T i) (p i) (j i)) →
      ∃ cost : I → ℝ, U.cls cost ≺ₙ U.cls (fun i ↦ (B i).m) ∧
        ∀ᶠ i in U.f, Thin (B i) (cost i) (s (p i) (j i))

/-- Short cutoff. -/
def cutoff (T : ℝ) : ℝ := Real.log T ^ 8

/-- Squared-triangle transfer. Use gap cutoff/10 as chaining step
when constructing the move. Result on the band suffices since
the scalar arithmetic will already know robust height. -/
def Chain (s : Seq K) : Prop :=
  ∀ (I : Type) (U : UFrame I) (T : I → ℝ) (B : I → Box K),
    Ready U T B →
    Moderate (U.cls T) (U.cls (fun i ↦ (B i).m)) →
    ∀ c : I → ℝ, U.cls c ≺ₙ U.cls (fun i ↦ (B i).m * cutoff (T i) / T i) →
      (∀ᶠ i in U.f, (B i).err ≤ c i ∧
        ∀ p ∈ band 0 (cutoff (T i)), Near (B i) (c i) (s p 1)) →
      OnBand U T B s Thin

end OAI.ArithmeticGeometry.Langlands.Pack
