module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Hue
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Weight
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Cost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Live

/-!
# Étale candles, and the interpolation assertion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

open Brand

section
variable (V : Hue p) {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
  [IsUltrametricDist R] [CompleteSpace R]

abbrev Hue.et (w : R) (h : ‖w‖ < 1) := V.c.et w h
abbrev Hue.live (w : R) (h : ‖w‖ < 1) := (V.et w h).liveTrio

end

/-- A coherent system of Galois models. -/
structure Wire (V : Hue p) (b : Branch p) where
  I : Tracks
  light {R : Type} [NormedCommRing R] [NormedAlgebra ℚ_[p] R]
    [IsUltrametricDist R] [CompleteSpace R] [NormOneClass R]
    (n : ℤ) (hn : On b n) (w : R) (hw : ‖w‖ < 1) :
    Candle I ((V.atT n).live w hw)
  burn {R S : Type}
    [NormedCommRing R] [NormedAlgebra ℚ_[p] R] [IsUltrametricDist R]
    [CompleteSpace R] [NormOneClass R]
    [NormedCommRing S] [NormedAlgebra ℚ_[p] S] [IsUltrametricDist S]
    [CompleteSpace S] [NormOneClass S]
    {n m : ℤ} {w : R} {w' : S} {hw : ‖w‖ < 1} {hw' : ‖w'‖ < 1}
    (hn : On b n) (hm : On b m)
    (σ : R →A[ℚ_[p]] S) (hs : σ (shift p n w) = shift p m w')
    (f : CRep.SHom σ.toRingHom ((V.atT n).et w hw) ((V.atT m).et w' hw'))
    (hf : ∀ x i, f x i = σ (x i)) :
    Nonempty ((light n hn w hw).Map (light m hm w' hw') f.live)

def fact (p : Nat.Primes) (n : ℕ) : ℚ_[p] :=
  ((n-1).factorial : ℚ_[p]) * (n.factorial : ℚ_[p])

/-- Inverse of gamma. The negative range uses signed reciprocal. -/
def step (p : Nat.Primes) (n : ℤ) : ℚ_[p] :=
  if n < 0 then -(fact p n.natAbs)⁻¹ else fact p n.natAbs

lemma fact_ne (p : Nat.Primes) (n : ℕ) : fact p n ≠ 0 :=
  mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

lemma step_ne (p : Nat.Primes) (n : ℤ) : step p n ≠ 0 := by
  unfold step
  split <;> simp [fact_ne]

lemma step_pos (p : Nat.Primes) (n : ℕ) : step p n = fact p n := by simp [step]

lemma step_neg (p : Nat.Primes) (n : ℕ) (h : 0 < n) :
    step p (-n) = -(fact p n)⁻¹ := by simp [step,h]

/-- Both Euler factors, P' over P. -/
def ratio (V : Hue p) (a : ℚ_[p]) : ℚ_[p] :=
  (euler (V.V.tateDual p)).eval a⁻¹ / (euler V.V).eval a

lemma ratio_ne (V : Hue p) {a} (h : Regular V.V a) : ratio V a ≠ 0 := div_ne_zero h.2 h.1

abbrev Target (b : Branch p) := {n : ℤ // On b n ∧ Reg n}

namespace Wire

variable {V : Hue p} {b : Branch p} (W : Wire V b)

def origin (n : ℤ) (hn : On b n) (x : (V.atT n).Frame) : ℚ_[p] :=
  cost (W.light n hn (0 : ℚ_[p]) (by simp)) (x.map (V.atT n).c.etHere)

/-- Inverse determinant-frame coordinate prescribed by de Rham interpolation. -/
def y (x : V.Frames) (f : ℤ) (n : Target b) : ℚ_[p] :=
  W.origin n n.property.1 (x.x n n.property.2) *
    ratio (V.atT n) 1 * step p n * (p : ℚ_[p]) ^ ((n : ℤ) * f)

end Wire

/-- Rational inverse-det frame with integer slope and p-valuation k. -/
structure Sail {V : Hue p} {b : Branch p} (W : Wire V b) (x : V.Frames) where
  f : ℤ
  k : ℤ
  u : (Λ p)ˣ
  agrees (n : Target b) : W.y x f n = (p : ℚ_[p])^k * ev p n u

/-- Rational Λ-frame principle. -/
def Interpolation (p : Nat.Primes) : Prop :=
  ∀ (V : Hue p) (_ : V.Nice) (b : Branch p) (W : Wire V b) (x : V.Frames),
    Nonempty (Sail W x)

lemma Target.two (b : Branch p) : ∃ i j : Target b, 2 ≤ i.val ∧ i.val < j.val := by
  obtain ⟨i, hi, ha⟩ := exists_on b 1
  obtain ⟨j, hj, hb⟩ := exists_on b i
  exact ⟨⟨i, hi, .inl (by omega)⟩, ⟨j, hj, .inl (by omega)⟩, ha, hb⟩

lemma Wire.y_zero {V : Hue p} {b : Branch p} (W : Wire V b)
    (x : V.Frames) (f : ℤ) (n : Target b) :
    W.y x f n = W.y x 0 n * (p : ℚ_[p]) ^ ((n:ℤ)*f) := by simp [y]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
