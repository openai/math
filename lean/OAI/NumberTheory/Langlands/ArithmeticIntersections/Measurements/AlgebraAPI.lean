module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitRing.Residue
public import OAI.ArithmeticGeometry.Langlands.AinfBoxDefs

/-!
# Digit algebra laws

P1 measurements:W. Proof interface: assumptions on the **defined** digit algebra,
to be discharged in Closure. Ring laws include grading, ghost maps, idempotent
lifts, a finite equational criterion for flatness, and grade tests by finite ghost
approximations as used in pricing. Spectral laws include cell glueing, transport
of profiles between two times, a guarded product rule and the copying theorem
(in single-bit form).

Depth and profile are unscaled (logarithmic units); bracket parameters in `boxBracket`
are rational multiples of log p. Profile is always augmented at zero.

-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open MeasureTheory
open scoped ENNReal RealInnerProductSpace TensorProduct

/-- Equational flatness on modules killed by some power of p, used in lieu of flatness
of completed fibers. Every vanishing sum `∑ xᵢ ⊗ yᵢ` vanishes trivially. -/
def DigitFlat (p : ℕ) (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] : Prop :=
  ∀ {ι M : Type} [Fintype ι] [AddCommGroup M] [Module R M] (n : ℕ)
    (x : ι → M) (y : ι → S), (∀ z : M, (p : R)^n • z = 0) →
    (∑ i, x i ⊗ₜ[R] y i) = 0 →
    ∃ (k : ℕ) (a : ι → Fin k → R) (t : Fin k → S),
      (∀ i, y i = ∑ j, a i j • t j) ∧ ∀ j, ∑ i, a i j • x i = 0

/-- Ghost polynomials on z give g through the requested precisions. -/
def GhostTest (p : ℕ) {A : Type*} [NormedCommRing A]
    (k : ℕ) (z g : ℕ → A) : Prop :=
  ∀ i < k, Grade
    (g i - ∑ j ∈ Finset.range (i+1), (p : A)^j * z j ^ (p ^ (i-j)))
    (((i : ℝ)+1) * Real.log p)

/-- Scalar stage calculation, in particular translating input parameters
of measurements:W:input to ghost tests. -/
def ScalarGhostTest : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (x : AinfC p) (h k : ℕ) (z : ℕ → Cp p),
    GhostTest p k z (fun i => Ainf.thetaIterate p (Cp p) ((i : ℤ)-h) x) ↔
      ∀ i < k, Grade (z i - (x.coeff i).val.val h) (Real.log p)

namespace DigitRing

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]

variable (p A)

local notation "R" => DigitRing p A

/-- Algebraic laws. -/
class Laws : Prop where
  -- Ghosts and Frobenius
  ghost_ext {x y : R} (h : ∀ i, ghost i x = ghost i y) : x = y
  ghost_idem (i : ℤ) {x : A} (hx : IsIdempotentElem x) :
    ghost i (idem p x) = x
  ghost_algebraMap (i : ℤ) (x : AinfC p) :
    ghost i (algebraMap _ R x) =
      algebraMap (Cp p) A (Ainf.thetaIterate p (Cp p) i x)
  phi_algebraMap (i : ℤ) (x : AinfC p) :
    (phi ^ i) (algebraMap _ R x) = algebraMap _ R (boxPhi p i x)
  phi_mod (x : R) : (p : R) ∣ phi x - x ^ p
  -- Depth
  depth_add (k : ℕ) (x y : R) :
    min (depth k x) (depth k y) ≤ depth k (x + y)
  depth_mul (k : ℕ) (x y : R) :
    depth k x + depth k y ≤ depth k (x * y)
  depth_anti {k l : ℕ} (h : k ≤ l) (x : R) :
    depth l x ≤ depth k x
  depth_eq_top (k : ℕ) (x : R) :
    depth k x = ∞ ↔ (p : R)^k ∣ x
  depth_p_mul (k : ℕ) (x : R) :
    depth (k+1) ((p : R)*x) = depth k x
  depth_phi_zpow (k : ℕ) (i : ℤ) (x : R) :
    depth k ((phi ^ i) x) = ENNReal.ofReal ((p : ℝ)^i) * depth k x
  depth_bracket (k : ℕ) (r : ℚ) (x : R) :
    depth k (boxBracket p r • x) =
      ENNReal.ofReal (r * Real.log p) + depth k x
  depth_rect (k : ℕ) (r : ℚ) (x : R) :
    ENNReal.ofReal (r * Real.log p) ≤ depth k x ↔
      x ∈ (boxRect p k r).map (algebraMap _ R)
  grade_theta_iff (r : ℚ) (x : R) :
    Grade (theta x) (r * Real.log p) ↔
      x ∈ (boxPair ((p : AinfC p) - boxBracket p 1) (boxBracket p r)).map (algebraMap _ R)
  grade_theta (k : ℕ) {x : R} {b : ℝ} (hb : b ≤ k * Real.log p)
      (h : ENNReal.ofReal b ≤ depth k x) :
    Grade (theta x) b
  depth_gain (k : ℕ) {x : R} {b : ℝ} (hb : b ≤ k * Real.log p)
      (hg : Grade (theta x) b) (h : ENNReal.ofReal (b - Real.log p) ≤ depth k x) :
    ENNReal.ofReal b ≤ depth 1 x
  -- Stage test (the individual integrality of z needn't be assumed)
  depth_ghostTest {h k : ℕ} {x : R} {z : ℕ → A} {b : ℝ}
      (hb : ∀ i : ℕ, i < k → (p : ℝ) ^ ((i : ℤ)-h) * b ≤ Real.log p)
      (hz : GhostTest p k z (fun i => ghost ((i : ℤ)-h) x)) :
    ENNReal.ofReal b ≤ depth k x ↔
      ∀ i < k, Grade (z i) ((p : ℝ)^((i : ℤ)-h) * b)
  -- Flatness and J
  flat : DigitFlat p (AinfC p) R
  residue_eq_zero (x : R) : residue x = 0 ↔ ∀ k, 0 < depth k x
  dvd_residue (k : ℕ) (x : R) :
    (p : Residue p A)^k ∣ residue x ↔ 0 < depth k x

export Laws (ghost_ext ghost_idem ghost_algebraMap phi_algebraMap phi_mod depth_add depth_mul
  depth_anti depth_eq_top depth_p_mul depth_phi_zpow depth_bracket depth_rect grade_theta_iff
  grade_theta depth_gain depth_ghostTest flat residue_eq_zero dvd_residue)

end DigitRing

/-- Affine polyhedral guard (maximum over finitely many affine functions). -/
def PolyGuard {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : E → ℝ) : Prop :=
  ∃ (s : Finset (E × ℝ)) (hs : s.Nonempty),
    ∀ q, g q = s.sup' hs fun x => ⟪x.1,q⟫ + x.2

namespace DigitCutData
open DigitRing

variable {p : ℕ} [Fact p.Prime] {A : Type 1} [NormedCommRing A]
  [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
  [CompleteSpace A] [IsUltrametricDist A]
variable {E : Type} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (S : DigitCutData p E A)

/-- Ghost characterization of cuts. -/
class CutsLaws : Prop where
  ghost_proj (c : Cell E) (i : ℤ) (x : DigitRing p A) :
    ghost i ((S.digitCuts).proj c x) =
      (S.cuts).proj (Cell.dilate ((p : ℝ)^i) c) (ghost i x)

export CutsLaws (ghost_proj)

/-- Local laws. -/
class LocalLaws : Prop where
  digit_glue {k : ℕ} {x : DigitRing p A}
      {c : Cell E} {b : ℝ≥0∞}
      (h : ∀ᵐ q : E ∂volume, q ∈ c → b ≤ S.digitProfile k x q)
      (h₀ : c.IsCentral → b ≤ S.digitProfile k x 0) :
    b ≤ depth k ((S.digitCuts).proj c x)

export LocalLaws (digit_glue)

/-- A targeted form of the product rule, sufficient e.g. to show that
linear lower bounds on profiles are multiplicatively stable. -/
class GuardLaw : Prop where
  guard_mul {k : ℕ} {x y : DigitRing p A}
      {q : E} {b : ℝ} {g : E → ℝ} (hg : PolyGuard g)
      (hx : ∀ z, ENNReal.ofReal (b - g (q-z)) ≤ S.digitProfile k x z)
      (hy : ∀ z, ENNReal.ofReal (min b (g z)) ≤ S.digitProfile k y z) :
    ENNReal.ofReal b ≤ S.digitProfile k (x*y) q

export GuardLaw (guard_mul)

class IdemLaw : Prop where
  profile_of_idem {v : E} {x : DigitRing p A}
      (hx : IsIdempotentElem x)
      (h : ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile 1 x q)
      (k : ℕ) (q : E) :
    ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile k x q

export IdemLaw (profile_of_idem)

class Laws : Prop extends S.CutsLaws, S.LocalLaws, S.GuardLaw, S.IdemLaw

end DigitCutData

namespace Spectrum
open DigitRing

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)

class TransportLaw : Prop where
  digit_transport {s t : ℝ} {a : Apt N} {x : DigitRing p (S.A s)}
      {y : DigitRing p (S.A t)} (h : S.digitRel a x y)
      (k : ℕ) (q : Plane) (b : ℝ) :
    ENNReal.ofReal b ≤ S.digitProfile a k x q ↔
      ENNReal.ofReal (b - (t-s)*q.im) ≤ S.digitProfile a k y q

export TransportLaw (digit_transport)

/-- Digit value of the bit, used for held bits only. -/
def digitBit (t : ℝ) (u : Set L) :=
  idem p (S.bit t u)

class CopyLaw : Prop where
  digit_copy {t : ℝ} (a : Apt N) (v : Plane) {u : Set L} (hu : holds (0,t) u) :
    holds (a.atTime t v) u ↔
      ∀ q, ENNReal.ofReal ⟪v,q⟫ ≤ S.digitProfile a 1 (S.digitBit t u) q

export CopyLaw (digit_copy)

end Spectrum

namespace Spectrum

variable {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)

/-- Package the spectral laws for each spectrum. -/
class Laws : Prop extends S.TransportLaw, S.CopyLaw

end Spectrum

/-- Interface aggregating algebraic and spectral laws. -/
class DigitLaws : Prop where
  scalarGhostTest : ScalarGhostTest
  ring : ∀ (p : ℕ) [Fact p.Prime] (A : Type 1) [NormedCommRing A]
    [NormedAlgebra (Cp p) A] [NormPowClass A] [NormOneClass A]
    [CompleteSpace A] [IsUltrametricDist A], DigitRing.Laws p A
  cuts : ∀ {p : ℕ} [Fact p.Prime]
    {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {A : Type 1} [NormedCommRing A] [NormedAlgebra (Cp p) A]
    [NormPowClass A] [NormOneClass A] [CompleteSpace A] [IsUltrametricDist A]
    (S : DigitCutData p E A), S.Laws
  spectrum : ∀ {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds), S.Laws

attribute [instance] DigitLaws.cuts DigitLaws.ring DigitLaws.spectrum

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
