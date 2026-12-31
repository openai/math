module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.DigitsProfile

/-!
# Laws of reading profiles

`[ProfileAPI]` provides the results in this file. Dot notation on `S : Spectrum p holds`;
e.g. `S.profile_digit`. `[DigitLaws]` from `AlgebraAPI` is independent as an assumption;
to prove `ProfileAPI` one uses it in earnest.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open ArithmeticGeometry.Langlands

open MeasureTheory
open scoped ENNReal RealInnerProductSpace TensorProduct

namespace Reading

/-- Physical and branch readings: scalar facts. -/
class BranchLaws : Prop where
  valid_physical {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
      (y : X → unitBall (Cp p)) : (physical y).Valid
  mem_physical {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
      (y : X → unitBall (Cp p)) (z : X → AinfC p) (d : ℝ) :
    z ∈ (physical y).ball d ↔ Grade
      ((∑ᶠ i, Ainf.theta p (Cp p) (z i) * y i : unitBall (Cp p)) : Cp p) d
  valid_branch {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
      {K : Type} [Field K] [NumberField K]
      (σ : K →+* Cp p) (m) (y : X → AinfOrder p K) :
    (branch σ m y).Valid
  branch_one {p : ℕ} [Fact p.Prime] {X : Type} [Finite X]
      {K : Type} [Field K] [NumberField K]
      (σ : K →+* Cp p) (y : X → AinfOrder p K) (u : X → unitBall (Cp p))
      (h : ∀ i, AinfOrder.eval p σ 0 (y i) = u i) :
    branch σ 1 y = physical u

export BranchLaws (valid_physical mem_physical valid_branch branch_one)
end Reading

namespace Spectrum

variable {p : ℕ} [Fact p.Prime]

open Reading DigitRing

variable {N L : Type} {holds : Book N → Set L → Prop}
  (S : Spectrum p holds)

local notation "R" => AinfC p
local notation "W" t:max => DigitRing p (S.A t)

/-- Evaluating signals. -/
class EvalLaws : Prop where
  evalDigit_const {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (c : R) :
    S.evalDigit t x (fun _ => c) = algebraMap R (W t) c
  evalDigit_comp {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x)
      {Y : Type} [Finite Y] (f : X → Y) (y : Y → R) :
    S.evalDigit t (f ∘ x) y = S.evalDigit t x (y ∘ f)
  evalDigit_indicator {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (u : Set X) :
    S.evalDigit t x (u.indicator 1) = S.digitBit t (x ⁻¹' u)
  evalDigit_mul {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (y y' : X → R) :
    S.evalDigit t x (y * y') = S.evalDigit t x y * S.evalDigit t x y'
  evalDigit_phi {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (i : ℤ) (y : X → R) :
    (phi ^ i) (S.evalDigit t x y) = S.evalDigit t x ((boxPhi p i) ∘ y)
  evalDigit_ghost {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (i : ℤ) (y : X → R) :
    ghost i (S.evalDigit t x y) = S.signal t x
      (fun k => Ainf.thetaIterate p (Cp p) i (y k))

export EvalLaws (evalDigit_const evalDigit_comp evalDigit_indicator evalDigit_mul
  evalDigit_phi evalDigit_ghost)

class ProfileLaws : Prop where
  /-- Agreement with digit profiles (key compatibility). -/
  profile_digit {X : Type} [Finite X]
      (a t) (x : L → X) (k : ℕ) (y : X → R) (q) :
    S.profile a t x (digit k y) q = S.digitProfile a k (S.evalDigit t x y) q
  /-- Physical depth and untilt cell tests. -/
  physical_cell {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (a) (y : X → unitBall (Cp p))
      (c : Cell Plane) (d : ℝ) :
    Grade ((S.cuts t a).proj c (S.signal t x (fun i => y i))) d ↔
    ∀ q ∈ c, ENNReal.ofReal d ≤ S.profile a t x (physical y) q
  /-- Branch cell criterion at scalar depths in the value group. -/
  branch_cell {X : Type} [Finite X]
      {K : Type} [Field K] [NumberField K] (σ : K →+* Cp p) (m)
      (y : X → AinfOrder p K) (a t) (x : L → X) (c : Cell Plane) (r : ℚ) :
    let I := boxSlice p ((AinfOrder.branch p σ 0)^m) r
    (∑ᶠ i, Ideal.Quotient.mk I (y i) ⊗ₜ[R] ((S.digitCuts t a).proj c (S.weigh t x i))) = 0 ↔
    ∀ q ∈ c, ENNReal.ofReal (r * Real.log p) ≤ S.profile a t x (branch σ m y) q
  profile_comp {X : Type} [Finite X]
      {Y : Type} [Finite Y] {t} {x : L → X} (hx : Bits holds (0,t) x)
      (a) (f : X → Y) {r : Reading p Y} (hr : r.Valid) (q) :
    S.profile a t (f ∘ x) r q = S.profile a t x (r.pull f) q
  profile_transport {X : Type} [Finite X]
      {s t} {x : L → X} (hs : Bits holds (0,s) x) (ht : Bits holds (0,t) x)
      (a) {r : Reading p X} (hr : r.Valid) (d : ℝ) (q) :
    ENNReal.ofReal d ≤ S.profile a s x r q ↔
    ENNReal.ofReal (d - (t-s)*q.im) ≤ S.profile a t x r q
  /-- A second record supplies a full baseline. -/
  baseline {X : Type} [Finite X]
      {a t} {x : L → X} (hx : Bits holds (0,t) x) {v}
      (hx' : Bits holds ((a : Apt N).atTime t v) x) (q) :
    (S.capacity a t x q).Baseline ⟪v,q⟫
  /-- Recovering records from depth. -/
  bits_iff {X : Type} [Finite X]
      {t} {x : L → X} (hx : Bits holds (0,t) x) (a : Apt N) (v) :
    Bits holds (a.atTime t v) x ↔ ∀ (y : X → R) q,
      ENNReal.ofReal ⟪v,q⟫ ≤ S.profile a t x (digit 1 y) q
  profile_lsc {X : Type} [Finite X]
      (a t) (x : L → X) {r : Reading p X} (hr : r.Valid) :
    LowerSemicontinuous (S.profile a t x r)
  profile_glue {X : Type} [Finite X]
      {a t} {x : L → X} {r : Reading p X} (hr : r.Valid)
      {f} (hf : IsDepth f)
      (h : ∀ᵐ q ∂Λ Plane, ENNReal.ofReal (f q) ≤ S.profile a t x r q) :
    ∀ q, q ≠ 0 → ENNReal.ofReal (f q) ≤ S.profile a t x r q
  capacity_usc {X : Type} [Finite X]
      (a t) (x : L → X) (U) :
    UpperSemicontinuous (fun q => S.capacity a t x q U)

export ProfileLaws (profile_digit physical_cell branch_cell profile_comp profile_transport
  baseline bits_iff profile_lsc profile_glue capacity_usc)

end Spectrum

/-- Block: reading and profile laws. -/
class ProfileAPI : Prop where
  reading : Reading.BranchLaws
  eval : ∀ {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds), S.EvalLaws
  laws : ∀ {p : ℕ} [Fact p.Prime] {N L : Type} {holds : Book N → Set L → Prop}
    (S : Spectrum p holds), S.ProfileLaws

attribute [instance] ProfileAPI.reading ProfileAPI.eval ProfileAPI.laws

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
