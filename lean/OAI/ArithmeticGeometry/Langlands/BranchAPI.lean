module

public import OAI.ArithmeticGeometry.Langlands.AinfOrder.BranchDefs
public import OAI.ArithmeticGeometry.Langlands.LetterDefs

/-!
# Global branch API (statement block)

This file states the results on
sheets, moving equations, physical branches and their exact contact calculus.
All here uses elementary algebra of Ainf and number fields, *not* general untilt
theory (the additional bridge will be separate).
-/

@[expose] public section
noncomputable section

namespace OAI.ArithmeticGeometry.Langlands

open NumberTheory.Langlands

open NumberField
open scoped Polynomial
open AinfOrder

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
local notation "A" => AinfC p
local notation "T" => AinfOrder p K

/-- Properties of motion on a sheet at a parameter divisible by some positive scale. -/
structure BoxMotionInfo (S : Set T) (π : 𝓞 K) (e : ℕ) (y : A) : Prop where
  letter : BoxLetter p (motion p S π y)
  off : motion p S π y ∣ (1 - sheetIdem p S)
  dvd_left (a : A) :
    motion p S π y ∣ algebraMap _ _ a ↔ (sheetPoly p S π).eval y ∣ a
  primitive : ∃ u : A, IsUnit u ∧
    (sheetPoly p S π).eval y = (WittVector.teichmuller p (y.coeff 0)) ^ e + p * u
  p_mem {r : ℚ} (h : boxBracket p r ∣ y) :
    (p : T) ∈ boxSlice p (motion p S π y) (e*r)
  match_p {r : ℚ} (h : ‖y.coeff 0‖ = pRad p r) :
    BoxMatch p (motion p S π y) (p : T) (e*r)

/-- Properties of an actual branch. -/
structure BoxBranchInfo (σ : K →+* Cp p) (j : ℤ) : Prop where
  letter : BoxLetter p (branch p σ j)
  dvd (t : T) : branch p σ j ∣ t ↔ eval p σ j t = 0
  eval_le (t : T) : ‖eval p σ j t‖ ≤ 1
  phi (i : ℤ) : Associated (AinfOrder.phi p K i (branch p σ j)) (branch p σ (j-i))
  -- slice and contact
  mem_slice (t : T) (r : ℚ) :
    t ∈ boxSlice p (branch p σ j) r ↔ ‖eval p σ j t‖ ≤ pRad p ((p : ℝ)^j * r)
  match_iff (t : T) (r : ℚ) :
    BoxMatch p (branch p σ j) t r ↔ ‖eval p σ j t‖ = pRad p ((p : ℝ)^j * r)
  match_p : BoxMatch p (branch p σ j) (p : T) ((p : ℚ)^(-j))
  match_diff {τ : K →+* Cp p} {k : ℤ} (hs : sheet p σ j ≠ sheet p τ k) :
    BoxMatch p (branch p σ j) (branch p τ k) 0
  match_exists {τ : K →+* Cp p} {k : ℤ} (h : σ ≠ τ ∨ j ≠ k) :
    ∃ r, BoxMatch p (branch p σ j) (branch p τ k) r
  -- sheets and their idempotents
  sheet_iff (τ : K →+* Cp p) (k : ℤ) (h : j ≤ k) :
    sheet p σ j = sheet p τ k ↔
      ∀ x : 𝓞 K, ‖τ x - (σ x) ^ (p ^ (k-j).toNat : ℕ)‖ < 1
  idem : IsIdempotentElem (sheetIdem p (sheet p σ j))
  isolates (I : Ideal T) (hI : I.IsMaximal) :
    sheetIdem p (sheet p σ j) ∉ I ↔ (I : Set T) = sheet p σ j
  eval_idem_same : eval p σ j (sheetIdem p (sheet p σ j)) = 1
  eval_idem_diff {τ : K →+* Cp p} {k : ℤ} (hs : sheet p σ j ≠ sheet p τ k) :
    eval p σ j (sheetIdem p (sheet p τ k)) = 0
  phi_idem (i : ℤ) :
    AinfOrder.phi p K i (sheetIdem p (sheet p σ j)) = sheetIdem p (sheet p σ (j-i))
  sheet_represent (i : ℤ) : ∃ τ, sheet p τ i = sheet p σ j

/-- Properties on a sheet relative to an integral uniformizer.
The first two match laws give all contacts on a sheet. -/
structure BoxSheetInfo (σ : K →+* Cp p) (j : ℤ) (π : 𝓞 K) (e : ℕ) : Prop where
  match_diff_index {τ : K →+* Cp p} {k : ℤ}
      (hs : sheet p σ j = sheet p τ k) (hne : j ≠ k) :
    BoxMatch p (branch p σ j) (branch p τ k)
      (min ((p : ℚ)^(-j)) ((p : ℚ)^(-k)) / e)
  match_eq_index {τ : K →+* Cp p} (hs : sheet p σ j = sheet p τ j) (r : ℚ) :
    BoxMatch p (branch p σ j) (branch p τ j) r ↔
      ‖σ π - τ π‖ = pRad p ((p : ℝ)^j * r)
  max_diff {τ : K →+* Cp p} (hs : sheet p σ j = sheet p τ j) (x : 𝓞 K) :
    ‖σ x - τ x‖ ≤ ‖σ π - τ π‖
  -- sheet multiplicity, place
  multiplicity (i : ℤ) :
    Nat.card {τ // sheet p τ i = sheet p σ j} = e
  uniform {τ : K →+* Cp p} {k : ℤ} (hs : sheet p σ j = sheet p τ k) :
    Uniform τ π e
  -- equation
  monic : (sheetPoly p (sheet p σ j) π).Monic
  degree : (sheetPoly p (sheet p σ j) π).natDegree = e
  equation (P : A[X]) :
    sheetIdem p (sheet p σ j) * Polynomial.aeval (algebraMap (𝓞 K) _ π) P = 0 ↔
      sheetPoly p (sheet p σ j) π ∣ P
  eis : ∃ U : A[X], IsUnit (U.eval 0) ∧
    sheetPoly p (sheet p σ j) π = Polynomial.X ^ e + (p : A[X]) * U
  generate (t : T) :
    ∃ P : A[X], sheetIdem p (sheet p σ j) * t =
      sheetIdem p (sheet p σ j) * Polynomial.aeval (algebraMap (𝓞 K) _ π) P
  -- moving equation and identification
  motionInfo {y : A} {d : ℚ} (hd : 0 < d) (hy : boxBracket p d ∣ y) :
    BoxMotionInfo (sheet p σ j) π e y
  assoc {y : A} {d : ℚ} (hd : 0 < d) (hy : boxBracket p d ∣ y)
      (hz : (Ainf.thetaIterate p (Cp p) j y : Cp p) = σ π) :
    Associated (motion p (sheet p σ j) π y) (branch p σ j)
  -- vertical digit (y=0)
  digit_dvd (n : ℕ) (x : 𝓞 K) :
    motion p (sheet p σ j) π 0 ^ n ∣ algebraMap _ _ x ↔
      ‖σ x‖ ≤ pRad p ((n : ℝ)/e)
  digit_assoc : Associated (motion p (sheet p σ j) π 0 ^ e)
    ((1 - sheetIdem p (sheet p σ j)) + sheetIdem p (sheet p σ j) * p)

end

/-- Global branch API. Parameter for proof modularity. -/
class BoxBranchAPI : Prop where
  branch {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      (σ : K →+* Cp p) (j : ℤ) :
    BoxBranchInfo σ j
  uniform {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      (σ : K →+* Cp p) : ∃ π e, Uniform σ π e
  sheet {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      {σ : K →+* Cp p} {π : 𝓞 K} {e : ℕ} (h : Uniform σ π e) (j : ℤ) :
    BoxSheetInfo σ j π e
  cover {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      (I : Ideal (AinfOrder p K)) (hI : I.IsMaximal) (j : ℤ) :
    ∃ σ, (I : Set (AinfOrder p K)) = AinfOrder.sheet p σ j
  product (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]
      [Fintype (K →+* Cp p)] (j : ℤ) :
    Associated (∏ σ : K →+* Cp p, AinfOrder.branch p σ j)
      ((p : AinfOrder p K) - boxScale p (AinfOrder p K) ((p : ℚ)^(-j)))
  extension {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]
      {L : Type} [Field L] [NumberField L] (f : K →+* L)
      (σ : K →+* Cp p) (j : ℤ)
      [Fintype {τ : L →+* Cp p // τ.comp f = σ}] :
    Associated (∏ τ : {τ : L →+* Cp p // τ.comp f = σ}, AinfOrder.branch p τ.val j)
      (AinfOrder.map p f (AinfOrder.branch p σ j))

end OAI.ArithmeticGeometry.Langlands
