module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Coset
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Setup for the theta integral

This file contains the main definitions. The condition `Peals` specifies
the harmonicity and logarithmic singularities of the Green function.
The diagonal theta kernel `diag` is used to evaluate it at the CM point `cm`.
-/

@[expose] public section
noncomputable section

set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Filter Asymptotics Set MeasureTheory UpperHalfPlane
open CongruenceSubgroup
open scoped Topology ComplexConjugate ModularForm MatrixGroups Manifold Real
local notation "ii" => Complex.I

abbrev grp := Gamma0 32

def deck : SL(2,ℤ) := ⟨!![1, 0; 16, 1], by simp [Matrix.det_fin_two]⟩

def root : ℂ := (-1 + ii * Real.sqrt 7) / 2

theorem root_re : root.re = -1/2 := by simp [root]

theorem root_im : root.im = Real.sqrt 7 / 2 := by simp [root]

theorem root_sq : root^2 + root + 2 = 0 := by
  have : Real.sqrt 7 ^2 = 7 := Real.sq_sqrt (by norm_num)
  apply Complex.ext <;> simp [pow_two, root_im, root_re] <;> nlinarith

def eta : ℂ := -6 - root

theorem eta_im_neg : eta.im < 0 := by
  simp [eta, root_im]

theorem eta_ne_zero : eta ≠ 0 := fun h => eta_im_neg.ne (by rw [h]; rfl)

def cm : ℍ :=
  ⟨eta⁻¹, by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.mpr eta_im_neg) (Complex.normSq_pos.mpr eta_ne_zero)⟩

theorem coe_cm : (cm : ℂ) = eta⁻¹ := rfl

/-- Standard representatives of the Hecke list. -/
def nbr {p : ℕ} [NeZero p] (i : Hecke.Idx p) (v : ℍ) : ℍ :=
  (Hecke.Delta.rat (Hecke.rep i)).real • v

theorem nbr_none {p : ℕ} [NeZero p] (v : ℍ) :
    (nbr (p := p) none v : ℂ) = p * v := by simp [nbr, Hecke.vMat_smul]

theorem nbr_some {p : ℕ} [NeZero p] (j : ZMod p) (v : ℍ) :
    (nbr (some j) v : ℂ) = ((v : ℂ) + j.val) / p := by
  simp only [nbr, Hecke.rat_some, Hecke.uMat_smul, Rat.cast_natCast]

/-! ## Calculus

We use the differential operators D=2i∂, B=−2i∂bar.
-/

open ContinuousLinearMap in
def stroke : ℂ × ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  (2*ii)⁻¹ •
    ((fst ℝ ℂ ℂ).smulRight (ContinuousLinearMap.id ℝ ℂ) -
     (snd ℝ ℂ ℂ).smulRight Complex.conjCLE.toContinuousLinearMap)

theorem stroke_apply (d b w : ℂ) : stroke (d,b) w = (d * w - b * conj w) / (2*ii) := by
  simp [stroke, div_eq_inv_mul]

/-- Real differentiability with given D and B. -/
def Writes (f : ℍ → ℂ) (z : ℍ) (d b : ℂ) : Prop :=
  HasFDerivAt (f ∘ ofComplex) (stroke (d,b)) z

/-- C¹ with given D and B. -/
structure Drawn (f d b : ℍ → ℂ) : Prop where
  writes : ∀ z, Writes f z (d z) (b z)
  up : Continuous d
  down : Continuous b

/-- C¹ with given B. -/
def Draws (f b : ℍ → ℂ) : Prop := ∃ d, Drawn f d b

theorem Drawn.draws {f d b} (h : Drawn f d b) : Draws f b := ⟨_,h⟩

/-! ## Green inputs -/

def Key (m : ℕ) : Prop := m = 5 ∨ m = 13

theorem Key.prime {m} (h : Key m) : Nat.Prime m := by
  rcases h with rfl|rfl <;> decide

def echo (m : ℕ) (z : ℍ) : ℂ := (Function.Periodic.qParam 1 z ^ m)⁻¹

def principal (z : ℍ) : ℂ := 7 * echo 5 z - 3 * echo 13 z

/-- Exponential decay at infinity. -/
def Swift (f : ℍ → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ f =O[atImInfty] (fun z => Real.exp (-c*z.im))

/-- Input with principal part and shadow; we use this with f holomorphic. -/
structure Shadow (c : ℂ) (f h : ℍ → ℂ) : Prop where
  invariant : Invariant grp 0 h
  draws : Draws h (fun z => c * conj (f z))
  swift : Swift (fun z => h z - principal z)
  cap : ∀ γ : SL(2,ℤ), γ ∉ grp → Swift (fun z => h (γ • z))

def Lands (x v : ℍ) : Prop := ∃ γ ∈ grp, γ • x = v

/-- Count of Hecke images (with multiplicity) lying in the orbit of v. -/
def mass (m : ℕ) [NeZero m] (v : ℍ) : ℕ :=
  Nat.card {i : Hecke.Idx m // Lands (nbr i cm) v}

def Clear (v : ℍ) : Prop :=
  mass 5 v = 0 ∧ mass 13 v = 0

def charge (v : ℍ) : ℝ := 7 * (mass 5 v : ℝ) - 3 * (mass 13 v : ℝ)

variable {x v w : ℍ}

theorem Lands.refl (x) : Lands x x :=
  ⟨1,grp.one_mem,one_smul _ _⟩

theorem Lands.symm (h : Lands x v) : Lands v x := by
  obtain ⟨γ,h,rfl⟩ := h
  exact ⟨_,grp.inv_mem h,inv_smul_smul _ _⟩

theorem Lands.trans (h : Lands x v) (k : Lands v w) : Lands x w := by
  obtain ⟨γ,h,rfl⟩ := h
  obtain ⟨δ,k,rfl⟩ := k
  exact ⟨_,grp.mul_mem k h,mul_smul ..⟩

theorem Lands.mass_eq (h : Lands x v) (m) [NeZero m] :
    mass m x = mass m v :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => ⟨(·.trans h), (·.trans h.symm)⟩))

theorem Lands.clear_iff (h : Lands x v) : Clear x ↔ Clear v := by
  simp [Clear, h.mass_eq]

theorem mass_zero_iff (m) [NeZero m] :
    mass m v = 0 ↔ ∀ i : Hecke.Idx m, ¬ Lands (nbr i cm) v := by
  rw [mass,Nat.card_eq_zero,isEmpty_subtype]
  rw [or_iff_left]
  exact not_infinite_iff_finite.mpr inferInstance

theorem Clear.mass_zero (h : Clear v) {m} [NeZero m] (hm : Key m) :
    mass m v = 0 := by
  rcases hm with rfl|rfl
  exact h.1
  exact h.2

theorem Clear.charge_zero (h : Clear v) : charge v = 0 := by
  simp [charge, h.1, h.2]

/-- Green function with prescribed logarithmic singularities. -/
structure Peals (g : ℍ → ℝ) : Prop where
  invariant : ∀ γ ∈ grp, ∀ v, Clear v → g (γ • v) = g v
  harmonic : ∀ v, Clear v → InnerProductSpace.HarmonicAt (g ∘ ofComplex) v
  sings : ∀ v : ℍ,
    (fun w : ℍ => g w + charge v * Real.log ‖(w : ℂ) - v‖)
      =O[𝓝[≠] v] (fun _ => (1 : ℝ))
  cap : ∀ γ : SL(2,ℤ), (fun z : ℍ => g (γ • z)) =O[atImInfty] (fun _ => (1 : ℝ))
  limit : Tendsto g atImInfty (𝓝 0)

/-! ## Truncated integral -/

abbrev Slot := SL(2,ℤ) ⧸ grp

def keySlot : Slot := QuotientGroup.mk 1

open Classical in
/-- Representatives of Γ\SL; a section of the slot label. -/
def shard (q : Slot) : SL(2,ℤ) :=
  if q = keySlot then 1 else q.out⁻¹

abbrev tile := ModularGroup.truncatedFundamentalDomain

def bucket (T : ℝ) : Measure ℍ :=
  Measure.sum (fun q : Slot =>
    (volume.restrict (tile T)).map (fun z => shard q • z))

/-- Integral in hyperbolic measure over chosen representatives,
through height T in each sector. -/
def trunc (T : ℝ) (f : ℍ → ℂ) : ℂ :=
  ∫ z, f z ∂bucket T

def reg (f : ℍ → ℂ) : ℂ :=
  limUnder atTop (fun T => trunc T f)

/-- x + i t when t > 0. -/
def pt (x t : ℝ) : ℍ := ofComplex (x + ii * t)

theorem coe_pt (x : ℝ) {t} (ht : 0 < t) :
    (pt x t : ℂ) = x + ii * t := by
  rw [pt, ofComplex_apply_of_im_pos (by simpa using ht)]

theorem pt_re (x : ℝ) {t} (ht : 0 < t) : (pt x t).re = x := by
  simp [← coe_re, coe_pt _ ht]

theorem pt_im (x : ℝ) {t} (ht : 0 < t) : (pt x t).im = t := by
  simp [← coe_im, coe_pt _ ht]

theorem continuous_pt {t} (ht : 0 < t) : Continuous (fun x => pt x t) := by
  rw [isEmbedding_coe.continuous_iff]
  simp only [Function.comp_def, coe_pt _ ht]
  fun_prop

def band (t : ℝ) (f : ℍ → ℂ) : ℂ :=
  ∫ x in (-(1/2) : ℝ)..(1/2), f (pt x t)

/-- Continuous with polynomial growth. -/
structure Soft {ι : Type*} (P : ι → ℍ → ℂ) : Prop where
  continuous : ∀ i, Continuous (P i)
  growth : Poly (fun w : ι × ℍ => radius w.2) (fun w => ‖P w.1 w.2‖)

/-- Enough decay in horizontal Fourier coefficients for pairing with h. -/
structure Safe {ι : Type*} (P : ι → ℍ → ℂ) : Prop extends Soft P where
  quiet : ∀ m, Key m → ∃ C : ℝ, ∀ i, ∀ t : ℝ, 1 ≤ t →
    t * ‖band t (fun z => echo m z * P i z)‖ ≤ C

theorem Soft.comp {ι κ : Type*} {P : ι → ℍ → ℂ} (h : Soft P) (r : κ → ι) :
    Soft (fun j => P (r j)) :=
  ⟨fun j => h.continuous (r j), h.growth.comp (fun w : κ × ℍ => (r w.1, w.2))⟩

theorem Safe.comp {ι κ : Type*} {P : ι → ℍ → ℂ} (h : Safe P) (r : κ → ι) :
    Safe (fun j => P (r j)) := by
  refine ⟨h.toSoft.comp r, fun m hm => ?_⟩
  obtain ⟨C,H⟩ := h.quiet m hm
  exact ⟨C,fun j => H _⟩

def stripe : Set ℍ := {z | z.re ∈ Ioc (-(1/2)) (1/2)}

abbrev Row := {r : Fin 2 → ℤ // IsCoprime (r 0) (r 1) ∧ 32 ∣ r 0}

theorem exists_stair (r : Row) : ∃ γ ∈ grp, γ 1 = r.val := by
  obtain ⟨γ, -, h⟩ := ModularGroup.bottom_row_surj r.property.1
  refine ⟨γ, Gamma0_mem.mpr ?_, h⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
  change 32 ∣ γ 1 0
  change γ 1 = r.val at h
  rw [h]
  exact r.property.2

def stair (r : Row) : SL(2,ℤ) := (exists_stair r).choose

theorem stair_mem (r : Row) : stair r ∈ grp :=
  (exists_stair r).choose_spec.1

theorem stair_bottom (r : Row) : stair r 1 = r.val :=
  (exists_stair r).choose_spec.2

theorem Row.odd (r : Row) : Odd (r.val 1) := by
  have c : (2 : ℤ) ∣ r.val 0 := dvd_trans (by decide) r.property.2
  rw [← Int.not_even_iff_odd, even_iff_two_dvd]
  intro h
  have := (r.property.1.of_isCoprime_of_dvd_left c).isUnit_of_dvd h
  norm_num [Int.isUnit_iff] at this

/-! ## Diagonal theta expression -/

theorem seven_prime : Fact (Nat.Prime 7) := ⟨by decide⟩
attribute [local instance] seven_prime

def normCount (n : ℕ) : ℂ :=
  if n = 0 then 1 else
    2 * ∑ d ∈ n.divisors, (quadraticChar (ZMod 7) d : ℂ)

def theta : ℍ → ℂ := qsum 1 normCount

def thetaOdd (z : ℍ) : ℂ :=
  (theta z - theta ((1/2:ℝ) +ᵥ z)) / 2

def weave (z : ℍ) : ℂ :=
  thetaOdd z * conj (theta (nbr (p := 32) none z))

def diag (z : ℍ) : ℂ :=
  z.im / 2 * (weave z + (∑ j : ZMod 7, weave (nbr (some j) z)) / 7)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.Lift
