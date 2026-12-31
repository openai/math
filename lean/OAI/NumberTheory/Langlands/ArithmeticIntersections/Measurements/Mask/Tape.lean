module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Scheme
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Common coefficients: tape and oscillator polynomials

Formula for all entries up to supplying the exponent indices. Also
functoriality in the coefficient ring.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

/-- Parameters for coefficients. The list of degrees is also carried for
convenience (for calculating weights); unchanged when mapping. -/
@[ext]
structure Tape (I L K : Type) [CommRing K] where
  y : I → L → K
  gauge : I → MvPolynomial I K
  degree : I → ℕ

open MvPolynomial

variable {I J W L K R S : Type} [CommRing K] [CommRing R] [CommRing S]

namespace Tape
variable (t : Tape I L K)

@[simps] def map (f : K →+* R) : Tape I L R where
  y i l := f (t.y i l)
  gauge i := MvPolynomial.map f (t.gauge i)
  degree := t.degree

@[simp]
theorem map_id : t.map (RingHom.id K) = t := by
  simp [map,MvPolynomial.map_id]

theorem map_comp (f : K →+* R) (g : R →+* S) :
    t.map (g.comp f) = (t.map f).map g := by
  simp [map, MvPolynomial.map_map]

variable (l : L)

/-- The power-end variable for each oscillator. -/
def power : Wire I J → MvPolynomial (Wire I J) K
  | (i, s, none) => X (i,s,none) + C (t.y i l)
  | (i, s, some j) => X (i,s,some j)

variable (J) in
/-- Band-cut variable. -/
def Z (i : I) : MvPolynomial (Wire I J) K :=
  X (i,true,none) + C (t.y i l) + X (i,false,none)

theorem map_power (f : K →+* R) (w : Wire I J) :
    MvPolynomial.map f (t.power l w) = (t.map f).power l w := by
  rcases w with ⟨i,s,_|j⟩ <;> simp [power]

theorem map_Z (f : K →+* R) (i : I) :
    MvPolynomial.map f (t.Z J l i) = (t.map f).Z J l i := by
  simp [Z]

variable (J) [Fintype J]

/-- Remainder after strip variables. -/
def V (i : I) : MvPolynomial (Wire I J) K :=
  t.Z J l i - ∑ s : Bool, ∑ j : J, X (i,s,some j)

/-- Gauged special signal. -/
def special (i : I) : MvPolynomial (Wire I J) K :=
  eval₂Hom C (t.V J l) (t.gauge i)

variable {J}

/-- Signals in the requests. -/
def signal : Request I J W → MvPolynomial (Wire I J) K
  | .inl i => t.special J l i
  | .inr (i,s,j,_) => X (i,s,some j)

theorem map_V (f : K →+* R) (i : I) :
    MvPolynomial.map f (t.V J l i) = (t.map f).V J l i := by
  simp [V,map_Z]

theorem map_special (f : K →+* R) (i : I) :
    MvPolynomial.map f (t.special J l i) = (t.map f).special J l i := by
  have e : (MvPolynomial.map f).comp (eval₂Hom C (t.V J l)) =
      (eval₂Hom C ((t.map f).V J l)).comp (MvPolynomial.map f) := by
    ext <;> simp [map_V]
  exact DFunLike.congr_fun e _

theorem map_signal (f : K →+* R) (x : Request I J W) :
    MvPolynomial.map f (t.signal l x) = (t.map f).signal l x := by
  rcases x with i | ⟨i,s,j,_⟩ <;> simp [signal,map_special]

theorem eval_special (z : Wire I J → K) (i : I) :
    eval z (t.special J l i) =
      eval (fun j => eval z (t.V J l j)) (t.gauge i) := by
  have e : (eval z).comp (eval₂Hom C (t.V J l)) =
      eval (fun j => eval z (t.V J l j)) := by ext <;> simp
  exact DFunLike.congr_fun e _

end Tape

/-- Ordinary degrees. Extraction at `row`. -/
structure Powers (I J W : Type) where
  row : Wire I J → ℕ
  pow : Wire I J → ℕ
  ask : Request I J W → ℕ

variable [Fintype I] [Fintype J] [Fintype W]

/-- Linear total at an exponent vector (before division by frame k).
No ticket or extra terms. -/
def Price.charge (p : Price I J W L) (z : Powers I J W) : ℝ :=
  (∑ w, p.row w * z.row w) + (∑ w, p.pow w * z.pow w) + ∑ x, p.ask x * z.ask x

namespace Tape
variable (t : Tape I L K) (l : L) (z : Powers I J W)

/-- Product of all requested and oscillator powers. -/
def poly : MvPolynomial (Wire I J) K :=
  (∏ x, t.signal l x ^ z.ask x) * ∏ w, t.power l w ^ z.pow w

/-- Row coefficient. -/
def coeff : K :=
  (t.poly l z).coeff (Finsupp.equivFunOnFinite.symm z.row)

theorem map_poly (f : K →+* R) :
    MvPolynomial.map f (t.poly l z) = (t.map f).poly l z := by
  simp [poly,map_power,map_signal]

theorem map_coeff (f : K →+* R) :
    f (t.coeff l z) = (t.map f).coeff l z := by
  rw [coeff,coeff,← map_poly,MvPolynomial.coeff_map]

end Tape

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask
