module

public import OAI.Analysis.Nonarchimedean.BoundedSeries.Evaluation
public import OAI.Analysis.Nonarchimedean.MvBoundedSeries.Reduction
public import OAI.Analysis.Nonarchimedean.Tate.Reduction

/-!
# Reduction of bounded series in one variable

The unit ball of the bounded series is the formal power series ring of the
unit ball. Reducing coefficients gives a surjection onto the series over the
reduced ring, compatible with polynomial reduction of Tate series.
-/

@[expose] public section

noncomputable section

open OAI.Analysis.Nonarchimedean.Reduction

namespace OAI.Analysis.Nonarchimedean.BoundedSeries

variable {R S : Type*}
  [NormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
  [NormedCommRing S] [IsUltrametricDist S] [NormOneLeOne S]

/-- The coordinate variable in the closed unit ball. -/
def XBall : UnitBall (BoundedSeries R) := MvBoundedSeries.XBall ()

@[simp] theorem coe_XBall : (XBall : UnitBall (BoundedSeries R)).val = X := rfl

/-- Coefficient extraction on the closed unit ball. -/
def coeffBall (n : ℕ) : UnitBall (BoundedSeries R) →+ UnitBall R :=
  MvBoundedSeries.coeffBall (Finsupp.single () n)

@[simp] theorem coe_coeffBall (n) (f : UnitBall (BoundedSeries R)) :
    (coeffBall n f : R) = coeff n f.val := rfl

/-- Identify integral bounded series with arbitrary series of integral coefficients. -/
def ballEquiv : UnitBall (BoundedSeries R) ≃+* PowerSeries (UnitBall R) := MvBoundedSeries.ballEquiv

@[simp] theorem coeff_ballEquiv (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (ballEquiv f) = coeffBall n f := rfl

@[simp] theorem toPowerSeries_ballEquiv_symm (p : PowerSeries (UnitBall R)) :
    toPowerSeries (ballEquiv.symm p).val = PowerSeries.map UnitBall.coe p := rfl

@[simp] theorem coeffBall_ballEquiv_symm (p : PowerSeries (UnitBall R)) (n) :
    coeffBall n (ballEquiv.symm p) = PowerSeries.coeff n p := rfl

@[simp] theorem ballEquiv_map_C (a : UnitBall R) :
    ballEquiv (UnitBall.map C a) = PowerSeries.C a :=
  MvBoundedSeries.ballEquiv_map_C ..

@[simp] theorem ballEquiv_XBall :
    ballEquiv (R := R) XBall = PowerSeries.X :=
  MvBoundedSeries.ballEquiv_XBall ..

/-- Send the reduction class of an integral series to its series of reduced coefficients. -/
def reductionSeries (r : ℝ) :
    Reduction r (BoundedSeries R) →+* PowerSeries (Reduction r R) := MvBoundedSeries.reductionSeries r

/-- The coefficientwise reduction map at threshold one. -/
abbrev residueSeries :
    ResidueRing (BoundedSeries R) →+* PowerSeries (ResidueRing R) := reductionSeries 1

variable {r s : ℝ}

theorem reductionSeries_mk (f : UnitBall (BoundedSeries R)) :
    reductionSeries r (Reduction.mk r f) = PowerSeries.map (Reduction.mk r) (ballEquiv f) :=
  MvBoundedSeries.reductionSeries_mk ..

@[simp] theorem coeff_reductionSeries_mk (f : UnitBall (BoundedSeries R)) (n) :
    PowerSeries.coeff n (reductionSeries r (Reduction.mk r f)) = Reduction.mk r (coeffBall n f) :=
  MvBoundedSeries.coeff_reductionSeries_mk ..

theorem reductionSeries_surjective :
    Function.Surjective (reductionSeries (R := R) r) := MvBoundedSeries.reductionSeries_surjective

@[simp] theorem constantCoeff_reductionSeries (f : Reduction r (BoundedSeries R)) :
    PowerSeries.constantCoeff (reductionSeries r f) = Reduction.map r constantCoeff f :=
  MvBoundedSeries.constantCoeff_reductionSeries ..

@[simp] theorem reductionSeries_mk_map_C (a : UnitBall R) :
    reductionSeries r (Reduction.mk r (UnitBall.map C a)) = PowerSeries.C (Reduction.mk r a) :=
  MvBoundedSeries.reductionSeries_mk_map_C ..

@[simp] theorem reductionSeries_map_C (a : Reduction r R) :
    reductionSeries r (Reduction.map r C a) = PowerSeries.C a :=
  MvBoundedSeries.reductionSeries_map_C ..

@[simp] theorem reductionSeries_mk_XBall :
    reductionSeries (R := R) r (Reduction.mk r XBall) = PowerSeries.X :=
  MvBoundedSeries.reductionSeries_mk_XBall ..

@[simp] theorem coeffBall_map (φ : R →+*₁ S) (f : UnitBall (BoundedSeries R)) (n) :
    coeffBall n (UnitBall.map (map φ) f) = UnitBall.map φ (coeffBall n f) := rfl

theorem reductionSeries_map (φ : R →+*₁ S) (f : Reduction r (BoundedSeries R)) :
    reductionSeries r (Reduction.map r (map φ) f) =
      PowerSeries.map (Reduction.map r φ) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_map ..

theorem reductionSeries_weaken (h : r ≤ s) (f : Reduction r (BoundedSeries R)) :
    reductionSeries s (Reduction.weaken h f) =
      PowerSeries.map (Reduction.weaken h) (reductionSeries r f) :=
  MvBoundedSeries.reductionSeries_weaken ..

theorem reductionSeries_ofTate (hr : 0 < r) (f : Reduction r (Tate R 1)) :
    reductionSeries r (Reduction.map r ofTate f) = Tate.reductionEquiv hr f := by
  obtain ⟨_, rfl⟩ := Reduction.mk_surjective f
  ext
  rw [Reduction.map_mk, coeff_reductionSeries_mk, Polynomial.coeff_coe,
    Tate.coeff_reductionEquiv_mk]
  rfl

/-- Lift a series of reduced coefficients after increasing the threshold. -/
def ofReductionSeries (h : r < s) :
    PowerSeries (Reduction r R) →+* Reduction s (BoundedSeries R) :=
  MvBoundedSeries.ofReductionSeries h

@[simp] theorem ofReductionSeries_reductionSeries (h : r < s) (f : Reduction r (BoundedSeries R)) :
    ofReductionSeries h (reductionSeries r f) = Reduction.weaken h.le f :=
  MvBoundedSeries.ofReductionSeries_reductionSeries ..

@[simp] theorem reductionSeries_ofReductionSeries (h : r < s) (p : PowerSeries (Reduction r R)) :
    reductionSeries s (ofReductionSeries h p) = PowerSeries.map (Reduction.weaken h.le) p :=
  MvBoundedSeries.reductionSeries_ofReductionSeries ..

theorem ofReductionSeries_surjective (h : r < s) :
    Function.Surjective (ofReductionSeries (R := R) h) :=
  MvBoundedSeries.ofReductionSeries_surjective h

end OAI.Analysis.Nonarchimedean.BoundedSeries
