module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Division

/-!
# Jet contact

A section vanishing to order r at Q has i-th jet at nearby P divisible
by the (r−i)-th power of z(P−Q). This works over every smooth local base,
via theta division.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open PowerSeries AG

private theorem coeff_dvd {A : Type} [CommRing A] (f g : A⟦X⟧) (r i : ℕ) :
    (constantCoeff f)^(r-i) ∣ coeff i (f^r*g) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨j,k⟩ hjk
    simp only [Finset.mem_antidiagonal] at hjk
    change j+k=i at hjk
    subst i
    by_cases hj : j=0
    · subst j
      simp only [zero_add, coeff_zero_eq_constantCoeff]
      apply dvd_trans (pow_dvd_pow _ (show r+1-k ≤ r-k+1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih k)
    · exact dvd_trans (pow_dvd_pow _ (show r+1-(j+k) ≤ r-k by omega))
        (dvd_mul_of_dvd_right (ih k) _)

variable [OAI.NumberTheory.BSD.RADCOM.JetDivision] {E : Curve} {A : Type} [CommRing A] [IsLocalRing A] [E.Smooth A]
  {Q : E.Proj A} {r : ℕ} {L : Line (E.X A)} {s : (E.X A).Fn}

theorem Van.jet_dvd (h : E.Van Q r s) (hs : s ∈ L.sects) (P : E.Proj A) (i : ℕ) :
    (P-Q).z^(r-i) ∣ E.jet P i s := by
  obtain ⟨t,_,rfl⟩ := h.divide hs
  rw [jet_def, map_mul, map_pow]
  refine dvd_trans ?_ (coeff_dvd _ _ r i)
  apply pow_dvd_pow_of_dvd
  rw [constantCoeff_taylor, ← zAt_self_apply]
  exact (associated_jet_zero P (E.zAt_mem _)).symm.dvd

theorem Van.jet_mem_pow (h : E.Van Q r s) (hs : s ∈ L.sects) {P : E.Proj A}
    {I : Ideal A} (hI : (P-Q).z ∈ I) (i : ℕ) :
    E.jet P i s ∈ I^(r-i) :=
  Ideal.mem_of_dvd _ (h.jet_dvd hs P i) (Ideal.pow_mem_pow hI _)

end OAI.NumberTheory.BSD.RADCOM.Curve
