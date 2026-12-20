module
public import OAI.NumberTheory.BSD.RADCOM.EC.Jet.Triangle
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Mono

/-!
# Monomial coefficients and Taylor jets at zero

Unitriangularity over any smooth local base.
-/

public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open PowerSeries

variable (E : Curve) (A : Type) [CommRing A] [IsLocalRing A] [E.Smooth A] {n : ℕ}

theorem van_mono (p : Pole n) : E.Van 0 (n-p.val) (E.mono A p) := by
  rw [Van, mono, map_mul, map_pow, taylor_zero_sz]
  exact dvd_mul_left ..

theorem jet_mono (p : Pole n) : E.jet 0 (n-p.val) (E.mono A p) = 1 := by
  rw [jet_def, mono, map_mul, map_pow, taylor_zero_sz, mul_comm]
  conv_lhs => arg 1; rw [← zero_add (n-p.val)]
  rw [coeff_X_pow_mul]
  simp

theorem jetTri_mono (n : ℕ) : E.JetTri 0 (fun p : Pole n => E.mono A p) (fun p => n-p.val) where
  inj := by
    intro p q h
    apply Pole.ext
    change n-p.val = n-q.val at h
    have := p.le
    have := q.le
    omega
  van := E.van_mono A
  unit p := by simp [jet_mono]

variable {E A}

theorem jet_eq_mono_coeff (p : Pole n) {s : (E.X A).Fn}
    (hv : E.Van 0 (n-p.val) s) {c : Pole n → A}
    (h : ∑ q, c q • E.mono A q = s) : E.jet 0 (n-p.val) s = c p := by
  subst s
  rw [(jetTri_mono E A n).jet_of_van_sum p hv, jet_mono, mul_one]

end OAI.NumberTheory.BSD.RADCOM.Curve
