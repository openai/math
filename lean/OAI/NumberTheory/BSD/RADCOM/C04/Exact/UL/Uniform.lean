module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Period
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Sharp
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Functorial
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.BundleLaw
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
public import OAI.NumberTheory.BSD.RADCOM.Cat.Conjugate

/-!
# Uniform lower slope bound for slots at each width
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open Sheet Filter Topology

namespace Coh.Place

variable {W : Coh} [W.Core] {A B : W.C.Ob} {t : ℝ}

theorem lower_shift (v : W.Place) (d : ℝ) (a : W.Bundle A)
    (h : (W.slope A).Lower t) :
    (W.slope (v.shift d A)).Lower (t + v.weight * d) := by
  rw [((v.bundle_shift d).mpr a).lower_iff]
  intro X hX
  rw [reg_shift] at hX
  rw [d_shift,v.deg_shift d hX,r_shift]
  linarith [a.lower_iff.mp h hX]

theorem Sharp.lower_source {v : W.Place} {f : W.C.Arr} {lo hi : ℝ}
    (s : v.Sharp A B f lo hi)
    (h : (W.slope B).Lower t) :
    (W.slope A).Lower (t - v.weight * hi) := by
  let g := (v.incoming hi B).into f
  have u := s.on
  have tg : g :ₒ v.shift (-hi) B ⟶ A := by unfold g; wt
  have e : f ⊚ g = v.incoming hi B := Arr.comp_into s.mono (by wt) s.upper
  have eg : (W.η.arr g).Epi := by
    rwₒ [← s.generic.epi_comp_iff_right,← W.η.arr_compT,e,v.eta_incoming s.hi_nonneg]
    exact Ob.epi_id _
  rw [sub_eq_add_neg,← mul_neg]
  exact (W.integral_eta ((v.bundle_shift _).mpr s.target) s.source tg).lower eg
    (v.lower_shift _ s.target h)

end Coh.Place

namespace Sheet.Table
variable {W : Coh} [W.Here] {P : GoodSet} {F : W.C.RF}
    {p : Nat.Primes} {B : Box} {w : ℝ}

theorem PeriodRF.lower_high (h : F.PeriodRF P)
    (hp : p ∈ P) (hw : B.h * logPrime p ≤ w) :
    (W.slope (F.S B w)).Lower 0 :=
  (W.integral_eta (h.bundle_T w) (h.bundle_S B w) (h.valid.eval ..)).lower
    ((h.localEpi_eval hp hw).generic (h.valid.eval ..).tgt (h.bundle_S ..))
    (h.tape.neutral w).lower

theorem SharpRF.lower (h : F.SharpRF P) (hp : p ∈ P) (B : Box) (w : ℝ) :
    (W.slope (F.S B w)).Lower
      (-B.highDepth p (max (B.h * logPrime p) w - w)) := by
  have l := (h.sharp B hp (le_max_right _ w)).lower_source
    (h.lower_high hp (le_max_left _ w))
  rwa [Coh.place_weight, one_mul, zero_sub] at l

end Sheet.Table
end OAI.NumberTheory.BSD.RADCOM
