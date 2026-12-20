module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Frob
import OAI.NumberTheory.BSD.RADCOM.EC.Local.GalCongr

/-!
Frobenius action on dyadic points depends only on finite sector at good primes.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve
open OAI.NumberTheory.RankCircuits

variable (E : Curve) {p : Nat.Primes} {P : E.Point KB}

theorem gal_frob_congr {F : NF} [IsGalois ℚ F]
    (hu : Unram F p) (hP : P ∈ E.rational F)
    {v w : Abs (some p)} (h : v.restr F = w.restr F) (n : ℤ) :
    E.gal (v.frob ^ n) P = E.gal (w.frob ^ n) P := by
  apply E.gal_congr hP
  have e (v : Abs (some p)) :
      AlgEquiv.restrictNormalHom F v.frob = (v.restr F).frob :=
    (v.isFrob_frob.restrict F).unique hu
  change AlgEquiv.restrictNormalHom F _ = AlgEquiv.restrictNormalHom F _
  rw [map_zpow, map_zpow, e, e, h]

theorem exists_frob_sector (hp : E.Good p) (hP : P ∈ E.dyadic) :
    ∃ F : NF, ∀ v w : Abs (some p), v.restr F = w.restr F →
      ∀ n : ℤ, E.gal (v.frob ^ n) P = E.gal (w.frob ^ n) P := by
  obtain ⟨k,hk⟩ := hP
  exact ⟨_, fun _ _ => E.gal_frob_congr (E.dyadicField_unram hp k)
    (E.grid_le_rational _ hk)⟩

end OAI.NumberTheory.BSD.RADCOM.Curve
