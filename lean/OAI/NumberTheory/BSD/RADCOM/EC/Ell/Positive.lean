module
public import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Space
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Ample

public section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

open AG

class ThetaPositive : Prop where
  positive (E : Curve) (A : Type) [CommRing A] (n : ℕ) (hn : 0 < n) :
    (n • E.theta A).Acyclic ∧ (n • E.theta A).GoodBaseChange

variable [ThetaPositive] (E : Curve) (A : Type) [CommRing A]

theorem theta_polar : (E.theta A).Polar :=
  ⟨E.ampleCover A, 1, fun n hn => ThetaPositive.positive E A n hn⟩

theorem theta_acyclic : (E.theta A).Acyclic := by
  simpa only [one_smul] using (ThetaPositive.positive E A 1 (by decide)).1

instance : (E.X A).Projective := (E.theta_polar A).projective

end OAI.NumberTheory.BSD.RADCOM.Curve
