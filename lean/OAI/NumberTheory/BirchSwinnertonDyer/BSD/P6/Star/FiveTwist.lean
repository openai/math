module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.Family
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.TwistMoment.Setup
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.EllTw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Strong
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TameSign
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star.StarTwist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.QuadGeom


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star

open Common TwistMoment

/-- The square root of the signed discriminant realizes
the geometric twist since scaling uses its fourth power;
hence for n prime to conductor, twist formulas at all primes
and twist of conductor and root number. -/
theorem level_twist {c d : ℕ} [NeZero c] [NeZero d] {n : ℕ+} (hd : d = c*n)
    (ho : Odd n.val) (hs : Squarefree n.val)
    (hc : n.val.Coprime (E c).conductor) :
    (E d).conductor = (E c).conductor * n.val^2 ∧
    (E d).rootNumber = (E c).rootNumber * nchi n (-(E c).conductor) ∧
    (E c).Twist (E d) (nchi n) := by
  obtain ⟨z,hz,hg⟩ := sqrt_disc ho hs
  have geom : (E c).GeometricTwist (E d) (nchi n) := by
    -- As in CAL.L.Eight.
    have h : z^4 * (↑c : AlgebraicClosure ℚ)^2 = (d:AlgebraicClosure ℚ)^2 := by
      rw [hd,show 4 = 2*2 by rfl,pow_mul,hz]
      have : disc n ^ 2 = (n.val:ℤ)^2 := by
        rw [← sq_abs, Int.abs_eq_natAbs, disc_size ho]
      rw [←Int.cast_pow,this]
      push_cast
      ring
    refine EC.pointTwist_of_change _ _ (twist_eq c d z h)
      (by simp) (by simp) rfl rfl (fun g => ?_) (by simp [twistVC,scale])
    rw [EC.geo_sq]
    exact hg g
  obtain ⟨twist,hl,hr⟩ := geom.tame_sign ho hs hc
  exact ⟨hl,hr,twist⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Star
