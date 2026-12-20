module
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.GeoBound
import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Kappa
import OAI.NumberTheory.RankCircuits.Mist.Absolute

/-!
# Coordinate metric estimates in weight three
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve

variable (E : Curve) {r : RP} (v : Abs r)

local notation "S" => E.geoSlack r

private theorem archLoss_le_slack : archLoss r 2 ≤ S := by
  cases r with
  | none => rw [archLoss_none, geoSlack_none]; exact le_max_left ..
  | some p => rw [archLoss_some]; exact E.one_le_geoSlack _

private theorem lower_aux (x y z : KB)
    (h : y ^ 2 = x ^ 3 + E.a * x * z ^ 4 + E.b * z ^ 6)
    (g : ℝ) (hg : 0 < g)
    (hx : 1 ≤ S * (g^2 * max (v.abs x) (v.abs z ^ 2))) :
    1 ≤ S^5 * (g^3 * max (v.abs y) (v.abs z ^ 3)) := by
  let a := E.a * x * z ^ 4
  let b : KB := E.b * z ^ 6
  have hh : x ^ 3 = y ^ 2 - a - b := by rw [h]; dsimp [a,b]; ring
  mist only [E.one_le_geoSlack r, E.geoSlack_coeff v, archLoss_nonneg r (show (0:ℝ) ≤ 2 by norm_num),
    E.archLoss_le_slack (r := r), hx, hg, congrArg v.abs hh, v.sub_le (y^2) a, v.sub_le (y^2-a) b]

public theorem greenV_yz (P : E.Point KB) :
    let u := E.greenV v P ^ 3 * max (v.abs P.toProj.y) (v.abs P.toProj.z ^ 3)
    u ≤ S ^ 5 ∧ 1 ≤ S ^ 5 * u := by
  refine ⟨?_, E.lower_aux v _ _ _ P.toProj.eqn _ (E.greenV_pos ..) (E.greenV_xz v P).2⟩
  mist only [E.one_le_geoSlack r, E.greenV_pos v P, (E.greenV_xz v P).1, E.greenV_y v P]

end OAI.NumberTheory.BSD.RADCOM.Curve
