module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! Distance estimates for the padded error -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open scoped Ac
open Bundle

open WireSys

namespace Query
variable {R : Arith} (q : Query R) {Z : R.G}
local notation "S" => ofCategory R.G

theorem mass (Z : R.G) : (S).mass Z = R.rank Z := by
  show rk (⊤ : Sb Z) = _
  exact Sb.rk_top Z

theorem err_cyl (Y : q.P.Cut) (Z : R.G) :
    q.err ((tRight Z).sub Y) = R.rank Z * q.e Y := by
  show q.err ((S).ten.cyl Z Y) = _
  rw [err, replicaDist, ← Sample.same_point, (S).dist_cyl12, mass, dist_comm, mul_comm,
    mul_div_assoc]
  rfl

theorem err_le (T U : Sb (q.P.gen ⊗ₒ Z)) :
    q.err U ≤ q.err T + dist T U := by
  rw [err, err, replicaDist, replicaDist]
  grw [dist_triangle _ ((S).ten.cyl13 q.W.gen T)]
  · rw [add_div, (S).dist_cyl13, mass]
    rw [show R.rank q.W.gen = q.W.rank from rfl, mul_div_cancel_right₀ _ q.hw.ne']
  · exact q.hw.le

end Query
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
