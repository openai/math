module
public import OAI.NumberTheory.BSD.Prob.Degree.Basic
import OAI.NumberTheory.RankCircuits.Cash

public section
noncomputable section

namespace OAI.NumberTheory.BSD.C11.G
open HeckeWeil.AR

variable {H L : Type*} [RankLat H] [RankLat L]

/-- For a modified degree E with the pre-modification D,
price out both the tail and any overlap with omitted pieces,
as measured by kernel u and image v.

The two penalty parameters are allowed slightly different (lower k for the
omitted-piece penalty, higher K to start the tail comparison). -/
structure Receipt (D : Degree H) (E : Degree L) (u v : L) (k K : ℝ) : Prop where
  nn : 0 ≤ k
  le : k ≤ K
  sub {t} (ht : K ≤ t) {x} (hx : E.reg x) :
    E.d x + k * len x - (t+k) * gap x u ≤ D.call t
  quo {t} (ht : K ≤ t) {x} (hx : E.reg x) :
    E.d x - E.d ⊤ + k * (total L - len x) - (t+k) * gap v x ≤ D.put (-t)

namespace Receipt

variable {D : Degree H} {E : Degree L} {u v : L} {k K t : ℝ}
variable (r : Receipt D E u v k K)
include r

lemma call (ht : K ≤ t) : E.call t ≤ D.call t := by
  apply E.call_le
  intro x hx
  have m : gap x u ≤ len x := by rw [gap_eq]; exact sub_le_self _ (len_nonneg _)
  cash only [r.sub ht hx, mul_le_mul_of_nonneg_left m
    (add_nonneg (r.nn.trans (r.le.trans ht)) r.nn)]

lemma put (ht : K ≤ t) : E.put (-t) ≤ D.put (-t) := by
  rw [E.put_eq, ← le_sub_iff_add_le, sub_le_iff_le_add]
  apply E.call_le
  intro x hx
  have m : gap v x ≤ total L - len x := by
    rw [gap_eq_sup]; exact sub_le_sub_right (len_mono le_top) _
  cash only [r.quo ht hx, mul_le_mul_of_nonneg_left m
    (add_nonneg (r.nn.trans (r.le.trans ht)) r.nn)]

end Receipt
end OAI.NumberTheory.BSD.C11.G
