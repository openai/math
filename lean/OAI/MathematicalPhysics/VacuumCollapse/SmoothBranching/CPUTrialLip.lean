module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope

/-!
# Effect of changing the tilt settings of a station

Just the change in chamber values here. In particular one can work with
the actual station after computing tilts from the auxiliary solution (Ve2.2).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

open Ultra Param Stab
open Ultra.Budget (level)

variable [Cal.Device] [Cal.Program]

namespace Stab

/-- Two tiny requests differing only in jet settings, by a small amount. -/
structure TiltChange (q q' : Hy Req) (d : Hy ℝ) : Prop where
  left : IsTiny q
  right : IsTiny q'
  pos : Ev (0 < d)
  tiny : d ≺[level YY] 1
  update : Ev ((q' : Req) = { (q : Req) with tilt := q'.tilt })
  diff : Ev (∀ i, |q'.tilt i - q.tilt i| ≤ d)

class TiltLip [Bench] [Scope] [Stock] : Prop where
  u {q q' : Hy Req} {d : Hy ℝ} (h : TiltChange q q' d) (x : Hy (V 4)) :
    ‖(Scope.u (factory q)).uncurry x - (Scope.u (factory q')).uncurry x‖ ≲[level YY] d

end Stab

namespace CPU.Trial.Live

open Code

variable [Built] [Scale] {t u : Hy Trial} (ht : Live t) (hu : Live u)
  (h : Ev (t.Twist u (hh ^ (0.98 : ℝ))))

include ht hu h

lemma change : TiltChange t.req u.req (hh ^ (0.98 : ℝ)) where
  left := ht.tiny
  right := hu.tiny
  pos := ht.ok.pos.mono fun hp => Real.rpow_pos_of_pos hp _
  tiny e := ht.ok.strict_rpow (.const 0.98) (.of_forall (by norm_num)) (e.mono level_le_sub)
  update := h.mono (·.update)
  diff := h.mono (·.diff)

variable [Bench] [Scope] [Stock] [TiltLip]

lemma twist_u (x : Hy (V 4)) :
    ‖(Scope.u (factory t.req)).uncurry x -
      (Scope.u (factory u.req)).uncurry x‖ ≲[sub] hh ^ (0.98 : ℝ) :=
  (TiltLip.u (ht.change hu h) x).mono level_le_sub

end CPU.Trial.Live

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
