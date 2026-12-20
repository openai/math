module
public import OAI.NumberTheory.BSD.RADCOM.C13.Trial
public import OAI.NumberTheory.BSD.RADCOM.C13.BankTask

/-!
# A trial at fixed target widths
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Trial
open Translation Mix Cones Cube

section
variable [EvalTheory]

structure Route where
  T : Tower
  [laws : T.Laws]
  [levels : T.Levels]
  [bridge : T.Bridge]
  W : Coh
  D : Coh
  [cw : W.Coords]
  [cd : D.Coords]
  [tw' : W.TorComplete]
  [td : D.TorComplete]
  [sw : W.Scaled]
  [sd : D.Scaled]
  Ps : GoodSet
  [rw' : W.RRegular Ps]
  [rd : D.RRegular Ps]
  G : QGroup
  i : W.Strong D
  [ci : i.Coords]
  Q : Tests T W.N
  R : Rotation (W.evalBase Ps) G
  K : ℝ
  n : ℕ
  M : Mix T D n
  [core : M.Core]
  [energy : M.Energy]
  [transfer : M.Transfer]
  j : Fin n
  o : Renew.Output W D Ps G T
  d : ℕ
  v : PhaseV T W Ps G
  V : Vertical T D
  Q' : Tests T D.N
  s : PhaseV T D Ps G
  p : Fin d → Post n
  q : PacketRF D Ps T.E
  w : ℚ
  A : ℚ
  t : Fin d → ℚ
  b : Bank D T.E
  wp : 0 < w
  Ap : 0 < A
  stock : Stock i Q R K M j o (d := d) v V Q' s
  posts : PostsOK p j
  model : Model q s.q d K (Vertical.base v o) o.J
  balance (B) : Balance d B (V.pen B B.mass)
  opened : Opened q b w t V

attribute [scoped instance] Route.laws Route.levels Route.bridge Route.cw Route.cd Route.tw'
  Route.td Route.sw Route.sd Route.rw' Route.rd Route.ci Route.core Route.energy Route.transfer

namespace Route

variable (r : Route)
abbrev aim := r.b.loom r.M r.p r.t r.A
abbrev base := Vertical.base r.v r.o

end Route
end

class Geometry : Prop where
  law [EvalTheory] (r : Route) (τ) : r.aim.Law r.Ps (shape r.p r.w r.A) (offset r.p τ)

class Shipping : Prop where
  freight [EvalTheory] (r : Route) : Freight r.p r.q r.base r.aim r.w r.A

theorem finish [OpenBank] [Geometry] [Shipping] [Numeric] : AxisFinish := by
  constructor
  intro T _ _ _ W D _ _ _ _ _ _ Ps _ _ _ G i _ Q R K n M _ _ _ k
  obtain ⟨C, hp, hC⟩ := Numeric.conclude (Ps := Ps) M k
  refine ⟨C, hp, ?_⟩
  intro j o d v V Q' s stock w wp t
  obtain ⟨balance, q, model, hq⟩ :=
    OpenBank.exists_opened i Q R K M j o v V Q' s stock
  obtain ⟨b, opened⟩ := hq wp t
  refine ⟨b, opened.vertical, ?_⟩
  intro p posts A Ap
  let r := Route.mk T W D Ps G i Q R K n M j o d v V Q' s p q w A t b
    wp Ap stock posts model balance opened
  exact hC (fun _ hp => stock.good hp) stock.pos posts.spread model.full model.retro
    wp Ap (Geometry.law r) (Shipping.freight r)

end OAI.NumberTheory.BSD.RADCOM.C13.Trial
