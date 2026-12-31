module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Aim
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTile
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLineJoin

/-!
# Continuation contract for one outgoing packet

See end of PLine.3 (also QLine). The short launch is available up to
the flat slice at print; here is what we need from the flight solution
afterwards. The Cauchy match is tested in the aligned chart, as for
`Aim.Data`. We ask the solution extending slightly *before* the slice,
to allow splicing in powers.

Variant: many packets share an aim and use a combined song, with the
contract verified separately on each summand. Combine *before* splicing;
additivity only needed for Cauchy data.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del

set_option autoImplicit false

open Fifth ER

variable [Epoch]

section
variable [Cur]

/-- Print slice time. Index always **launch epoch** here. -/
def atSlice (c : Tint) (i : ℤ) : ℝ := printTime c.sender + mark i

/-- Restore price. -/
def fee (c : Tint) : ℝ := K.val ^ (-c.price)

/-- The launched short solution with price restored. -/
def short (a : Aim) (c : Tint) (p : Song) (v : Low) (i : ℤ) : TenF :=
  fee c • a.disp p v i

/-- Splice in a continuation. -/
def shot (a : Aim) (c : Tint) (p : Song) (v : Low) (i : ℤ) (long : TenF) : TenF :=
  K.join (atSlice c i) (short a c p v i) long

end

/-- Estimates required in the feedback, with loss `r`. -/
structure Light (d : View K (X 4)) (r : ℝ) (f : ℋ TenF) : Prop where
  band : d.Band root eps0 r f
  sup : d.Band 0 eps0 (r - 3*s*z) f

/-- Region for continuation. -/
def after (c : Tint) (i : ℋ ℤ) : View K (X 4) :=
  (workV 35).restrict fun x => Ev (atSlice c i - K.val ^ (-0.9 : ℝ) ≤ x 0)

/-- Contract for a packet continuation with restored price and slot
acceleration `mail` (zero in the Q case). -/
structure Long (r : ℝ) (a : ℋ Aim) (c : Tint) (p : ℋ Song) (v : ℋ Low) (i : ℋ ℤ)
    (long mail : ℋ TenF) : Prop where
  light : Light (after c i) r long
  by_epoch : ByEpoch (after c i) i long
  near (x : ℋ (X 4)) (hx : (after c i).has x) (ht : Ev (x 0 ≤ atSlice c i)) :
    ¬K.Negl (long x) → K.Bd (-0.8*l) (toPrint c.sender i x)
  val (x : ℋ (X 3)) (hx : K.Bd (-0.8*l) x) :
    K.Negl (pullTen (fromPrint c.sender i) long (X.cons 0 x) -
      fee c • Aim.re2 (p.play (a.displacement c v i) x))
  vel (x : ℋ (X 3)) (hx : K.Bd (-0.8*l) x) :
    K.Negl (pd 0 (pullTen (fromPrint c.sender i) long) (X.cons 0 x) -
      fee c • Aim.re2 (p.play (a.velocity c v i) x))
  mail_past (x : ℋ (X 4)) (hx : (workV 35).has x) (ht : Ev (x 0 ≤ atSlice c i)) :
    K.Negl (mail x)
  eqn (x : ℋ (X 4)) (hx : (after c i).has x) :
    K.Negl ((frozen v.lf).linF (metric v.lf) long x + mail x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Del
