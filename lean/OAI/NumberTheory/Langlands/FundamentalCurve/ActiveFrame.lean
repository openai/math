module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveSlope
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryPage
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
public import OAI.NumberTheory.Langlands.WireSys.PullSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.UnaryConst
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! Realizing ledger data (kernels, sections, slopes) in a common unary frame. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
class ActiveWindowCore : Prop where
  active : ActiveTapeAPI
  window : WindowCore
attribute [instance] ActiveWindowCore.active ActiveWindowCore.window
end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}

namespace Atlas

@[instance_reducible]
def ledger (A : T.Atlas) [A.Valid] (y : J) : Ledger (T.prod J) where
  T := A.tapeWire
  rad p w u := A.rad p w.property u.property
  uses := Set.univ
  mult := A.tape.mult
  sections w := A.sections y w.property
  H := T.const y
  lower := T.SlopeLower y

end Atlas

namespace Active


/-- Defeq to `e.neutral`, with more reducible object map for transporting tape formulas. -/
@[instance_reducible]
def port (e : T.Active y) [e.Valid] : TFun B.R.N e.R.N :=
  { e.neutral with obj := fun X =>
      (show (e.m.bundle (B.R.ofN X)).Neutral from e.neutral_bundle X).inN }

abbrev canopy (e : T.Active y) := Level.full (T := e.tower)

def liftUnary (e : T.Active y) [e.Valid] :
    (T.prod J).EmbOver e.port e.canopy.unary :=
  e.neutralEmb.lift _ e.horizontal

theorem liftUnary_incl (e : T.Active y) [e.Valid] (x : (T.prod J).pred X) :
    e.canopy.D.sub.incl (e.liftUnary x) = e.cut x := rfl

open Level.IsTape

theorem neutral_mul (e : T.Active y) [e.Valid] (X Y : B.R.N) :
    (e.F.mul X Y).hom = e.R.nInclT.map (e.port.mul X Y).hom := by
  let f := (e.m.bundleT.mul (B.R.nIncl X) (B.R.nIncl Y)).hom
  change f ≫ₐ e.m.bundleT.map (aid _) = f
  simp

theorem gen_mul (e : T.Active y) [e.Valid] (X Y : B.R.N) :
    (e.mul X Y).hom = genericMap (e.port.mul X Y).hom := by
  change aid _ ≫ₐ e.R.genT.map (e.F.mul X Y).hom = _
  rw [Mor.aid_seq, neutral_mul]; rfl

theorem liftUnary_pair (e : T.Active y) [e.Valid] (x : (T.prod J).pred (X ⊗ₒ Y)) :
    e.canopy.D.sub.incl (e.liftUnary.pair X Y x) = (e.mul X Y).hom.pull (e.cut x) := by
  rw [WireSys.EmbOver.pair_apply, e.canopy.unary.map_inv,
    inclPre,liftUnary_incl,gen_mul]
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]


theorem overTape : e.canopy.IsTape (e.atlas A).label := (e.atlas A).isTape

theorem lift_kernel (w : NNReal) (f) :
    e.liftUnary (A.kernel y w.property f) = (e.overTape A).kernel w f := by
  apply e.canopy.D.sub.incl.injective
  rw [liftUnary_incl, e.cut_kernel]
  exact ((e.overTape A).onWires.incl_kernel w f).symm

theorem lift_sections (w : NNReal) (x : (T.prod J).pred X) :
    e.liftUnary.pair X ((A.ledger y).T w) ((A.ledger y).sections w x) =
    (e.overTape A).ledger.sections w (e.liftUnary x) := by
  apply e.canopy.D.sub.incl.injective
  change _ = e.canopy.D.sub.incl ((e.overTape A).sections _ _)
  rw [liftUnary_pair,(e.overTape A).onWires.incl_sections, liftUnary_incl]
  exact e.cut_sections A w.property x

theorem lift_rad (p w u) :
    e.port.map ((A.ledger y).rad p w u) = (e.overTape A).ledger.rad p w u := rfl

theorem lift_clear (x : (T.prod J).pred X) :
    (A.ledger y).H.mem x ↔ (e.overTape A).ledger.H.mem (e.liftUnary x) :=
  (e.clear_iff x).symm.trans (e.canopy.const_iff (e.liftUnary x)).symm

theorem lift_lower (x : (T.prod J).pred X) (k) :
    (A.ledger y).lower x k ↔ (e.overTape A).ledger.lower (e.liftUnary x) k :=
  (e.slopeLower_cut_iff x k).symm

include e in
theorem ledger_ok : (A.ledger y).OK where
  pos := A.tapeValid.mult_pos
  mass w := (e.liftUnary.mass_eq _).trans ((e.overTape A).ledgerOK.mass w)
  mono w X := by
    intro x z h
    rw [← (e.liftUnary.pair ..).le_iff_le (by simp), e.lift_sections, e.lift_sections]
    exact (e.overTape A).ledgerOK.mono w (e.liftUnary.app_le_app.mpr h)
  sections_mem w _ x := A.sections_const y w.property x
  clear w X x hx := by
    apply (e.liftUnary.pair ..).injective (by simp)
    rw [e.lift_sections, WireSys.EmbOver.pair_cyl]
    exact (e.overTape A).ledgerOK.clear w ((e.lift_clear ..).mp hx)
  zero hx := (e.lift_lower ..).mpr ((e.overTape A).ledgerOK.zero ((e.lift_clear ..).mp hx))
  dense x := by
    obtain ⟨p,h,_,k,_⟩ := T.smooth_exists y _
    exact ⟨_,h x,fun n => ⟨_,k n x⟩⟩

end Active

namespace Atlas

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

variable (A : T.Atlas) [A.Valid] (y : J)

theorem ledgerOK : (A.ledger y).OK :=
  (T.active y).ledger_ok A

omit [SecondCountableTopology T.K] in
theorem boundedBelowApprox {x : (T.prod J).pred X} (hx : T.d y x ≠ ⊥) :
    (A.ledger y).BoundedBelowApprox x :=
  fun _ h => lower_below hx h

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
