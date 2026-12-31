module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.ActiveRead.SolidActive
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcMetric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-! # Active unary theorem supplies the numerical certificate -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local implicit_reducible] NNReal.toReal


namespace ActiveRead

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
    [ActiveWindowCore]
    (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid] {w : NNReal}


open Level Jet

variable {q : LieQuotient T.K} {A}

include e

private theorem restr {a b : Date A (lie q) w} (h : a.Earlier b)
    {x : (T.prod ι).pred X} (hx : T.d y x ≠ ⊥) :
    Fair (T.d y) (A.jet y w b.lift x) ((A.vertical y).den w a.lift X) := by
  have v := (e.book A).valid
  obtain ⟨f, hf, he⟩ := h.split
  have hw : f.mass ≤ w := (Profile.mass_le_mass hf).trans b.room.le
  have ea : Arc.Earlier f b.lift := ⟨f.nonneg,f.measurable,hf⟩
  have P := v.ready b.room.le
  have denEq : (A.vertical y).den w f X = (A.vertical y).den w a.lift X := by
    rw [Arc.den, Arc.den, arc_kernel_congr _ (v.ready hw) (v.ready a.room.le) he]
  rw [fair e, fair_iff]
  · have eq : A.jet y w b.lift x ⊔ (A.vertical y).den w f X =
        A.jet y w f x := P.restrict ea ⟨P.nonneg,P.measurable,le_rfl⟩ _
    rw [← denEq, ← read_sup, eq,
      read_jet, read_den]
    have ef : Port.tape.F (e.atlas A).label w f = Port.tape.F (e.atlas A).label w a.lift := by
      refine (e.cut_kernel A w.property f).symm.trans (Eq.trans ?_ (e.cut_kernel A w.property a.lift))
      rw [← v.kernel, ← v.kernel, arc_kernel_congr _ (v.ready hw) (v.ready a.room.le) he]
    have jetEq : read e X (A.tapeWire w) (A.jet y w f x) =
        Jet.jet (e.atlas A).label e.canopy.sample .tape w f (W e X) (e.cut x) := by
      rw [read, ← e.liftUnary_pair, e.lift_jet A hw]
      exact (e.overTape A).inclPageJet hw (e.liftUnary x)
    rw [jetEq]
    exact (laws e b hx).restrict hf le_rfl (ef.symm ▸ rat e a) (rat e b)
  · rw [read_jet]; exact (laws e b hx).rational
  · rw [read_den]; exact rat_den e a X

private theorem generate (d : Date A (lie q) w)
    {x : (T.prod ι).pred X} (hx : T.d y x ≠ ⊥)
    {k} (hk : T.SlopeLower y x k) (hw : d.lift.mass < w + k) :
    Fair (T.d y) (A.sections y w.property x) ((A.vertical y).den w d.lift X) := by
  have v := (e.book A).valid
  rw [fair e, fair_iff]
  · have eq : A.jet y w d.lift x = _ := v.generated d.room.le hk hw.le
    have sec : read e X (A.tapeWire w) (A.sections y w.property x) = _ :=
      e.cut_sections A w.property x
    rw [← read_sup, ← eq, sec, read_jet, read_den]
    have h := (laws e d hx).eval ((e.slopeLower_cut_iff ..).mpr hk) w.property hw
    change ((_ ◁ₐ aid _).push _) ⊔ _ = _ at h
    rw [tMap_aid, Mor.aid_push] at h
    exact h
  · rw [← Bundle.d_ne_bot, d_read, T.d_eq_zero.mpr (A.sections_const y w.property x)]
    exact EReal.zero_ne_bot
  · rw [read_den]; exact rat_den e d X

private theorem ready [A.Unit] : Solid A y (lie q) where
  kernel d := by
    rw [← e.d_cut, e.cut_kernel, Bundle.d_ne_bot]
    exact rat e d
  degree := by
    intro w d X x hx
    refine ⟨nonbottom e d hx, ?_⟩
    rw [← d_read e, read_jet, ← d_read e, read_den]
    refine (laws e d hx).degree.trans ?_
    have hr : rk (e.cut x) = rk x := e.emb.rk_app x
    have hm : d.lift.moment = d.f.moment := d.f.moment_pull _ (lie q).proj_surjective
    rw [hr, codegree, (e.atlas A).mult, hm, e.d_cut, one_mul]
  eval d _ _ hx _ hk hw := generate e d hx hk hw
  restrict h _ _ hx := restr e h hx

omit e in
public theorem solid (A : T.Atlas) [A.Valid] [A.Unit]
    (y : ι) (q : LieQuotient T.K) : Solid A y (lie q) :=
  ready (T.active y)

end ActiveRead
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
