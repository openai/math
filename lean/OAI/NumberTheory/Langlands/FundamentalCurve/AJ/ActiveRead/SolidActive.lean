module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Solid

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-! # Pair reading in an active model -/

@[expose] public noncomputable section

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

abbrev W (X : B.R.N) := e.F.bundle X
abbrev pair (X Y) := (W e X).tensor (W e Y)
abbrev tape (X) w := pair e X (A.tapeWire w)

/-- Read in pair coordinates. -/
def read (X Y) (x : (T.prod ι).pred (X ⊗ₒ Y)) : (pair e X Y).Cut :=
  (e.mul X Y).hom.pull (e.cut x)

omit [SecondCountableTopology T.K] in
theorem d_read (X Y) (x : (T.prod ι).pred (X ⊗ₒ Y)) :
    (pair e X Y).d (read e X Y x) = T.d y x := by
  rw [read, IsoA.pull_eq_push, ← e.d_cut]
  convert (W e (X ⊗ₒ Y)).d_iso (pair e X Y)
    (e.R.obj.iso (e.F.mul X Y)).symm (e.cut x) using 1
  change (pair e X Y).d ((_ ≫ₐ aid _).push _) = _
  rw [Mor.seq_aid]; rfl

omit [B.Valid] [T.Valid] [SecondCountableTopology T.K] [ActiveWindowCore] [e.Valid] in
theorem read_sup (x z : (T.prod ι).pred (X ⊗ₒ Y)) :
    read e X Y (x ⊔ z) = read e X Y x ⊔ read e X Y z := by
  unfold read
  rw [show e.cut (x ⊔ z) = e.cut x ⊔ e.cut z from e.emb.app_sup ..,
    (e.mul X Y).hom_isIso.epic.pull_sup]

omit [SecondCountableTopology T.K] in
theorem fair {x z : (T.prod ι).pred (X ⊗ₒ Y)} :
    Fair (T.d y) x z ↔ Fair (pair e X Y).d (read e X Y x) (read e X Y z) := by
  rw [Fair, Fair, d_read, d_read, ← d_read e X Y (x ⊔ z), ← d_read e X Y (x ⊓ z)]
  unfold read
  rw [show e.cut (x ⊔ z) = e.cut x ⊔ e.cut z from e.emb.app_sup ..,
    show e.cut (x ⊓ z) = e.cut x ⊓ e.cut z from e.emb.app_inf .., Mor.pull_inf, (e.mul X Y).hom_isIso.epic.pull_sup]

variable {A}

omit [T.Valid] in
theorem reg {f : Profile T.K} (hf : A.label.Regular f) :
    (e.atlas A).label.Regular f := by
  apply (e.atlas A).labelValid.regular_of_frequently (e.atlas A).tapeValid
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop 0] with t ht
  unfold Realization.atlas
  rw [AtlasMapAPI.atlas_kernel _ e.strong e.preserves]
  have hp := e.m.rational_cutVia (e.m.bundle _) (IsoA.refl (e.m.bundle (A.tape.T t)).obj)
    (hf.kernel_rat A.labelValid A.tapeValid ht)
  rw [IsoA.refl_hom, Bundle.map_aid, Mor.aid_push] at hp
  exact hp

open Level

variable {q : LieQuotient T.K} (d : Date A (lie q) w)

theorem thick : Jet.Port.tape.Thick (e.atlas A).label w d.lift := by
  apply ((e.overTape A).jetMap_lie q).thick
  refine ⟨((e.overTape A).lie q).firm ?_, d.broad, d.lsc⟩
  rw [← ((e.overTape A).jetMap_lie q).regular_iff]
  exact reg e (((A.isTape).jetMap_lie q).regular_iff.mpr d.regular)

open Jet

theorem rat : (Port.tape.S (e.atlas A).tape w).Rational
    (Port.tape.F (e.atlas A).label w d.lift) :=
  (thick e d).regular.kernel_rat (e.atlas A).labelValid (e.atlas A).tapeValid w.property

variable (A) {x : (T.prod ι).pred X}

theorem read_den (X) (w : NNReal) (f : Profile T.K) :
    read e X (A.tapeWire w) ((A.vertical y).den w f X) =
      Port.tape.D (e.atlas A).label w f (W e X) := by
  rw [read, ← e.liftUnary_pair, Arc.den, (e.book A).valid.kernel]
  exact (congrArg _ (e.lift_den A w f X)).trans ((e.overTape A).inclDen w f (e.port X))

variable {A}

theorem read_jet (x : (T.prod ι).pred X) :
    read e X (A.tapeWire w) (A.jet y w d.lift x) =
      Jet.jet (e.atlas A).label e.canopy.sample .tape w d.lift (W e X) (e.cut x) := by
  rw [read, ← e.liftUnary_pair, e.lift_jet A d.room.le]
  exact (e.overTape A).inclPageJet d.room.le (e.liftUnary x)

theorem laws (hx : T.d y x ≠ ⊥) :
    ThickLaws (e.atlas A).label e.canopy.sample .tape w d.lift (W e X) (e.cut x) :=
  (e.overTape A).specLaws.thick (thick e d)
    ⟨e.core x, Bundle.d_ne_bot.mp ((e.d_cut x).symm ▸ hx)⟩

include e in
theorem nonbottom (hx : T.d y x ≠ ⊥) : T.d y (A.jet y w d.lift x) ≠ ⊥ := by
  rw [← d_read e, read_jet, Bundle.d_ne_bot]
  exact (laws e d hx).rational

theorem rat_den (X) : (tape e A X w).Rational
    (Port.tape.D (e.atlas A).label w d.lift (W e X)) := by
  have h : T.d y (⊥ : (T.prod ι).pred X) ≠ ⊥ := by
    rw [← e.d_cut, show e.cut _ = ⊥ from e.emb.app_bot, Bundle.d_bot]
    exact EReal.zero_ne_bot
  rw [← read_den, ← ((e.book A).valid.ready d.room.le).wCut_bot,
    ← Bundle.d_ne_bot]
  exact (d_read e _ _ _).trans_ne (nonbottom e d h)

theorem codegree :
    (Port.tape.S (e.atlas A).tape w).coDeg (Port.tape.F (e.atlas A).label w d.lift) =
      -(T.d y (A.kernel y w.property d.lift)).toReal := by
  rw [Bundle.coDeg, ← e.d_cut, e.cut_kernel]
  have hz := (e.neutral_bundle (A.tapeWire w)).deg
  rw [show (Port.tape.S (e.atlas A).tape w).deg = 0 from hz, zero_sub]
  rfl

end ActiveRead
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ
