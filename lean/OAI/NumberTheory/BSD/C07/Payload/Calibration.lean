module

public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.C07.Payload.Mosaic
public import OAI.NumberTheory.BSD.C07.Payload.Moment
public import OAI.NumberTheory.BSD.C12.Test.Defs
public import OAI.NumberTheory.BSD.C12.Test.Gen

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)
open MeasureTheory

namespace OAI.NumberTheory.BSD.C07

variable [RFClosed] {S : ArithSys} {E : Geo} {G : PhaseGroup}
  {κ : Type} [Finite κ]

/-- Masked contribution of a dual cut to the first variation. -/
def Studio.form {η : Type} [Finite η] {Y Z J : Scope}
    (W : Studio κ η Y Z J) (D : Kit S E G κ) (P : Probes E S.A.N)
    (s : Set (BSD.Z G)) (X : (W.pair D).F.gen.Cut) (Θ : Width) : QPair :=
  P.gen.H (W.pair D).F.gen Θ - P.gen.H (W.through D s X).sub Θ

/-- Masked single cone form. -/
abbrev Portrait.form (T : Portrait κ) (D : Kit S E G κ) (P : Probes E S.A.N)
    (s : Set (Z G)) : Width → QPair :=
  T.studio.form D P s (T.diag D)

/-- Calibration on each marker. The target γ is usually the inclusion,
but during a phase change we may apply calibration with a more general
measurable target before also relabeling masks. -/
structure Kit.Calibrated (D : Kit S E G κ) (P : Probes E S.A.N)
    (γ : G → UQuat) : Prop where
  meas : Measurable γ
  mix (T : Portrait κ) (hT : T.Valid) {s} (hs : MeasurableSet s) :
    (T.form D P s 0).entry (vAxis .E) (hAxis .E) =
      T.factor • ∫ z in s, z.scale γ ∂(D.law.coneMoment T.B T.l T.e)

end OAI.NumberTheory.BSD.C07
