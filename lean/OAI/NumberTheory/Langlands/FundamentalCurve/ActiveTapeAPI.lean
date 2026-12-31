module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI

/-!
# Tape laws in active realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
/-- Mapped atlas. -/
abbrev Realization.atlas (e : T.Realization J) (A : T.Atlas) : e.tower.Atlas :=
  A.map e.base e.m

theorem Realization.atlas_valid [AtlasMapAPI] [B.Valid] [SecondCountableTopology T.K]
    (e : T.Realization J) [e.Valid] (A : T.Atlas) [A.Valid] : (e.atlas A).Valid :=
  AtlasMapAPI.atlas_valid A e.strong e.preserves

/-- Going from a product of bundles to the decoded bundle of a product. -/
abbrev Realization.mul (e : T.Realization J) (X Y : B.R.N) :=
  (e.F.seq e.R.genT).mul X Y

/-- Correspondence with unary kernels and sections. -/
structure Active.TapeLaws (e : T.Active y) : Prop where
  core {X : B.R.N} (p : (T.prod J).pred X) :
    e.tower.sample.Core (e.F.bundle X) (e.cut p)
  act {X : B.R.N} (z : T.Z) (p : (T.prod J).pred X) :
    e.cut (T.actAt y z p) = e.tower.sample.act (e.F.bundle X) z (e.cut p)
  kernel (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w) (f : Profile T.K) :
    e.cut (A.kernel y hw f) = (e.atlas A).label.kernel w f
  sections (A : T.Atlas) [A.Valid] {w : ℝ} (hw : 0 ≤ w) {X : B.R.N} (p : (T.prod J).pred X) :
    (e.mul X (A.wire hw)).hom.pull (e.cut (A.sections y hw p)) =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class ActiveTapeAPI : Prop extends ActiveAPI, AtlasMapAPI, LevelSourceAPI where
  activeTape {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid] : e.TapeLaws

namespace Tower.Active

variable [ActiveTapeAPI] {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid]
    (A : T.Atlas) [A.Valid] {X : B.R.N} {w : ℝ}

theorem tapeLaws : e.TapeLaws := ActiveTapeAPI.activeTape e

theorem core (p : (T.prod J).pred X) : e.tower.sample.Core (e.F.bundle X) (e.cut p) :=
  e.tapeLaws.core p

theorem cut_act (z : T.Z) (p : (T.prod J).pred X) :
    e.cut (T.actAt y z p) = e.tower.sample.act (e.F.bundle X) z (e.cut p) :=
  e.tapeLaws.act ..

theorem cut_kernel (hw : 0 ≤ w) (f : Profile T.K) :
    e.cut (A.kernel y hw f) = (e.atlas A).label.kernel w f :=
  e.tapeLaws.kernel ..

theorem cut_sections (hw : 0 ≤ w) (p : (T.prod J).pred X) :
    (e.mul X (A.wire hw)).hom.pull (e.cut (A.sections y hw p)) =
      (e.atlas A).label.source.sections e.tower.sample w (e.F.bundle X) (e.cut p) :=
  e.tapeLaws.sections ..

end Tower.Active
end OAI.NumberTheory.Langlands.FundamentalCurve
