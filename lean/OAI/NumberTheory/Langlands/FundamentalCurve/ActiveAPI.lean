module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Laws
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.FormComplete

/-!
# Active realizations API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) [e.Valid]

/-- Properties of every valid realization. -/
structure Laws : Prop where
  tower_valid : e.tower.Valid
  regular : e.model.Regular
  d_cut {X : B.R.N} (p : (T.prod J).pred X) :
    (e.F.bundle X).d (e.cut p) = T.d y p
  clear_iff {X : B.R.N} (p : (T.prod J).pred X) :
    (e.F.bundle X).Clear (e.cut p) ↔ (T.const y).mem p
  stage {X : B.R.N} (L : T.Level) (p : (T.prod J).pred X) :
    (L.map e.base e.m).D.sub.mem (e.onWire p) ↔ (T.stage y L).mem p

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Active realizations in valid towers. -/
class ActiveAPI : Prop extends ProductLawsAPI where
  active {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    {J : Type} [Finite J] (y : J) : ∃ e : T.Active y, e.Valid
  clear {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
    (J : Type) [Finite J] : ∃ e : T.Realization J, e.AllClear
  results {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    {J : Type} [Finite J] {y : J} (e : T.Active y) [e.Valid] : e.Laws

namespace Tower

open ArithmeticIntersections Arith

variable [ActiveAPI] {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid]
  {J : Type} [Finite J]

theorem exists_active (y : J) : ∃ e : T.Active y, e.Valid :=
  ActiveAPI.active T y

theorem exists_allClear (J : Type) [Finite J] : ∃ e : T.Realization J, e.AllClear :=
  ActiveAPI.clear T J

/-- A choice of active realization. -/
def active (y : J) : T.Active y := (T.exists_active y).choose

instance (y : J) : (T.active y).Valid := (T.exists_active y).choose_spec

namespace Active

variable {T} {y : J} (e : T.Active y) [e.Valid] {X : B.R.N}

theorem laws : e.Laws := ActiveAPI.results e

theorem tower_valid : e.tower.Valid := e.laws.tower_valid

theorem regular : e.model.Regular := e.laws.regular

theorem d_cut (p : (T.prod J).pred X) :
    (e.F.bundle X).d (e.cut p) = T.d y p :=
  e.laws.d_cut p

theorem clear_iff (p : (T.prod J).pred X) :
    (e.F.bundle X).Clear (e.cut p) ↔ (T.const y).mem p :=
  e.laws.clear_iff p

theorem stage (L : T.Level) (p : (T.prod J).pred X) :
    (L.map e.base e.m).D.sub.mem (e.onWire p) ↔ (T.stage y L).mem p :=
  e.laws.stage ..

theorem res_good [BaseFormCompleteAPI] [RegularResolutionAPI]
    (close : Bool) [ResolutionAPI close] :
    (e.res close).Good close :=
  e.regular.good (ResolutionAPI.valid e.model (fun _ => e.base.formComplete))

end Active
end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
