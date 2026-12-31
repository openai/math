module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recording.Placed
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.YearWeather
public import OAI.NumberTheory.Langlands.LatticeModifications.YearBooth

/-!
# Yearly CM speaker theorem interface

From one Pit and one CM plan, common sensor broadcasts in all systems W
over the root (via arbitrary specialization). The tokens are compatible with
specialization. At any eligible mic, through the raw angle crossing, both
Year conclusions hold: specialization of mask kernel cuts; asymptotic
specialization of the unmasked tokens (on full Era, see `Speaker.rises`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit

open LatticeModifications FundamentalCurve EN FieldSetup Supply

variable {F : Type} [Field F] [NumberField F]
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {K : LabelKit} {S : FieldSetup F} {L : T.Lock} {R : RateAtlas K}
variable (P : Pit S L R)

abbrev backdrop (gear : Gears) : Backdrop where
  N := B.R.N
  K := K
  rates := R
  gears := gear
  rep := P.staff

variable {P} [GenericKit.{0}] [T.ProductLaws]

abbrev Mic.outpost (d : P.Mic) (gear : Gears) [Subsingleton (Eval d.C)] :
    Outpost (P.backdrop gear) where
  p := d.p
  C := d.C
  cast := d.g
  tuner := d.tuner
  geo := d.geo
  choir := d.choir
  vocal := d.vocal

variable {J : Type} [Fintype J] [DecidableEq J]

structure Mic.Meets (d : P.Mic) [Subsingleton (Eval d.C)] {gear : Gears}
    {W : WireSys B.R.N} (μ : (L.prod (Option J)).Spec W)
    (M : S.Maple J) (f : Face) (α : S.CMPlan)
    {I : Type} (r : d.scope.Rigging J I) (i : I)
    (x : Mission W (d.outpost gear) d.scope (fun _ => r.nest.shape)) : Prop where
  fresh : d.p ∉ P.ban
  valid : x.Valid
  placed : ∃ a θ, (∀ j, P.rep (a j) (r.x i j)) ∧
    d.r.Placed μ a x.U x.crossing θ ∧ M.Weather f α r i x.U.f x.terrain θ

variable (P) [VelocityKit.{0}]

def Serves (E : Set P.Mic) {gear : Gears} {t : Tuner}
    (D : ℝ) (M : S.Maple J) (f : Face) (α : S.CMPlan)
    {W : WireSys B.R.N} (μ : (L.prod (Option J)).Spec W)
    (c : Lobby S (P.backdrop gear) W f t) : Prop :=
  ∀ d ∈ E, ∀ [Subsingleton (Eval d.C)] {I : Type} {r : d.scope.Rigging J I} {i : I}
    {x : Mission W (d.outpost gear) d.scope (fun _ => r.nest.shape)},
    d.Meets μ M f α r i x → ∀ hr, c.Works (o := d.outpost gear) P.ban M r i hr x D

def YearShow (gear : Gears) (E : Set P.Mic) (t : Tuner) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] [Nonempty J], ∃ D : ℝ,
  ∀ {M : S.Maple J} {f : Face} {α : S.CMPlan}, M.OK → M.Still f α →
    ∃ c : Lobby S (P.backdrop gear) (L.prod (Option J)) f t,
      P.Serves E D M f α (.id _) c ∧
      ∀ {W : WireSys B.R.N} [W.Complete] [W.Independent] (μ : (L.prod (Option J)).Spec W),
        ∃ c', c.Fires μ c' ∧ P.Serves E D M f α μ c'

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pit
