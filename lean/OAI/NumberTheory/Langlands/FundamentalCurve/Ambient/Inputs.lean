module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.Quay
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ambient.AllMoves
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Canonical
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rule
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.FundamentalCurve.Constant
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique
import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Terminal

/-!
Ambient inputs and level instance.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ambient

open _root_.CategoryTheory
open Sites

variable {k : Type} [Field k]

/-- Inputs for ambient recognition and calibration. -/
structure Inputs (G : Ground) [G.Places] [ContinuousConstSMul G.Z G.Pt]
    (F : Frame k G.Z)
    (M : ∀ sep, Marks G.Pt (F.oneStage sep))
    (N : ∀ sep, Marks G.Z (F.twoStage sep)) : Prop where
  closed : IsAlgClosed k
  char_zero : CharZero k
  prod : Limits.HasBinaryProducts F.site.Sh
  quay : Quay F
  universal : (Quay.deck F).UniversalDiscrete
  moves : AllMoves F
  tube : F.TubeLaw
  cal sep : Calibrates (M sep) (N sep)
  have_calibration : HaveCalibration

section
open Context

private lemma chart_empty (S T : Aff k) (h : Function.Bijective (algebraMap k T.unop)) :
    ∃! _ : S ⟶ T, True := by
  let e : k ≃ₐ[k] T.unop := AlgEquiv.ofBijective (Algebra.ofId ..) h
  refine ⟨(CommAlgCat.ofHom ((Algebra.ofId k S.unop).comp (e.symm : T.unop →ₐ[k] k))).op,
    trivial,fun f _ => ?_⟩
  suffices ∀ g, f = g from this _
  intro g
  apply Quiver.Hom.unop_inj
  ext x
  obtain ⟨a,rfl⟩ := h.2 x
  simp

variable {G : Ground} (g : Game G k) [g.GraphRules]

theorem game_quay (res) : Quay (g.curve res) where
  unary := g.good_close res fun i j => by
    have : i = j := Subsingleton.elim (α := Fin 1) _ _
    subst j
    exact (free G.Z 1).part.refl' _
  low S := by
    let X := (g.stage (free G.Z 0)).recordChart
    obtain ⟨f,_⟩ := chart_empty S X.obj Game.GraphRules.empty
    exact ⟨⟨f⟩,g.good_close res (fun i => Fin.elim0 i) _⟩
  bottom Y X := Record.Chart.baseMap_bijective
    (fun S _ _ => (chart_empty S _ Game.GraphRules.empty).unique trivial trivial) X Y

end

variable {B : Base} [B.R.NeutralTensor] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B)
variable [SecondCountableTopology T.K]

/-- Inputs, both res versions. -/
def At (L : T.Level) [L.CompactLaws] : Prop :=
  ∀ res, Inputs L.ground (L.game.curve res)
    (L.game.line res L.score) (L.game.plane res)

open Tower.Level
variable [(full (T := T)).CompactLaws]

theorem atFull_of [B.Valid] [T.Valid] [HaveScalarClosure] [EnoughCurve]
    (h : SimpleSite (full (T := T)).stack) : At T full := by
  intro res
  have c : (full (T := T)).CurveFacts := inferInstance
  have r : (full (T := T)).RecoveryFacts := inferInstance
  exact {
    closed := inferInstance
    char_zero := inferInstance
    prod := inferInstance
    quay := game_quay _ _
    universal := Deck.universal _ h
    moves := ⟨fun sep => c.curveRules.objectAction_bijective res sep (c.curveRigid _)⟩
    tube := c.curveRules.tubeLaw res
    cal := r.calibrates res
    have_calibration := inferInstance
  }

section Ringed

open _root_.CategoryTheory Limits
variable {D : Display k}

/-- Unary ringed-recovery inputs. -/
structure Chord (G : Ground) [G.Places] [ContinuousConstSMul G.Z G.Pt]
    (D : Display k) (t : G.Z → DisplayMap D D) (M : Marks G.Pt D) : Prop where
  prest : IsPrest D
  global : D.Global
  terminal : HasTerminal D.Sh
  orbits : G.OrbitRules
  unary : M.Unary t
  readback : HaveReadback

omit [(full (T := T)).CompactLaws] in
theorem chord_of [B.Valid] [T.Valid] [EnoughCurve]
    (L : T.Level) [L.CompactLaws] :
    Chord L.ground L.stack L.stackTurn L.onStack where
  prest := inferInstance
  global := L.stackGlobal
  terminal := inferInstance
  orbits := inferInstance
  unary := (inferInstance : L.StackFacts).stackUnary
  readback := inferInstance
