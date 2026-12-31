module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.FFV
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Radius.RadiusVertex
import OAI.NumberTheory.Langlands.Cyc.Calibration

/-! # Lag and contact formulas -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling

open FundamentalCurve Filter Topology
open scoped Ac

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
    {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]
    {S : Store.{0}} {C : ChartBook S} {M : PackOn C B.R.N}
    {L : T.Lock} {J I : Type} [Finite J]
    {A : T.Atlas} {x : Option J} {y : J} {U : UFrame I}
    {s : Sampling L M J U} (h : s.Good A x y)

abbrev post (s : Sampling L M J U) (x : Option J) (l : s.Λ) : Cyc.Pt s.song.d.p :=
  ⟨Cyc.base _ (x.elim 0 (s.k l)), Cyc.good_base ..⟩

namespace Good
include h

theorem residual_limit :
    Tendsto (fun i => (s.index i, s.z i)) U.f (s.lag.f.curry (residual _)) := by
  intro a ha
  change ∀ᶠ l in s.lag.f, ∀ᶠ z in residual _, (l,z) ∈ a at ha
  apply h.fog (fun l _ z => (l,z) ∈ a)
  filter_upwards [ha] with l hl
  exact Eventually.of_forall fun _ _ r => r.vertex.residual hl

theorem contact :
    ∀ᶠ i in U.f,
      Cyc.Contact (s.q y (s.Q i)) (s.z i).val (s.center x (s.index i)) ∧
      Cyc.v (s.z i).val = Cyc.v (s.center x (s.index i)) :=
  h.fog (fun l d z => Cyc.Contact (s.q y d) z.val (s.center x l) ∧
      Cyc.v z.val = Cyc.v (s.center x l))
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ r => r.vertex.contact)

open Recording
variable {X : B.R.N} (p : L.unary.pred X)

private theorem turn (l) :
    s.song.r.turn s.a (s.k l) x =
      s.a y * s.song.r.F ^ (x.elim 0 (s.k l)) := by
  rw [h.tie]
  cases x
  · simp [Recording.turn]
  · rfl

theorem earlier (ne : x ≠ some y) :
    ∀ᶠ i in U.f, s.pickup i (L.axis x p) =
      s.song.r.swing (s.post x (s.index i)) (L.shift (s.a y) p) := by
  refine h.residual_limit.eventually (p := fun a =>
    s.song.r.duo.rep ((s.solo a.1).sp (L.axis x p)) a.2 =
      s.song.r.swing (s.post x a.1) (L.shift (s.a y) p)) ?_
  rw [eventually_curry_iff]
  refine Eventually.of_forall fun l => ?_
  dsimp only
  rw [h.placements l x p, channel, liftTurn, ite_eq_right ne, ite_eq_right ne, turn h]
  rw [WireSys.RightAct.act_mul_app, post, Recording.sample]
  exact s.song.r.quiet _

theorem later :
    ∀ᶠ i in U.f, s.pickup i (L.axis (some y) p) =
      s.song.r.swing (s.z i) (L.shift (s.a y) p) := by
  refine h.residual_limit.eventually (p := fun a =>
    s.song.r.duo.rep ((s.solo a.1).sp (L.axis (some y) p)) a.2 =
      s.song.r.swing a.2 (L.shift (s.a y) p)) ?_
  rw [eventually_curry_iff]
  refine Eventually.of_forall fun l => ?_
  dsimp only
  rw [h.placements l _ p, channel, liftTurn, ite_eq_left rfl, ite_eq_left rfl]
  exact s.song.r.loud _

end Good
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
