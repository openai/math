module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Agora.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Audio.Probe
public import OAI.NumberTheory.Langlands.Low.Knob
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Gleam
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.FFV
import OAI.NumberTheory.Langlands.LowScale
import OAI.NumberTheory.Langlands.Porthole.TagMetric

/-!
Agreement of the measured vertical reply with every vertical-ray live
cut (`answerV_live`), and the resulting forecast. Today's `rxAudio` is
only a spelling; any definitionally identical Audio works.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas
open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup
open Diagonal WireSys RX

theorem RX.dist_unlace [Wires.ExtensionKit.{0,0}]
    {B : Backdrop} [QLinear B.N] (d : Place.Podium B) (w : {x : ℝ // 0 < x}) {X}
    (x y : (shields d w).pred X) :
    dist (unlace d w x) (unlace d w y) / w.val = dist x y := by
  let := d.minusQ
  refine ((d.A.op.R.port w.property).dist_tag (X := d.emb.op X) _ _).symm.trans ?_
  exact (d.A.op.armorCompare w).dist_app (X := d.emb.op X) x y

variable {F : Type} [Field F] [NumberField F] {cfg : Config F}
variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
open Filter _root_.Topology

namespace Agora
variable (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
variable (S : Finset Nat.Primes) (hs : d.p ∉ S)
variable {J : Type} [Finite J] [(W.T.levelLock S).CanFold]
variable {A AH : Stock W.bg.N.op W.store}
variable (g : Console W.M ((W.T.levelLock S).prod (Option J)).op A)
variable (full : Low.Door.Knob.AllOn (W.act d h).R.door) (firm : (W.knob d h).Firm)
variable {σ : SpoolData W.bg.N.op} (wt : UnitWeight (B := W.B) σ)
variable (y : J)

abbrev rxAudio (W : Agora cfg) (d : Donor W.T.K) (h : d.p ∉ cfg.S₀)
    (S : Finset Nat.Primes) (hs : d.p ∉ S) : Audio (W.T.levelLock S) where
  C := (W.act d h).R.C
  V := (W.act d h).cast
  d := d
  r := (W.mic d h S hs).r

local notation "survey" => Audio.probe (W.rxAudio d h S hs)
  (Low.Door.Knob.lantern (W.knob d h) full firm)

theorem answerV_live {I} (U : UFrame I) (k : I → J → ℤ)
    (Q : I → ℝ) (pos : ∀ i, 0 < Q i) (z : I → Cyc.Pt d.p) (i : I)
    {u} (hu : 0 < u) {X} (a : A.sys.pred X) :
    unlace _ ⟨_,mul_pos (pos i) hu⟩ (W.answerV d h S hs g y (k i) (z i) _ a) =
      ((survey U y k Q pos z).ray g wt i).live u a := by
  rw [answerV, unlace_output (W.act d h).toPodium _ (W.bright d h).full]
  simp only [Sampling.ray, dite_eq_left hu]
  rfl

omit [HaveSun] [GenericKit] in
private theorem scaled_unlace {B : Backdrop} [QLinear B.N] (a : Place.Podium B)
    {q u : ℝ} (hq : 0 < q) (hu : 0 < u) {X}
    (x y : (shields a ⟨_,mul_pos hq hu⟩).pred X)
    (p r : Sb ((a.A.op.scale q hq).W.eval u (a.emb.op X)))
    (hp : unlace _ _ x = p)
    (hr : unlace _ _ y = r) :
    dist p r / u = dist x y := by
  subst p r
  exact ((congrArg (· /u) (dist_bump hq _ _)).trans (div_div _ _ _)).trans
    (dist_unlace a _ x y)

variable [Serre.Available.{0}] [Brew]

variable {s : Diagonal.Stage σ W.store} (sky : Sky s A AH)

theorem forecast_of_copper (x : J)
    (hc : ∀ {I} {U : UFrame I} {k Q} {z : I → Cyc.Pt d.p} (pos), VTraj.Pace U x k Q z →
      sky.Copper U ((survey U y k Q pos z).ray g wt)) :
    W.Forecast d h S hs g sky.w x y := by
  intro I U k Q z pos pace u hu X a b
  have rr := (hc pos pace).test u (aid X) a b
  simp only [AF.map_aid, Mor.aid_push] at rr
  refine (rr.div_const u).congr fun i => ?_
  exact scaled_unlace (W.act d h).toPodium (pos i) hu _ _ _ _
    (W.answerV_live d h S hs g full firm wt y U k Q pos z i hu a)
    (W.answerV_live d h S hs g full firm wt y U k Q pos z i hu b)

omit [Serre.Available] [Brew] in
lemma rxAllOn : Low.Door.Knob.AllOn (W.act d h).R.door :=
  (W.bright d h).full

end Agora
end OAI.NumberTheory.Langlands.ArithmeticShtukas
