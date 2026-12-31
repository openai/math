module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Revival
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite.Crier
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Telemetry.Slow

/-! Revival: activation. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Lite

open _root_.CategoryTheory LatticeModifications _root_.Filter Topology Telemetry Supply

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
open Emission Lab
variable {Λ : Type}
open scoped Ac
variable {L : Ac.{0}} [Tensor L] [Serre.Available.{0}]
variable {D : Street g K L} {o : Seal.Mode}
variable {b : Spark g} {Pose : Type}

open SSP

variable {q : Aero.Pole g K} {I J : Type}
variable {p : J → Aero.Pole g K} {U : UFrame I} {V : UFrame J}
variable {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
variable {Ω : Store.{0}} {B : Stock H Ω}

variable [StandardLaw] [Theme.GrowLaw] [CableKit] [BareLaw] [BookLaw] [Price.InitialAPI]
variable [Arch.ServiceAPI] [BUP.Law] [SplitLaw]

open Ticker

private lemma Ticker.awakes {ws : Routes p q I}
    [Finite Λ] {t : Ticker D o (.last g.N_pos) q.d b Λ (Shelf B)}
    (s : t.Sponsor) (high : ∀ i, 1 ≤ (t.z i).im)
    (ci : U.CI) (book : ∀ j, t.Funded (ws j) U)
    (plays : t.E.Plays) (hush : ¬ t.E.Audible) :
    Awakes t.E b t.c V t.knob p q := by
  have hp := fun j => (p j).good
  refine ⟨I, U, ws, Λ, ‹_›, t.race U V ws hp, ?_⟩
  refine ⟨ci, fun j => (book j).ok, fun j => (book j).fits,
    source hp s book, ?_, ?_, fun A => fast_sleeve s book hp _ A⟩
  · intro S inc e he j away x rx
    have quiet : (t.E.tips S (.last g.N_pos) (p j).d (hp j)).Silent :=
      by_contra fun h => hush ⟨S, inc, _, away, h⟩
    have g₀ := s.summer.sunny.gen subset_rfl (.last g.N_pos)
    have gen := s.summer.sunny.gen inc (.last g.N_pos)
    have hr := s.summer.sunny.rUp
    exact mute (hp := away) (hS := inc) s (book j) (plays.pickup inc _ _ away)
      (fun i => quiet _ b i s.short)
      he
      ⟨(book j).ok.labSlow_journey he inc g₀.air gen.air hr g₀.gUp gen.gUp s.short s.prime away,
       (book j).ok.labSlow_leg he gen.air hr g₀.gUp gen.gUp s.short away⟩
      rx
  · intro Δ A
    obtain ⟨out, reg, cap, _⟩ := dispatch s book hp V A
    refine ⟨_, _, t.z, out, s.tube, high, reg, ⟨_, cap⟩, fun _ σ cmd h => ?_⟩
    exact (matched hp s book σ).2.2.2 cmd h

private lemma awaken {E : Estate (straight D o)} {c : Multiplier}
    {k : Arch.Knob (D.R.years Unit) (Shelf B)}
    (sum : Summer E) (fare : UniformFare E b)
    (plays : E.Plays) (hush : ¬ E.Audible) (short : b.Short) (full : k.Full)
    (prize : PrizeSensors E q b c)
    (V : UFrame J) (p : J → Aero.Pole g K) (hne : ∀ j, q.d.p ≠ (p j).d.p) :
    Awakes E b c V k p q := by
  obtain ⟨M, fare⟩ := fare
  obtain ⟨Pose, valid, r, recv, h, hh, hon⟩ := prize
  obtain ⟨n, won, hn, high⟩ := (hon.and ((eventually_gt_atTop 0).and
    (Aero.eventually_fare b.face hh))).exists
  have tube := Aero.fare_tube b.face hh hn
  obtain ⟨C, pos, res⟩ := prearrange tube M
  obtain ⟨Λ, fin, a, va, t, tp, I, U, ci, hit⟩ :=
    won C (4*C)⁻¹ pos (by positivity)
  choose ws good wa using fun j => hit (p j) (hne j)
  let ticket : Ticker D o (.last g.N_pos) q.d b Λ (Shelf B) :=
    ⟨E, c, Aero.fare b.face h n, C, M, (4*C)⁻¹, t, k, r.select a⟩
  have sponsor : ticket.Sponsor :=
    ⟨sum, short, q.good, (recv.select _ va).exists, full, tube, res, tp,
      le_of_eq (mul_inv_cancel₀ (show 4*C ≠ 0 by positivity))⟩
  refine Ticker.awakes (ws := ws) sponsor high ci (fun j => ?_) plays hush
  refine ⟨(p j).good, (good j).ok, ci, (good j).fits, fare _, ?_⟩
  filter_upwards [wa j] with i hi
  exact hi _ ⟨(good j).ok.stopPad (good j).fits sum.sunny.rUp i, rfl⟩

omit [Serre.Available] in
public theorem revival : RevivalAPI where
  awakes hs hf hp hn hb hk hw _ V p h := awaken hs hf hp hn hb hk hw V p h
