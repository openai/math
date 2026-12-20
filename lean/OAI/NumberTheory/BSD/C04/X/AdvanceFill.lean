module

public import OAI.NumberTheory.BSD.C04.X.Engine
public import OAI.NumberTheory.BSD.C04.Advance
public import OAI.NumberTheory.BSD.C04.D.Finish.RealizeGap
public import OAI.NumberTheory.BSD.C04.Assembly.Gap
public import OAI.NumberTheory.BSD.C04.D.Finish.PacketGap
public import OAI.NumberTheory.BSD.C02.Tape.Gateway
public import OAI.NumberTheory.BSD.C02.Entropy.AtlasAPI
public import OAI.NumberTheory.BSD.C04.First.Profiles.Gap

noncomputable section

namespace OAI.NumberTheory.BSD.C04.X

open C02 RankCircuits.EC

/-- Common absolute constant `C`, separating schedule `D`, and paired
ambients for every parameter triple and coefficient number field `K : NF`.

First ambient: tape with width W (column label set does not
require choosing a curve; we can run the experiment for either curve). Second
ambient: arithmetic of a register of an orchestra stage. -/
structure Bench (C : ℝ) (D : Sep.Schedule) (b : GRW) (K : NF) where
  hub : Hub C (b.scale K) K
  o : Orchestra D (b.scale K).ent K
  reg : o.S.F
  pair : Pair hub.firstTape (o.S.ca reg)

lemma bench_of [HubAPI] {C D} (b : GRW) (K : NF)
    (A : Atlas C (b.scale K) K) (o : Orchestra D (b.scale K).ent K)
    (h : Accompanies o.S A.toFullPages) :
    Nonempty (Bench C D b K) := by
  obtain ⟨H, eq⟩ := A.hub
  rw [← eq] at h
  obtain ⟨reg, ⟨p⟩⟩ := h _ (b.tape_rate K)
  exact ⟨⟨H, o, reg, p⟩⟩

lemma exists_benches [Approximation] [AtlasAPI] [HubAPI] :
    ∃ C, 0 ≤ C ∧ ∃ D, ∀ b K, Nonempty (Bench C D b K) := by
  obtain ⟨C, hc, D, h⟩ := Approximation.exists_simultaneous
  refine ⟨C, hc.le, D, fun b K => ?_⟩
  obtain ⟨T⟩ := h (b.scale K) K
  obtain ⟨A, ha⟩ := AtlasAPI.atlas T
  exact bench_of b K A T.toOrchestra ha

section

variable [_root_.OAI.NumberTheory.BSD.C02.Hub.ProbeAPI]
  [_root_.OAI.NumberTheory.BSD.C04.FirstGap]

def engine {C D} (hC : 0 ≤ C) (H : ∀ b K, Bench C D b K) : Engine where
  A b K := (H b K).hub.firstTape
  B b K := (H b K).o.S.ca (H b K).reg
  pair b K := (H b K).pair
  z E b K := (H b K).hub.probes E
  law E b := ⟨_, jetBound_nonneg C E, fun K => (H b K).hub.probes_law E hC⟩
  first E := by
    obtain ⟨c, hc, T, h⟩ := FirstGap.run E C hC
    exact ⟨c, hc, T, fun b {_I} u _ K _ high =>
      h b high (fun i => (H b (K i)).hub)⟩

def Realized (S : ArithSys) (b : GRW) (E : Geo) (c : ℝ) (T : AgeError.Output) : Prop :=
  ∃ a : Ambient.{1} Sector, Nonempty (Realization S a) ∧
    Nonempty (SecondDiagram E (goodPrimes E) c T b a)

lemma realized [RealizeGap] {C D}
    (hC : 0 ≤ C) (H : ∀ b K, Bench C D b K) (b : GRW) (d : Session) :
    ∃ S : ArithSys, S.A.TestsWith D ∧ ∀ E c T, Success (engine hC H) b d E c T →
      Realized S b E c T := by
  obtain ⟨S, test, realizes⟩ := RealizeGap.make d.u d.he
    (fun i => (H b (d.K i)).o) d.s d.pos
  refine ⟨S, test, fun E c T success => ?_⟩
  obtain ⟨C', good, M, diagram⟩ := success
  exact ⟨M.a, realizes (fun i => (H b (d.K i)).reg) _ C' good.finite M, diagram⟩

end

variable [_root_.OAI.NumberTheory.BSD.C02.Approximation]
  [_root_.OAI.NumberTheory.BSD.C02.AtlasAPI] [_root_.OAI.NumberTheory.BSD.C02.HubAPI]
  [_root_.OAI.NumberTheory.BSD.C02.Hub.ProbeAPI] [_root_.OAI.NumberTheory.BSD.C04.FirstGap]
  [_root_.OAI.NumberTheory.BSD.C04.X.TuneGap] [_root_.OAI.NumberTheory.BSD.C04.RealizeGap]
  [_root_.OAI.NumberTheory.BSD.RFClosed] [_root_.OAI.NumberTheory.BSD.C04.AssemblyGap]
  [_root_.OAI.NumberTheory.BSD.C04.PacketFinishGap]

lemma systems (curves : Finset Geo) :
    ∃ S : ArithSys, S.A.Dense ∧ S.A.Trimmed ∧ S.Tests ∧
      ∀ E ∈ curves, Rich S E := by
  -- Choose a single engine for all triples and curves.
  obtain ⟨C, hC, D, H⟩ := exists_benches
  let B b K := Classical.choice (H b K)
  -- Thus one family of sessions suffices for all curves.
  obtain ⟨d, success⟩ := TuneGap.run (engine hC B) curves
  choose S test real using fun b => realized hC B b (d b)
  -- Thus one arithmetic system suffices for all arities and curves.
  obtain ⟨S', dense, trimmed, tests, assembled⟩ := AssemblyGap.build S ⟨_, test⟩
  refine ⟨S', dense, trimmed, tests, fun E hE => ?_⟩
  obtain ⟨c, hc, T, done⟩ := success E hE
  exact PacketFinishGap.run S' E c hc T
    (assembled E c hc T fun b => real b E c T (done b))

public theorem advance : Advance where
  step X := by
    intro M
    classical
    obtain ⟨S, d, t, test, h⟩ := systems {X.E, M}
    exact ⟨S, d, t, test, h X.E (by simp), h M (by simp)⟩

end OAI.NumberTheory.BSD.C04.X
