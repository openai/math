module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Telegraph
public import OAI.NumberTheory.Langlands.LatticeModifications.Part
public import OAI.NumberTheory.Langlands.LatticeModifications.FeedBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Launch

/-!
# Extending receipt signals to Era moves

A generic dense crop abstraction. Emission here only at unit price.
From a yoke (live line price-ratio certificate) we emit an arrow from
an old scene to a target. Across targets we require compatibility under
a collection of recore arrows and with already known arrows (the EP
triangle). It suffices to launch over preferred targets; any other
target can be backed down one recore step, provided
all PEG pairs can be transferred literally along that step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus

open _root_.Filter LatticeModifications
open scoped Ac

open _root_.CategoryTheory DG Emission Lab Probe

variable {ι : Type} {L : Lab ι} {G H J : Graph}

abbrev hall (S : Scene L) := S.sec .direct
abbrev tag (S : Scene L) (i : G.Map S.seed) := (S.gen .direct).pre i

def UnitPrice {S T : Scene L} (F : (hall S).C ⟶ (hall T).C) :=
  S.Runs .direct (hall T).P.price 1 F

structure Source {S : Scene L} (i : G.Map S.seed) : Prop where
  ready : S.Ready
  dense : S.Dense .direct i

abbrev Seated (S : Scene L) :=
  ∀ ⦃z⦄, z ∈ L.tube → Seal.Mode.direct.Complete ((hall S).P.price z)

variable {S T U : Scene L} {i : G.Map S.seed} {j : H.Map T.seed} {k : J.Map U.seed}

structure Broadcast (i : G.Map S.seed) (j : H.Map T.seed)
    (s : Signal G H) (F : (hall S).C ⟶ (hall T).C) : Prop where
  shows : UnitPrice F
  onGen : Nonempty (s.Carry ((tag S i).post F.h) (tag T j))

variable {s : Signal G H} {t : Signal G J}
  {F : (hall S).C ⟶ (hall T).C} {E : (hall T).C ⟶ (hall U).C}
  {K : (hall S).C ⟶ (hall U).C}

lemma UnitPrice.comp (a : UnitPrice F) (b : UnitPrice E) : UnitPrice (F ≫ E) :=
  fun _ hz => one_mul (1 : ℝ) ▸ (a hz).trans (b hz)

namespace Broadcast

variable [SealLaw] (src : Source i) (kFull : s.Full)
include src kFull

/-- Two broadcasts commute if all ratios are relayed. -/
lemma square (a : Broadcast i j s F) (b : Broadcast i k t K)
    (seat : Seated U) (price : UnitPrice E)
    (r : Relay s (tag T j) t (tag U k) E.h) :
    F ≫ E = K := by
  have p : S.Part .direct i (hall T).P.price ((tag S i).post F.h) 1 F :=
    ⟨a.shows,⟨Iso.refl _⟩⟩
  apply src.dense.unique src.ready seat (p.post price)
  refine ⟨b.shows,⟨?_⟩⟩
  let m := r.compares b.onGen.some a.onGen.some kFull
  exact m.symm

/-- If the second venue sees all signals of the first, broadcasting to it
permits us to broadcast to the first as well. -/
lemma recover (b : Broadcast i k t K) (a : Seated T) (d : Seated U)
    (tiny : T.Tiny .direct)
    (price : UnitPrice E)
    (r : Transmits s (tag T j) t (tag U k) E.h)
    (ne : L.tube.Nonempty) :
    ∃ F, Broadcast i j s F := by
  have refl : E.h.ReflectsIsomorphisms := by
    obtain ⟨_,z⟩ := ne
    exact (price z).reflectsIsomorphisms
  obtain ⟨X, ⟨q⟩⟩ := r.relay.recovery b.onGen.some kFull
    (r.reflect b.onGen.some.isIso)
    (fun _ _ => tiny.faithful price _ _)
  have p : S.Part .direct i (hall U).P.price (X.post E.h) (1*1) K :=
    ⟨by rw [one_mul]; exact b.shows, ⟨(r.relay.compares b.onGen.some q kFull).symm⟩⟩
  obtain ⟨⟨h,⟨o⟩⟩,_⟩ := src.dense.lift src.ready a d price p
  exact ⟨_,h,⟨q.left o⟩⟩

end Broadcast

section
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {st : Stencil σ ι}
variable {A B : Heart} {R : Roll G (Line ℚ d) A.C}

structure Airplay (st : Stencil σ ι) (i : G.Map S.seed) (A : Heart)
    (R : Roll G (Line ℚ d) A.C) : Prop where
  bench : ∃ n, (hall S).P.Bench n
  plays : (hall S).Feeds (H := A) (tag S i) st R 1
  high : R.High

lemma Airplay.post (p : Airplay st i A R)
    {f : AF A.C B.C} (w : f.Scales 1) :
    Airplay st i B (R.post f.inRoll) :=
  ⟨p.bench, one_mul (1 : ℝ) ▸ p.plays.post w one_pos,p.high⟩

variable [PricingAPI] [PrismLaw] [SealLaw] [MintLaw]
variable {P : Roll H (Line ℚ d) A.C}

lemma Broadcast.launch
    (src : Source i) (seat : Seated T) (cover : st.Covers L)
    (h : Airplay st i A R) (w : Airplay st j A P)
    (kFull : s.Full) (y : s.Yoke R P) :
    ∃ F, Broadcast i j s F := by
  have g := A.master.toGood
  have p := h.plays.beam h.bench.choose_spec g
  have q := w.plays.beam w.bench.choose_spec g
  have rc := src.ready.crop .direct i
  have p' := p.comp rc.shows rc.gen
  obtain ⟨F,x,⟨c⟩⟩ :=
    Signal.launch (A := S.pre i) kFull g.metal cover
      (h.high.positive _) (w.high.positive _)
      src.ready p' seat q (y.post _)
  have pF : (S.pre i).At .direct (hall T).P.price _ 1 F :=
    ⟨⟨Iso.refl _⟩,x⟩
  obtain ⟨e,⟨l⟩⟩ := src.dense.part src.ready seat pF
  exact ⟨_,e,⟨c.left l⟩⟩

end

abbrev Tested (S : Scene L) := ∃ n, (hall S).P.Bench n

lemma UnitPrice.iff_passport [Finite ι] (a : Tested S) (b : Tested T) :
    UnitPrice F ↔ (hall S).Passport (hall T) (.id _) 1 F := by
  constructor
  · intro h
    apply Venue.Passport.of_shows a.choose_spec b.choose_spec _ (fun _ hz => h hz)
    exact ⟨⟨L.zero_mem_ctube,fun t => t⟩,fun _ t => t⟩
  · intro h z hz
    exact h.shows a.choose_spec b.choose_spec hz ⟨hz,rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus
