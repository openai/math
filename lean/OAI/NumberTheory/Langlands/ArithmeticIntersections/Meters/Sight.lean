module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Side.Staging
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PatternLemmas

/-!
# The vertical prices in each window
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Measurements Patchwork
open scoped Ac

section

variable {C : Ac.{0}} [Tensor C] {good : C → Prop} {N : Type}
variable (p : Scene C (RayStar N) good) {w : Finset (Book N)}

private lemma peek (A : Space C) (s : State p.data A.abc)
    (hs : p.record (0,0) id ≤ s) (c : ℝ) :
    p.window (.of (p.canvas w) A (fun _ => c) s) = s.val.shift c ∧
      p.window' (.of (p.canvas w) A (fun _ => -c) s) = s.val.shift c :=
  p.window_single hs c

private lemma stereo (U V : C) (A : Space C) (s : State p.data A.abc)
    (hs : p.record (0,0) id ≤ s.pull (Prod.snd : Unit × _ → _)) (c : ℝ) :
    let v := p.singlePatch w A s c
    p.window (panel (p.canvas w) U * v.lower) =
      ((s.pull (Prod.snd : Unit × A.abc → _)).val).shift c ∧
    p.window' (panel (p.canvas w) V * v.upper) =
      ((s.pull (Prod.snd : Unit × A.abc → _)).val).shift c := by
  let pad (X : C) := (panel (p.canvas w) X).space * A
  intro v
  have hstate X : (panel (p.canvas w) X).state = ⊥ := Panel.state_of ..
  constructor
  · have hv : v.lower.state = s := Panel.state_of ..
    change p.window (.of _ (pad U) (fun _ => 0+c)
      ((panel (p.canvas w) U).state.pull (Prod.fst : Unit × A.abc → _) ⊔ v.lower.state.pull (Prod.snd : Unit × A.abc → _))) = _
    rw [zero_add,hstate,hv,State.pull_bot,bot_sup_eq]
    exact (peek p _ _ hs c).1
  · have hv : v.upper.state = s := Panel.state_of ..
    change p.window' (.of _ (pad V) (fun _ => 0+(-c))
      ((panel (p.canvas w) V).state.pull (Prod.fst : Unit × A.abc → _) ⊔ v.upper.state.pull (Prod.snd : Unit × A.abc → _))) = _
    rw [zero_add,hstate,hv,State.pull_bot,bot_sup_eq]
    exact (peek p _ _ hs c).2
end

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office
open Patchwork
variable {o : Office d}

variable {s : ℕ} [VerticalSystem]

namespace Side
variable (t : o.Side)

open Conservatory
variable (j : d.c.space p s)

abbrev partSheet (k time : ℝ) := sheet (d.c.S s).samples d.c.ap o.V.story s time t.u k

abbrev band (k time : ℝ) :=
  o.V.story.ply (place j) d.c.ap (hop j) s time t.u k

lemma band_val (k time) :
    (t.band j k time).val = t.partSheet (s := s) k time p j := rfl

lemma loud (r : Reed (Harp.port p o.A)) (k) :
    (D j).window (t.stage k r j).lower =
      ((t.band j k 0).val.pull (o.jack s)).shift (t.rebate k j) ∧
    (D j).window' (t.stage k r j).upper =
      ((t.band j k 0).val.pull (o.jack s)).shift (t.rebate k j) := by
  have h : (t.ply k j).pull (Prod.snd : Unit × _ → _) = (t.band j k 0).pull (o.jack s) := by
    rw [ply,← State.pull_comp]
    rfl

  erw [← State.val_pull, ← h]
  apply stereo (D j) (w := fence j) r.inlet.port r.outlet.port
    ((o.proj p s).space o.mic) (t.ply k j) _ (t.rebate k j)
  erw [h]
  have loud : (D j).record (0,0) id ≤ t.band j k 0 := Story.record_le_ply (place j) d.c.ap o.V.story (hop j) s 0 t.u k
  have hi := State.pull_mono (o.jack s) loud
  erw [Scene.pull_record] at hi
  refine le_trans ((D j).record_le _ ?_) hi
  exact fun _ _ h => (o.jack s).injective h

lemma deep [TestAPI] (r : Reed (Harp.port p o.A)) (k time) :
    (D j).vert time ((D j).window (t.stage k r j).lower) =
      ((t.band j k time).val.pull (o.jack s)).shift (t.rebate k j) := by
  have move : (D j).vertState time (t.band j k 0) = t.band j k time := by
    simpa only [zero_add] using!
      Story.vert_ply (place j) d.c.ap o.V.story (hop j) s 0 t.u k time
  erw [(t.loud j r k).1,Scene.vert_shift, Scene.vert_pull,
    ←Scene.vertState_val,move]

end Side
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
