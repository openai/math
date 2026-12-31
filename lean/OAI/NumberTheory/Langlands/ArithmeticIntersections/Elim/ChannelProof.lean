module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Channel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.VineClosure
import OAI.NumberTheory.Langlands.WireSys.Orthogonal
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Channels from arithmetic elimination
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac
open Arith

variable {O : Arith} {s : Screen O} {P : Bases s}

private inductive Hull (P : Bases s) : ∀ {A}, s.W.pred A → Prop
| base {A} {p : s.W.pred A} (h : P p) : Hull (@P) p
| iso {A B} {p : s.W.pred A} (h : Hull (@P) p) (e : IsoA A B) (hb : Smooth B) :
    Hull (@P) (s.W.map e.hom p)
| cyl {A B} {p : s.W.pred A} (h : Hull (@P) p) (hb : Smooth B) :
    Hull (@P) (s.W.ten.cyl B p)

variable {A B : O.B}

private theorem hullOrth {q : s.W.pred B} (hq : Hull (@P) q) (p : s.W.pred A)
    (h : ∀ {D} {z : s.W.pred D}, P z → s.W.discrepancy p z = 0) :
    s.W.discrepancy p q = 0 := by
  induction hq with
  | base hp => exact h hp
  | iso _ _ _ ih => rw [s.W.discrepancy_iso, ih]
  | cyl _ _ ih => rw [s.W.discrepancy_cyl, ih, zero_mul]

variable [Full O] (v : Valid P)

include v in
private theorem validHull : Valid (Hull (@P)) where
  smooth hp := by
    induction hp with
    | base hp => exact v.smooth hp
    | iso _ _ hb => exact hb
    | cyl _ hb ih => exact ih.tensor hb
  lit hp := by
    induction hp with
    | base hp => exact v.lit hp
    | iso _ e _ ih => exact ih.iso e
    | cyl _ hb ih => exact ih.cyl hb
  flat hp := by
    intro D z
    induction hp with
    | base hp => exact v.flat hp z
    | iso _ _ _ ih => rwa [s.W.discrepancy_iso]
    | cyl _ _ ih =>
      rw [s.W.discrepancy_cyl]
      exact mul_nonpos_of_nonpos_of_nonneg ih (s.W.mass_nonneg _)
  independent hp hq := by
    refine hullOrth hq _ ?_
    intro _ _ hz
    rw [s.W.discrepancy_comm]
    exact hullOrth hp _ (fun hu => v.independent hz hu)

private abbrev Idx (P : Bases s) (A : O.B) := {p : s.W.pred A // Hull (@P) p}

private def runHull (v : Valid P) : Run (Idx P) where
  toHub := s.toHub
  H := s.H
  seed i := i.1
  valid := {
    neutral i := (validHull v).smooth i.2
    clear i := (validHull v).lit i.2
    flat i _ p := (validHull v).flat i.2 p
    independent i j := (validHull v).independent i.2 j.2 }

private theorem quiet_flat {x : s.W.Silk A} (h : s.W.Quiet x) :
    (runHull v).Flat x := by
  intro D p
  have := h D (.ind p)
  erw [WireSys.cross, WireSys.fstF_ind, Score.pair_comm] at this
  exact this

private theorem channel_exit {k : Hub O} {t : Seeds (Idx P) k.wire}
    (T : Transmits (runHull v) k t) :
    Nonempty (Channel s P k) := by
  refine ⟨{
    link := fun x y => x.mean = 0 ∧ Echo (runHull v) k t x y
    leads := Leads (runHull v) k t
    law := fun h => T.law h.2
    lead := fun h => .echo h.2 h.1
    unique := T.unique
    add := fun h h' hf => .add h h' (quiet_flat v hf)
    addEq := fun h h' hz => T.unique (.echo hz.2 hz.1)
      (.add (.echo h.2 h.1) (.echo h'.2 h'.1) (hz.2.named.flat hz.1))
    transmit := fun m p =>
      (T.exists_echo (fun b => ⟨⟨_,.base (p b)⟩,rfl⟩)).imp (fun _ hy => ⟨m,hy⟩)
    white := fun h b => by
      obtain ⟨i,_,e⟩ := h.2 b
      rw [e]
      exact T.clear i
    scale := fun hr h => by
      refine ⟨by rw [Score2.toScore_scale, Score.mean_scale _ hr.le, h.1, mul_zero], fun b => ?_⟩
      simp only [Score2.toScore_scale, Score.ge_scale _ hr]
      exact h.2 _
    slide := fun e hb h => by
      refine ⟨(WireSys.mean_slide ..).trans h.1, fun b => ?_⟩
      obtain ⟨i,f,g⟩ := h.2 b
      rw [WireSys.slide_ge, WireSys.slide_ge, f, g]
      exact ⟨⟨_,i.2.iso e hb⟩, rfl, T.toContinues.map_iso e _ _ rfl⟩
    fstF := ?_
    sndF := ?_ }⟩
  · intro A B x y hb h
    refine ⟨by rw [WireSys.mean_fstF, h.1, mul_zero], fun b => ?_⟩
    obtain ⟨i,f,g⟩ := h.2 b
    rw [WireSys.fstF_ge, WireSys.fstF_ge, f, g]
    exact ⟨⟨_,i.2.cyl hb⟩, rfl, T.cyl B _ _ rfl⟩
  · intro A B x y hb h
    refine ⟨by rw [WireSys.mean_sndF, h.1, mul_zero], fun b => ?_⟩
    obtain ⟨i,f,g⟩ := h.2 b
    rw [WireSys.sndF_ge, WireSys.sndF_ge, f, g]
    have m := hb.tensor ((validHull v).smooth i.2)
    exact ⟨⟨_,(i.2.cyl hb).iso (tBraid _ _) m⟩, rfl, T.lcyl B _ _ rfl⟩

public theorem Escapes.channels {Z : Zone O} (h : Escapes Z) : Channels Z := by
  intro s P hs v
  obtain ⟨y,hy,r,k,⟨e⟩⟩ := h (runHull v) hs
  exact ⟨k, ⟨⟨y.toHub,y.H⟩, hy, ⟨e.toDisplay⟩⟩,
    channel_exit v (e.transmits r)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim
