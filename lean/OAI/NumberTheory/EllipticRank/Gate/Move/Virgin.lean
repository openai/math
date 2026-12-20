module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Tune

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
variable {ι : Type} [Fintype ι] {E : Studio ι}

variable {A B : Type}

abbrev recode (e : A ≃ B) (x : Station E.C B) : Station E.C A :=
  ((Reel.rename_iso _ e (.refl _)).ready x.ready).box

lemma OpenAir.recode (e : A ≃ B) {x : Station E.C B} {c : ℝ}
    (h : OpenAir E x c) : OpenAir E (Gate.recode e x) c where
  rate := by
    rw [← h.rate]
    exact congrArg (· * _) ((Reel.rename_iso ..).e x.ready.roll)
  height :=
    ((Gate.recode e x).ready.ht_iso x.ready (Reel.rename_iso ..)).trans h.height

lemma hue_recode {x : Station E.C B} {k : Sector ι} {D : Type} (e : A ≃ B)
    (f : B → D) (h : Hue E.a x k f) :
    Hue E.a (recode e x) k (f ∘ e) :=
  (hue_iso E.a (recode e x) x (Reel.rename_iso ..) f).mpr h

namespace Theater
open Gems
variable (t : Theater) {r : Shard} (a : Shape (t.g r))

/-- Full-rate source. -/
def spring : Station t.C a.Label :=
  recode (E := t.space r) (t.see a).toEquiv (piAir (F := t.space r)
    (fun x => sectorStation t.C t.frame (t.air a x) t.R))

lemma spring_open : OpenAir (t.space r) (t.spring a) a.vol := by
  rw [← t.caps a]
  unfold spring
  refine .recode _ (.pi fun _ => ?_)
  rw [Stage.cap, div_eq_mul_inv, ← t.DZ]
  exact .sector ..

lemma spring_hue (x) :
    Hue t.frame (t.spring a) (t.air a x) (fun f => t.see a f x) := by
  unfold spring
  refine hue_recode (E := t.space r) (t.see a).toEquiv (fun f => f x) ?_
  exact hueAir x id (fresh_hue _ _ _ _)

lemma spring_tune (w : (t.lab r).Seat (t.spring a)) :
    t.Tune a w.sym :=
  fun x => Hue.seat (E := t.space r) w (t.spring_hue a x)
