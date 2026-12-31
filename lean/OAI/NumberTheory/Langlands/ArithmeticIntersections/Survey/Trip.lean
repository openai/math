module

public import OAI.NumberTheory.Langlands.Reactor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Ferry
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Vertical
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Cloud
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey.Tickets
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-! # Repeater transfers to search -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey

open First Arith Search Receiver

lemma flatDegree {o : OrdFrame} {T : PlaceTower} (M : Machine o T)
    (k : ℕ) (X : o.plan.rows) :
    (M.ar k).degree X = (M.ar 0).degree X := by
  rfl

variable [HaveSun]
    {o : OrdFrame} {T : PlaceTower} {B : Base} [Full B.R] [Ambient B.R]
    {M : Machine o T} {F : GField} {m : o.Axes} {W : o.Width} {g : ℕ}
    (P : Survey M F m W g)

variable (A : (fuel g).Ω → Row B.R.B)
    (H : ∀ w : (fuel g).Ω, Score (P w.2).L → Score (A w).bdl.Cut)

abbrev issued := manifest (J := fun i => (P i).L) (fuel g) A H (fun i => (P i).up)

local notation "X" => tape F m W

structure Trip : Prop where
  valid : P.Valid
  base : M.Active B X
  post (w : (fuel g).Ω) : M.Reactor B (tape (P w.2).K m W) ((fuel g).cfg w).Λ (A w) (H w)

namespace Trip

variable {P A H} (p : P.Trip A H)
include p

lemma climate [Win.RoomAPI] [HeatResults] [B.Regular] (t : ThresholdRule) :
    P.Climate H (debt (fuel g) A) where
  valid := p.valid
  motor := .of_forall fun w => (p.post w).motor t
  lift := .of_forall fun w => (p.post w).core.toIsGLift
  tuple := .of_forall fun w => (p.post w).core.tuple
  budget := .of_forall fun w => (p.post w).budget

lemma beats (w) :
    Beats (P.issued A H w) ((M.ar 0).degree X) (A w).bdl.degree :=
  (Series.detects (M.ar 0) ((P w.2).album.copy m W)).beats fun _ hf => (p.post w).core.hn hf

lemma l2 (w) {f} (hf : Score.Bounded f) :
    (P.issued A H w f).L2 :=
  (p.post w).core.toIsGLift.l2 (hf.mapScore (P w.2).up).l2

lemma lights [Win.RoomAPI] (k) (v : FinPlace (T.K k))
    (Q : (M.ar k).Room (M.shift k) v X) :
    Illumine (fuel g).W (P.issued A H) ((M.ar k).degree X)
      (fun w => (A w).bdl.degree) Q.prism
      (fun w => (B.place _ v.toPlace).canSpec.prismSystem (A w)) v.toPlace.weight := by
  intro f hf
  obtain ⟨_,_,c⟩ := p.base 1 one_pos
  obtain ⟨_,hc⟩ := c.line k v Q
  obtain ⟨_,_,hd,-⟩ := hc.charged hf
  refine ⟨_,hd,.of_forall fun w => ?_⟩
  obtain ⟨_,hp⟩ := (p.post w).line k v ((M.ar k).rooms (M.shift k) v _)
  exact Series.charged (R := M.ar k) ((P w.2).album.copy m W) hp hf hd

end Trip
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Survey
