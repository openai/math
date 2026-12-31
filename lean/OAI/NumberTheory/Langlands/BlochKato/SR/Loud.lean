module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Resound
public import OAI.NumberTheory.Langlands.BlochKato.SR.Arena.Loop.Stereo
public import OAI.NumberTheory.Langlands.BlochKato.Taxed
import OAI.NumberTheory.Langlands.BlochKato.SR.EditTap

/-!
# Interface: rendering costs and convergence

Two key facts sought on any venue:
* On the desk, the rendered objectives expand as permanent + tune.
* Pinning costs at most the meter tax.

With ingredient-wise limit control this will imply the arena broadcast.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

/-- Desk interpretation. -/
structure Render.Faithful (r : Render a) : Prop where
  switch : ∀ᶠ i in T.U.f, SwitchPair (T.keep r.o i a) (r.desk i)
    (r.tune false i) (r.tune true i)
  taxed : TaxedPair T.U r.engage r.score r.desk r.tax


namespace Arena.Loop

variable {A : Arena T} (l : A.Loop)

/-- Limit control. -/
structure Rhythm : Prop where
  bass {a : T.R} o : Warp (l.tracks a) (A.g.o a) (A.toVenue.bass o) (A.bass o)
  delta {a : T.R} o {q : Edit T a} (h : q.Valid) b :
    Warp (l.tracks a) (A.g.o a) (A.toVenue.melody o q b) (A.delta o q b)
  quiet {a : T.R} (o b) (x : A.g.X a) : A.delta o 0 b x = 0

structure Loud : Prop extends l.Rhythm where
  faithful {a : T.R} o {q : Edit T a} (h : q.Valid) N extra :
    (A.render o q N extra).Faithful

variable {l}

lemma Rhythm.tune (rh : l.Rhythm) (o) {q : Edit T a} (hq : q.Valid)
    (N extra b) :
    Warp (l.tracks a) (A.g.o a) ((A.render o q N extra).tune b) (A.tune o q b) := by
  have h := (Warp.const _ _ ((A.render o q N extra).padFee b)).add
    ((rh.bass (o ^^ b)).add (rh.delta o hq b))
  simp only [zero_add] at h
  exact h

namespace Loud

variable (s : l.Loud)
include s

lemma concave (o) {q : Edit T a} (hq : q.Valid) (b : Bool) :
    GeoConcaveOn ((A.corePair o a).side b).dom
      (fun x => (A.corePair o a).side b x + A.tune o q b x) := by
  let := l.good.rich
  obtain ⟨_,st⟩ := l.stereo a
  obtain ⟨_,_,h⟩ := st.recovers o
  have hr := (s.faithful o hq 1 (Padding.none _)).switch
  cases b
  · exact (s.tune o hq 1 (Padding.none _) false).concave (hr.mono fun _ f => f.h) h.h
  · exact (s.tune o hq 1 (Padding.none _) true).concave (hr.mono fun _ f => f.v) h.v

lemma base (o a b) :
    Switch ((A.corePair o a).side b) (((A.G o).d a).side b) (A.bass (o ^^ b)) := by
  rw [l.music_oriented, bump_side]
  refine ⟨rfl, Concave.perturb_apply _ (s.bass _).continuous ?_⟩
  simpa only [Arena.tune,s.quiet,add_zero] using s.concave (a := a) o Edit.valid_zero b

lemma change (o) {q : Edit T a} (hq : q.Valid) (b) :
    Switch (((A.G o).d a).side b) ((A.edited o q).side b) (A.delta o q b) := by
  rw [A.edited_eq,bump_side]
  refine ⟨rfl, Concave.perturb_apply _ (s.delta o hq b).continuous ?_⟩
  have h := s.base o a b
  simp only [h.dom,h.val,add_assoc]
  exact s.concave o hq b

lemma switch (o) {q : Edit T a} (hq : q.Valid) :
    SwitchPair (A.corePair o a) (A.edited o q) (A.tune o q false) (A.tune o q true) := by
  have p b : Switch ((A.corePair o a).side b) ((A.edited o q).side b) (A.tune o q b) := by
    have g := s.change o hq b
    have h := s.base o a b
    exact ⟨g.dom.trans h.dom, fun x => by rw [g.val,h.val,tune,add_assoc]⟩
  exact ⟨p false,p true⟩

omit s in
private lemma eq_ext {X : Type} [MetricSpace X] {D E : DegreePair X}
    (dom : ∀ b, (D.side b).dom = (E.side b).dom)
    (val : ∀ b x, D.side b x = E.side b x) : D = E := by
  have c (b) : D.side b = E.side b := by
    have h := dom b
    have v := funext (val b)
    generalize D.side b = f, E.side b = g at *
    cases f; cases g; congr
  have p : D.h = E.h := c false
  have q : D.v = E.v := c true
  cases D; cases E; congr

lemma silent (o a) : A.edited o (0 : Edit T a) = (A.G o).d a :=
  eq_ext (fun b => (s.change o Edit.valid_zero b).dom)
    (fun b x => by rw [(s.change o Edit.valid_zero b).val, s.quiet, add_zero])


structure Recorded (l : A.Loop) (r : Render a) (send : A.Clips a) (ch cv : T.I → ℝ) : Prop
    extends (l.tracks a).ur.RecoversPair (A.edited r.o r.q) r.desk ch cv where
  lifts {x} : x ∈ (A.edited r.o r.q).dom →
    (l.tracks a).ur.LiftsPair (A.edited r.o r.q) r.desk ch cv (send x) x

lemma record {send : A.Clips a} (st : l.Stereo send) (o)
    {q : Edit T a} (hq : q.Valid) (N extra) :
    ∃ ch cv, Recorded l (A.render o q N extra) send ch cv := by
  let := l.good.rich
  obtain ⟨_,_,p⟩ := st.recovers o
  have t := s.tune o hq N extra
  have f := (s.faithful o hq N extra).switch
  have g := s.switch o hq
  refine ⟨_,_,(t false).recoversPair (t true) f g (l.full a) p.toRecoversPair,
    fun hx => (t false).liftsPair (t true) f g (p.lifts ?_)⟩
  exact ⟨by rw [← g.h.dom]; exact hx.1, by rw [← g.v.dom]; exact hx.2⟩

end Loud
end Arena.Loop
end OAI.NumberTheory.Langlands.BlochKato.SR
