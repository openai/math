module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScreenLaw
public import OAI.NumberTheory.Langlands.PlayLaws

/-!
# Billboard

When the metal performance can be given by a play, the whole
look towards the tester is module-compatible.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt

open DG

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  (q : F.Prompt L m A)
  (p : Play q.Y.metal.C A) (e : Performance (F.venue L m).C A)

abbrev posting := p.post F.studio.test.T.bar

structure Billboard : Prop extends q.Lights e where
  coherent : p.Coherent
  rise : Nonempty (q.c.action.ModData p.action q.Y.rise)
  H0 : Nonempty (p.action.ModData q.c.action q.Y.H0)
  factor (a) : q.Y.metal.price.Factor q.Y.metal.price (fun x => p.action x a) (q.c.rank a)
  look : Nonempty (e.action.ModData (q.posting p).action (acFunctor q.gauge.look.h))
  displays (x) : Nonempty (e.action.ModData p.action (acFunctor (q.gauge.atEye x)))

omit [Serre.Available] in
private lemma along {X Y : DGCat.{0}} [Stable X] [Stable Y]
    {A : Ac.{0}} [Tensor A] (e : Performance X A) (t : Play Y A)
    (h : t.orch.Sound) {i}
    (b : e.data.Bridge t.concert.data i) : Nonempty (e.action.ModData t.action i) :=
  ⟨b.modData e.sound h⟩

omit [Serre.Available] in
lemma _root_.OAI.NumberTheory.Langlands.DG.Play.perf_action {X : DGCat.{0}} [Stable X]
    {A : Ac.{0}} [Tensor A] (t : Play X A) (h : t.orch.Sound) :
    (t.performance h).action = t.action :=
  t.orch_action h

attribute [local irreducible] Play.post
lemma billboard (h : p.Coherent)
    (a : q.c.Amplifies q.Y (p.performance h.sound))
    (s : q.Screening (p.performance h.sound)) :
    ∃ e, q.Billboard p e := by
  let t := q.posting p
  obtain ⟨e,l,⟨b⟩,d⟩ := s t.concert (p.posts _)
  obtain ⟨r,z,f⟩ := a
  unfold Displays at d
  rw [Play.perf_action] at r z f d
  exact ⟨e,l,h,r,z,f,along e t (h.post _) b,d⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt
