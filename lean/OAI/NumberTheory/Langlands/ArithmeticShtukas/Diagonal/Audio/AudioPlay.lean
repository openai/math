module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Sampling
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Still.Staged

/-!
# Audio from playback
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal

open scoped Ac Topology
open Filter

open FundamentalCurve

variable [GenericKit.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] [Evaluators T.K]

theorem Audio.good_of_plays {L : T.Lock} {w : Audio L} {A : T.Atlas}
    {e : (B.prime w.d.p).Eval} {s : Still T.D.sub.sys w.V} {f : Cantata w.d w.V}
    (hs : s.Staged e) (hc : Chorus w.d s f) (hr : Rhythm w.d f A)
    (hp : Recording.Plays s f w.r) :
    w.Good A := by
  refine ⟨e, f, hp.good, hp.F, hp.swing, ?_, hc.warm, hr, ?_⟩
  · intro _ x
    exact hc.jump _ ((T.atLevel_anti hp.good) x.property)
  · intro _ _ _ _ _ x _
    rw [hp.still]
    exact hs _ _ (fun i => L.unarySub.incl (x i)) _


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal
