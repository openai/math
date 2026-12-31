module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Loop
public import OAI.NumberTheory.Langlands.BlochKato.SR.Blend

/-!
# Recovering in both orientations

Choose clips that lift bare degree values at every point in the joint domain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Cal EN Lab Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n m : ℕ} {B : Movie K n m} {S : Roll K} {T : Screen B S} {a : T.R}

namespace Arena

variable {A : Arena T} (l : A.Loop)

/-- Bare-degree recovery plus simultaneous lifting on the joint domain. -/
structure Loop.Side (o : Bool) (send : A.Clips a) (ch cv : T.I → ℝ) : Prop
    extends (l.tracks a).ur.RecoversPair (A.corePair o a) (fun i => T.keep o i a) ch cv where
  lifts {x} : x ∈ (A.corePair o a).dom →
    (l.tracks a).ur.LiftsPair (A.corePair o a) (fun i => T.keep o i a) ch cv (send x) x

structure Loop.Stereo (send : A.Clips a) : Prop where
  sees x : A.Sees x (send x)
  recovers o : ∃ ch cv, l.Side o send ch cv

lemma Loop.Side.flip {send : A.Clips a} {ch cv}
    (s : l.Side false send ch cv) : l.Side true send cv ch where
  h := s.v
  v := s.h
  mix {u v} hu hv := by
    rw [show (fun i => u * cv i + v * ch i) = (fun i => v * ch i + u * cv i)
      from funext (fun _ => add_comm ..)]
    exact ((s.mix hv hu).same ((A.corePair false a).mix_swap u v).symm).same_stage
      (.of_forall fun i => ((T.keep false i a).mix_swap u v).symm)
  lifts hx :=
    let hy := s.lifts ⟨hx.2,hx.1⟩
    ⟨hy.v,hy.h⟩

lemma Loop.stereo (a : T.R) : ∃ send : A.Clips a, l.Stereo send := by
  obtain ⟨ch,cv,h⟩ := l.recovers a
  let := l.good.rich
  have sel (x) : ∃ u, A.Sees x u ∧ (x ∈ (A.bare a).dom →
      (l.tracks a).ur.LiftsPair (A.bare a) (fun i => T.keep false i a) ch cv u x) := by
    by_cases hx : x ∈ (A.bare a).dom
    · obtain ⟨_,s⟩ := h.exists_lift hx
      exact ⟨_, ((l.tracks a).realizes ..).mp s.h.realizes, fun _ => s⟩
    exact ⟨A.rough a x,by simp [Sees,rough],fun g => (hx g).elim⟩
  choose send see lift using sel
  have s : l.Side false send ch cv := ⟨h,fun hx => lift _ hx⟩
  exact ⟨_,see,fun | false => ⟨_,_,s⟩ | true => ⟨_,_,s.flip l⟩⟩

end Arena
end OAI.NumberTheory.Langlands.BlochKato.SR
