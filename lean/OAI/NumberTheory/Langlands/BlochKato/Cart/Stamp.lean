module

public import OAI.NumberTheory.Langlands.BlochKato.Roll
public import OAI.NumberTheory.Langlands.DegreesRestrict
public import OAI.NumberTheory.Langlands.UltraRealization.RecoveryTheory
public import OAI.NumberTheory.Langlands.BlochKato.Wobble
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Stamping

Strong realization of objectives from the stage on the raw
space. Time-independent representatives are lifts.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Section Mark _root_.MeasureTheory _root_.Filter _root_.Topology TimeGroup

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
  {A : Lab finiteKit} {C : Cart F}

namespace Cart

@[expose]
def Stamp (C : Cart F) (w : Place A) (f : Concave (State C.X A))
    (g : ℕ → Concave (Score2 F.Generic)) : Prop :=
  ∃ p, f.ExactOn p (C.draw w) ∧ (∀ n, (g n).dom = p.dom) ∧
    Wobble p.dom p (fun n => g n)

variable {w : Place A} {f : Concave (State C.X A)} {g : ℕ → Concave (Score2 F.Generic)}
  {D : DegreePair (State C.X A)} {H : ℕ → DegreePair (Score2 F.Generic)}

lemma stamp_mix (s : C.Stamp w D.h (fun n => (H n).h))
    (t : C.Stamp w D.v (fun n => (H n).v)) (a b : ℝ) :
    C.Stamp w (D.mix a b) (fun n => (H n).mix a b) := by
  obtain ⟨p,ep,dp,zp⟩ := s
  obtain ⟨q,eq,dq,zq⟩ := t
  let r : DegreePair (Score2 F.Generic) :=
    ⟨p,q,by rw [← dp 0,← dq 0]; exact (H 0).nonempty⟩
  have e : D.ExactOn r (C.draw w) := ⟨ep,eq⟩
  refine ⟨_, e.mix a b, fun n => ?_, ?_⟩
  · exact congrArg₂ (· ∩ ·) (dp n) (dq n)
  · exact ((zp.restrict Set.inter_subset_left).mul (DegreePair.pos_pos a).le).add
      ((zq.restrict Set.inter_subset_right).mul (DegreePair.pos_pos b).le)

lemma Stamp.recovers (s : C.Stamp w f g) (iso) :
    (C.run w iso).Recovers f g 0 := by
  obtain ⟨_,e,d,z⟩ := s
  refine ⟨fun x t ht => ?_, fun x t ht => ?_⟩
  · simp only [run,one_pow,one_mul,Pi.zero_apply,sub_zero,e.M ht]
    exact (z.M d _ ht).mono_left UFrame.omega_le_atTop
  · simp only [UltraRealization.Realizes,run,one_mul,e.prox ht]
    exact (z.prox d _ ht).mono_left UFrame.omega_le_atTop

lemma Stamp.lifts (s : C.Stamp w f g) (iso) {x} (hx : x ∈ f.dom) :
    (C.run w iso).Lifts f g 0 (fun _ => C.draw w x) x := by
  obtain ⟨_,e,d,z⟩ := s
  have a := e.mem.mp hx
  refine ⟨by simp [UltraRealization.Realizes,run],hx,.of_forall (fun n => (d n).symm ▸ a),?_⟩
  simp only [UltraRealization.value,run,one_pow,one_mul,Pi.zero_apply,sub_zero,e.eq hx]
  exact (z.tendsto a).mono_left UFrame.omega_le_atTop

lemma stamp_recovers (s : C.Stamp w D.h (fun n => (H n).h))
    (t : C.Stamp w D.v (fun n => (H n).v)) (iso) :
    (C.run w iso).RecoversPair D H 0 0 := by
  refine ⟨s.recovers iso,t.recovers iso,fun _ _ => ?_⟩
  simp only [Pi.zero_apply,mul_zero,add_zero]
  exact (stamp_mix s t _ _).recovers iso

end Cart
end OAI.NumberTheory.Langlands.BlochKato
