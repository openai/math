module
public import OAI.NumberTheory.BSD.C10.Stage.Power
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditioning on the spectator ordinate

Fixing the spectator sample in a stage on I+J letters gives
a legitimate stage on the first I letters, split extension of
the original one: attach all spectator positions to any active position.
At a left probe the local rank/degree quantities use exactly the same
geometric inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

namespace XStage

variable {Ω : Sample} (s : XStage .unit Ω) (I J : Idx) (y : J → Ω)

@[implicit_reducible] def peek : XStage I (Ω.pow I) where
  p := (s.pow (I.sum J)).p
  B := (s.pow (I.sum J)).B.submatrix id Sum.inl
  X x := (s.pow (I.sum J)).X (Sum.elim x y)
  cont := by
    refine (s.pow (I.sum J)).cont.comp (f := fun x => Sum.elim x y) ?_
    apply continuous_pi
    rintro (i|j)
    · exact continuous_apply i
    · exact continuous_const
  ok _ := (s.pow _).ok _

theorem peek_B (v : QCol I) :
    (s.peek I J y).B * v = (s.pow (I.sum J)).B * Matrix.fromRows v 0 := by
  ext a b : 1
  simp [peek, Matrix.mul_apply, Fintype.sum_sum_type]

def peekEmb : (s.pow I).Emb (s.peek I J y) where
  emb := s.p.inj I (I.sum J) .inl
  B := (s.aligned_inj I (I.sum J) .inl).B_sub Sum.inl_injective
  X x := (s.aligned_inj I (I.sum J) .inl).X (Sum.elim x y)

theorem split_peek [Nonempty I] :
    ∃ loc, (s.peek I J y).Split (.pow I Ω) loc ∧
      ∀ a, loc ((s.peekEmb I J y).anc a) = a.1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let r : I.sum J → I := Sum.elim id (fun _ => i)
  have h := s.split_pow (I.sum J)
  refine ⟨fun a => r a.1, ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact fun _ _ _ => rfl
  · exact ⟨fun x a j ne => h.B.cross (Sum.elim x y) a (.inl j)
      (fun e => ne (congrArg r e)), fun _ _ _ _ _ => rfl⟩
  · refine ⟨fun x a b ne => h.X.cross (Sum.elim x y) a b (fun e => ne (congrArg r e)),
      fun x x' a b eq => h.X.locality (Sum.elim x y) (Sum.elim x' y) a b ?_⟩
    rcases a with ⟨j|j, _⟩
    · exact eq
    · rfl

end XStage

namespace Sample
open MeasureTheory

variable {Ω Λ : Sample}

private theorem prod_bound {f : Ω × Λ → ℝ} (hf : Integrable f (Ω.law.prod Λ.law))
    {b : ℝ} (h : ∀ y, Ω.mean (fun x => f (x,y)) ≤ b) :
    (Ω.prod Λ).mean f ≤ b := by
  rw [(Ω.prod Λ).mean_integral hf]
  change ∫ p, f p ∂(Ω.law.prod Λ.law) ≤ b
  rw [integral_prod_symm f hf]
  have e : b = ∫ _:Λ, b ∂Λ.law := by simp
  rw [e]
  apply integral_mono_ae hf.integral_prod_right (integrable_const b)
  exact hf.prod_left_ae.mono fun y hy => (Ω.mean_integral hy).symm.trans_le (h y)

theorem mean_elim_le {I J : Type} [Fintype I] [Fintype J]
    {f : (I ⊕ J → Ω) → ℝ} (hf : Integrable f (Ω.pow (I ⊕ J)).law)
    {b : ℝ} (h : ∀ y, (Ω.pow I).mean (fun x => f (Sum.elim x y)) ≤ b) :
    (Ω.pow (I ⊕ J)).mean f ≤ b := by
  rw [← mean_pull ((Ω.pow I).prod (Ω.pow J)) _ Ω.measure_elim hf]
  exact prod_bound ((Ω.measure_elim.integrable_comp hf.aestronglyMeasurable).mpr hf) h

end Sample

end OAI.NumberTheory.BSD.C10
