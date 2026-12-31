module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.Pipe.Action
import OAI.NumberTheory.Langlands.BlochKato.TP.Torch.Studio.FoldSong

/-!
# Internal additive maps split onto their images

Combine kernel exactness with existence of retractions from folding.
Apply this also to express list systems for a join.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Torch

namespace Studio

open ArithmeticIntersections Toric Toric.Axis Filter Topology

variable {g : ℕ} {i j : Pool}
open Stage

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
variable {S S' : Script V} {T : Script W}

lemma Pipe.section_exists (p : Pipe V W) [Module ℚ V] (hs : Tuned g S) (e : p.im S = T) :
    ∃ s, (p.tune g e.le).comp s = Tune.id (song g T) := by
  subst T
  obtain ⟨t, ht⟩ := (p.tuned_null hs).retract_rise p.null_le
  refine (p.tune_epi hs).section_of_kernel ((rise g p.null_le).comp t)
    (by rw [Tune.comp_assoc, p.tune_null, Tune.zero_comp]) (fun i x hx => ?_)
  obtain ⟨y,rfl⟩ := p.tune_exact _ hx
  exact congrArg (fun r : Tune (song g (p.null S)) _ =>
      (rise g p.null_le).atI (r.atI y)) ht

private def left : Pipe (V × V) V := ⟨fun _ => AddMonoidHom.fst V V⟩
private def right : Pipe (V × V) V := ⟨fun _ => -(AddMonoidHom.snd V V)⟩
private def delta : Pipe (V × V) V :=
  ⟨fun _ => AddMonoidHom.fst V V - AddMonoidHom.snd V V⟩

lemma Tuned.parts [Module ℚ V] (h : Tuned g S) (k : Tuned g S') :
    ∃ a b, (rise g le_sup_left).comp a + (rise g le_sup_right).comp b =
      Tune.id (song g (S ⊔ S')) := by
  let D := both S S'
  have hd : Tuned g D := ⟨h.tame.duo k.tame,h.small.duo k.small⟩
  have e : delta.im D = S ⊔ S' := SetLike.coe_injective (as_join S S').symm
  obtain ⟨s,hs⟩ := delta.section_exists hd e
  have el : left.im D ≤ S := left.sends_iff.mpr fun _ x => x.1
  have er : right.im D ≤ S' := by
    refine right.sends_iff.mpr ?_
    intro x
    induction x using Germ.inductionOn
    exact fun hx => S'.neg_mem hx.2
  refine ⟨(left.tune g el).comp s,(right.tune g er).comp s,?_⟩
  rw [Tune.comp_assoc,Tune.comp_assoc,← Tune.add_comp,← hs]
  refine congrArg (Tune.comp · s) (Tune.ext fun i z => out_mono i ?_)
  obtain ⟨x,_,hx⟩ := sung z
  change (out g S).atI ((left.tune g el).atI z) + (out g S').atI ((right.tune g er).atI z) =
    (out g (S ⊔ S')).atI ((delta.tune g e.le).atI z)
  rw [← left.tune_sung el hx, ← right.tune_sung er hx, ← delta.tune_sung e.le hx,
    ← map_add]
  exact congrArg _ (funext fun _ => funext fun _ => (sub_eq_add_neg ..).symm)

end Studio
end OAI.NumberTheory.Langlands.BlochKato.TP.Torch
