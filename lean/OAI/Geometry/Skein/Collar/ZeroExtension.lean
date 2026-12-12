import OAI.Geometry.Skein.Collar.SmoothFamilies
import OAI.Geometry.Skein.FramedCurve.Pushforward

/-!
A unary embedding covering each input fiber acts on fields by extension by zero.
-/

namespace OAI.Geometry.Skein.Collar.UnaryEmbedding

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Function
open EnhancedSewing PhasedTangle FramedFamily

variable {h : PhaseMode} {a b : BoundaryColor h} (p : UnaryEmbedding a b)

def Spans : Prop := ∀ x, Surjective (p.profile x).mapBand

variable {ι : Type} [Finite ι]

private lemma no_pixel (r : ActivePlacement (fun _ : ι => a) b) (e : ∀ i, r.embeddings i =
      p.toEmbedding)
    {y} (hy : y ∉ range p.base) (t) :
    r.gapLabel y t = 0 := by
  apply r.gapLabel_eq
  refine ⟨none, false, Set.ext ?_, (p.outside y false hy).symm⟩
  rintro ⟨i, x, hx⟩
  rw [e] at hx
  exact (hy ⟨x, hx⟩).elim

lemma zeroOutside (s : p.Spans) (r : ActivePlacement (fun _ : ι => a) b)
    (e : ∀ i, r.embeddings i = p.toEmbedding) (u) (y) (hy : y ∉ range p.ambient.f) :
    r.actOnField u y = 0 := by
  rw [r.actOnField_of_not_covered]
  · by_cases h : y ∈ range b.region.slot
    · obtain ⟨⟨z, t⟩, rfl⟩ := h
      have hz : z ∉ range p.base := by
        rintro ⟨x, rfl⟩
        obtain ⟨t, rfl⟩ := s x t
        exact hy ⟨_, p.slot x t⟩
      rw [r.gapField_slot, p.no_pixel r e hz, extendConstant_zero, send_zero]
    · exact r.gapField_core h
  · intro g
    obtain ⟨i, hi⟩ := mem_iUnion.mp g
    rw [e] at hi
    exact hy hi

open FramedCurve

lemma carry_activePlacement (s : p.Spans) (r : ActivePlacement (fun _ : ι => a) b)
    (e : ∀ i, r.embeddings i = p.toEmbedding) (u : ι → Field (Inner a.region.chamber)) (i : ι) :
    PushesFrame p.ambient (u i).frame (r.actOnField u).frame where
  back' := by
    have g := r.gaugePull_actOnField u i
    rw [e] at g
    exact congrArg Field.frame g
  off y hy := congrArg Fiber.frame (p.zeroOutside s r e u y hy)

lemma carries (s : p.Spans) (x : DecoratedTangle a.background) :
    PushesFrame p.ambient x.tangle.w (p.compatibleEmbeddings.op.insert (fun _ => x)).tangle.w :=
  p.carry_activePlacement s p.compatibleEmbeddings (fun _ => rfl) (fun _ => x.field) ()

end

end OAI.Geometry.Skein.Collar.UnaryEmbedding
