module

public import OAI.NumberTheory.Langlands.BlochKato.Energy
public import OAI.NumberTheory.Langlands.BlochKato.MirrorCore
import OAI.NumberTheory.Langlands.BlochKato.MirrorPickup
import OAI.NumberTheory.Langlands.BlochKato.HS.TraceBasic

/-! # Mirror symmetry of engine energy laws -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Engine

open EN Lab _root_.MeasureTheory
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}

lemma flip_free_dom (E : Engine B) (A) :
    (E.flip.free A).dom = (E.free A).dom := (E.free A).swap_dom

lemma flip_base (E : Engine B) (A) :
    (E.flip.free A).mix 1 1 = (E.free A).mix 1 1 :=
  congrArg (fun f : Family E.X => f A) (E.free.flip_mix 1 1)

lemma Energy.flip (h : E.Energy) (hs : B.score.Sound) : E.flip.Energy where
  ordinary P hv := by
    rw [flip_obj, flip_cost]
    refine (h.ordinary _ hv.unflip).swap.post B.turnScore.toLinearMap
      (fun _ => (B.turnScore.norm_map _).le) ?_
    intro x _ y _
    rw [map_sub]; rfl
  spectral hv _ hx _ hf := by
    rw [flip_spectral hs _ hf, flip_w, flip_w, Script.flip_zero,
      ← map_sub, Surface.turn_inner hs]
    exact h.spectral hv.flip ⟨hx.2,hx.1⟩ (Surface.turn_kernel hs hf).1
  field P hv _ t ht := by
    obtain ⟨_,_,_,_,tr,read⟩ := h.field _ hv.unflip _ (allows_rev P t ht)
    unfold Field
    rw [flip_obj, flip_net P t ht, flip_free_dom]
    refine ⟨_,_,_,_,tr.swap,fun v hb => ?_⟩
    obtain ⟨u,c,r⟩ := read _ (pickup_rev P t v hs hb)
    rw [charge_rev P v hs] at c
    refine ⟨u,c,fun x hx => ?_⟩
    rw [flip_background P v hs, flip_signal P t v hs hb]
    exact r x hx
  dark hp r hr _ x hx := by
    exact (Measure.measurePreserving_swap.integrable_comp_of_integrable
      (h.dark hp (inv_pos.mpr hr) (x := x) ⟨hx.2,hx.1⟩)).const_mul r

lemma Background.flip (h : E.Background) : E.flip.Background where
  spectral hx hy e := by
    rw [flip_base] at hx hy
    rw [flip_w, flip_w, B.turnScore.isometry.dist_eq, Script.flip_zero]
    exact h.spectral hx hy e
  dark hp r hr _ _ _ _ y _ b hx hy e := by
    rw [flip_base] at hx hy
    rw [← integral_swap_leg]
    simp only [flip_dark, Prod.swap_swap, ← mul_sub, abs_mul, abs_of_pos hr, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.dark hp (inv_pos.mpr hr) hx hy e) hr.le).trans_eq ?_
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt hr.le]

lemma Sound.flip (h : E.Sound) (hs : B.score.Sound) : E.flip.Sound :=
  ⟨h.toWorks.flip,h.energy.flip hs,h.background.flip⟩

end OAI.NumberTheory.Langlands.BlochKato.Engine
