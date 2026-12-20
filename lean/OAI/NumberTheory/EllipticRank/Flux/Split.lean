module
public import OAI.NumberTheory.EllipticRank.Flux.Score

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

variable {u : Form p} {a b : p.Seat} {r : a.X ⟶ₕ b.X} {s : b.X ⟶ₕ a.X}

/-- A section landing lifts in U witnesses equality in the splicing bound. -/
theorem Score.split_eq (h : Score u) (hr : Moves a b r) (hs : Moves b a s)
    (e : r.comp s = Hom.id _) (U : a.X.Sub) (k : s.image (r.image U) ≤ U) :
    u a U = u a (U ⊓ r.ker) + u b (r.image U) := by
  refine le_antisymm (h.split hr U) ?_
  let W := U ⊓ r.ker
  have z₁ : s.preimage W = ⊥ := by
    apply le_bot_iff.mp
    have g := s.preimage_mono (show W ≤ r.preimage ⊥ from inf_le_right)
    rwa [← Hom.preimage_comp,e, Hom.id_preimage] at g
  have z₂ : s.image (r.image U) ⊔ W = U := by
    refine HX.Obj.Sub.eq_of_le_of_dim_ge (sup_le k inf_le_left) ?_
    have d := s.splice_dim (r.image U) W
    rw [z₁,inf_bot_eq,HX.Obj.Sub.dim_bot] at d
    linarith [r.dim_inf_ker_add_image U]
  have d := h.splice hs (r.image U) W
  rw [z₁,z₂,inf_bot_eq,h.bot,zero_add,add_comm] at d
  exact d

theorem Score.inject (h : Score u) (hs : Moves b a s) (hr : Moves a b r)
    (e : r.comp s = Hom.id _) (U : b.X.Sub) :
    u a (s.image U) = u b U := by
  have z₁ : r.image (s.image U) = U := by rw [←Hom.image_comp,e,Hom.id_image]
  have z₂ : s.image U ⊓ r.ker = ⊥ := by
    rw [←Hom.image_inf_preimage,Hom.ker,← Hom.preimage_comp,e,Hom.id_preimage,
      inf_bot_eq,Hom.image_bot]
  rw [h.split_eq hr hs e (s.image U) (by rw [z₁]),z₁,z₂,h.bot,zero_add]
