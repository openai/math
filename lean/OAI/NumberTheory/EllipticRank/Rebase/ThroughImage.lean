module
public import OAI.NumberTheory.EllipticRank.Rebase.Send

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096

open HX.Obj
variable {G : Scale} {κ : Sig G} {C : HX G κ} {o : Obs G}
variable {X Y Z X' Y' Z' : C.Obj}
variable {r : Trace X X'} {s : Trace Y Y'} {t : Trace Z Z'}
variable {L U : X.Sub} {K V : Y.Sub}
variable {f : X ⟶ₕ Y} {f' : X' ⟶ₕ Y'}

theorem Frames.down_cap (h : Frames r L U) (D) : r.down (U ⊓ D) = r.down D := by
  refine le_antisymm (down_mono _ inf_le_right) ?_
  intro _ _ a
  obtain ⟨_,d,m⟩ := mem_down.mp a
  exact m.down (Sub.mem_inf.mpr ⟨h.upper m,d⟩)

theorem Frames.cost (h : Frames r L U) (D) :
    X'.dim - (r.down D).dim = U.leak D - L.leak D := by
  rw [h.dim,h.dim_down, inf_comm D, inf_comm D, Sub.leak,Sub.leak]
  ring

theorem Sends.range_down (h : Sends r s f f') (hr : Frames r L U)
    (hs : Frames s K V) (strict : f.image U = V ⊓ f.range) :
    f'.range = s.down f.range := by
  rw [h.range hr,strict,hs.down_cap]

theorem Sends.central {f f'} (h : Sends r r f f') (g : ∀ D, f.image D ≤ D)
    (D') : f'.image D' ≤ D' := by
  rw [Hom.image_le]; intro _ x' d
  obtain ⟨x,m⟩ := h.source.lift x'
  rw [Hom.mem_preimage,← h.target.pull_iff (h.sends m)]
  exact g _ (f.mem_image_of_mem ((h.source.pull_iff m D').mpr d))

end OAI.NumberTheory.RankCircuits.Square
