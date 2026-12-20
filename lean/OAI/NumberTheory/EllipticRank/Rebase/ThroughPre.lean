module
public import OAI.NumberTheory.EllipticRank.Rebase.ThroughImage
public import OAI.NumberTheory.RankCircuits.Lens.Projector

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

theorem Frames.down_sup (h : Frames r L U) {D E}
    (i : U ⊓ (D ⊔ E) ≤ U ⊓ D ⊔ U ⊓ E) :
    r.down (D ⊔ E) = r.down D ⊔ r.down E := by
  refine le_antisymm ?_ (sup_le (down_mono _ le_sup_left) (down_mono _ le_sup_right))
  intro _ _ a
  obtain ⟨_,d,m⟩ := mem_down.mp a
  obtain ⟨_,g,_,k,rfl⟩ := Sub.mem_sup.mp (i (Sub.mem_inf.mpr ⟨h.upper m,d⟩))
  rw [Sub.mem_inf] at g k
  obtain ⟨_,l⟩ := h.post g.1
  obtain ⟨_,j⟩ := h.post k.1
  exact Sub.mem_sup.mpr ⟨_,l.down g.2,_,j.down k.2,h.eq (l.add j) m⟩

theorem Sends.down_pre (h : Sends r s f f') (D) :
    r.down (f.preimage D) ≤ f'.preimage (s.down D) := by
  intro _ _ a
  obtain ⟨_,d,m⟩ := mem_down.mp a
  exact Hom.mem_preimage.mpr <| (h.sends m).down (Hom.mem_preimage.mp d)

theorem Sends.preimage (h : Sends r s f f')
    (hr : Frames r L U) (hs : Frames s K V) (e : f.image L = K) (D) :
    f'.preimage (s.down D) = r.down (f.preimage D) := by
  refine le_antisymm ?_ (h.down_pre D)
  intro _ x' d
  obtain ⟨x,m⟩ := h.source.lift x'
  rw [Hom.mem_preimage,hs.down_iff (h.sends m),← e,Sub.mem_sup] at d
  obtain ⟨_,d,_,j,w⟩ := d
  obtain ⟨l,a,rfl⟩ := Hom.mem_image.mp j
  refine mem_down.mpr ⟨x-l,?_,by simpa using m.sub (hr.lower.mpr a)⟩
  rwa [Hom.mem_preimage,Hom.apply_sub,← w,add_sub_cancel_right]

theorem Sends.pre_projector {p p'} (h : Sends r r p p')
    (k : p.Projector) {D} (i : p.image D ≤ D) :
    p'.preimage (r.down D) = r.down (p.preimage D) := by
  refine le_antisymm ?_ (h.down_pre D)
  intro _ x' d
  obtain ⟨x,m⟩ := h.source.lift x'
  have hr := h.source.frame
  rw [Hom.mem_preimage, hr.down_iff (h.sends m), Sub.mem_sup] at d
  obtain ⟨_,d,l,a,w⟩ := d
  refine mem_down.mpr ⟨x-l,?_,by simpa using m.sub (hr.lower.mpr a)⟩
  rw [Hom.mem_preimage, Hom.apply_sub, ← k.twice x, ← w, Hom.apply_add, add_sub_cancel_right]
  exact i (p.mem_image_of_mem d)

theorem Sends.projector_dim {p p'} (h : Sends r r p p')
    (hr : Frames r L U) (k : p.Projector) :
    p'.range.dim = (p.image U).dim - (p.image L).dim :=
  h.dim_range hr hr <| le_trans
    (le_inf inf_le_right (inf_le_left.trans (p.image_le_range _)))
    (k.inf_range L)

end OAI.NumberTheory.RankCircuits.Square
