module
public import OAI.NumberTheory.EllipticRank.Rebase.BillBase
public import OAI.NumberTheory.EllipticRank.HX.Spell

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

namespace Plates
variable (z : Plates true)
variable {X Y Z : z.C.Obj}

/-- Adapted from Flux/Charge. -/
theorem spell_rule {f : X ⟶ₕ Y} (p : Spell f) (U : X.Sub) (V : Y.Sub) :
    z.height (U ⊓ f.preimage V).zone + z.height (f.image U ⊔ V).zone ≤
      z.height U.zone + z.height V.zone := by
  obtain ⟨u,h,rfl⟩ := p
  rw [Sub.zone_inf,Sub.zone_sup,h.zone_image,h.zone_preimage]
  have e : U.zone ⊓ X.num.whereIn u V.zone = U.zone.whereIn u V.zone := by
    ext x
    simp
    exact fun hx _ => U.hi hx
  rw [sup_assoc,sup_eq_right.mpr V.lo,e]
  exact z.Q.ht_whereIn_plain ..

theorem segment_rule {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {i : X ⟶ₕ Y}
    (p : Spell i) (e : g.comp i = f) {L U : Z.Sub} (h : L ≤ U)
    {B : X.Sub} (r : f.image B = U) :
    z.height (f.preimage L ⊓ B).zone - z.height B.zone ≤
      z.height (g.preimage L).zone - z.height (g.preimage U).zone := by
  have gen : i.image B ⊔ g.preimage L = g.preimage U := by
    refine le_antisymm (sup_le ?_ (g.preimage_mono h)) ?_
    · rw [← Hom.image_le,← Hom.image_comp,e,r]
    · rw [← r,← e,Hom.image_comp,Hom.preimage_image,sup_comm g.ker]
      exact sup_le_sup le_rfl (g.ker_le_preimage _)
  have s := z.spell_rule p B (g.preimage L)
  rw [gen, ← Hom.preimage_comp, e, inf_comm] at s
  linarith

theorem columns_rule {f : X ⟶ₕ Z} {g : X ⟶ₕ Z} {i : X ⟶ₕ X}
    (p : Spell i) (e : g.comp i = f) (r : f.Surjective) {L U : Z.Sub}
    (w : Z.Sub) (h : w ≤ L) :
    z.height (g.preimage L).zone - z.height (g.preimage U).zone ≤
      z.height (f.preimage L).zone - z.height (f.preimage U).zone +
      (z.height (g.preimage w).zone - z.height (f.preimage w).zone) := by
  have a := z.segment_rule p e h (r.image_preimage L)
  rw [inf_eq_left.mpr (f.preimage_mono h)] at a
  have b := z.segment_rule p e (le_top (a := U)) (r.image_preimage _)
  rw [Hom.preimage_top,Hom.preimage_top,inf_top_eq] at b
  linarith

variable [z.G.Small Quota]
variable (c : Quote) (f : z.Cart)

abbrev emitCart := z.emitCols c.s c.x c.y f

theorem emitCart_last :
    (z.emitCart c f).comp (Hom.inr ..) = z.ev c.s c.y := by
  ext
  simp [emitCart,emitCols]

theorem emitCart_surj [Rooted z] (hs : z.Live c.s) (hy : z.Wide c.y) :
    (z.emitCart c f).Surjective := by
  intro _ x
  obtain ⟨y,rfl⟩ := z.ev_surj hs hy.width (by trop) x
  rw [← z.emitCart_last c f]
  exact ⟨_, (Hom.comp_apply ..).symm⟩

end Plates

namespace Span
variable {z : Plates true} [z.G.Small Quota] [Rooted z] (b : Span z)

theorem guard_cart {c : Quote} (hs : z.Live c.s) (hy : z.Wide c.y) (f : z.Cart) :
    z.height (b.guard c.s c.y).zone ≤ z.costCart c f b.L - z.costCart c f b.U := by
  have s := z.segment_rule (Spell.ofDesc (Descends.inr ..)) (z.emitCart_last c f)
    (z.restrict_mono b.le _) (b.syncU.ev_eq hs hy.width (by trop))
  rw [b.syncU.flat_restrict,sub_zero] at s
  exact s

end Span

end OAI.NumberTheory.RankCircuits.Square
