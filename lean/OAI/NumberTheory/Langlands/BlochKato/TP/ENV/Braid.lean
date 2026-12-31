module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wink
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Tinted.Triangle
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Reversal
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Optics
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Spokes.SpokesMatch

/-!
# Movement coherence through ordinary peek coordinates

At any price the move is, on carrying into the base by peeks and
forgetting unary fees, the usual ordinary transport. Thus shrink,
raise, reversal and triangle equations need no bookkeeping of actual
prices against each other. The conclusion still holds at any fee that
pays both sides.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Studio Local Fabric DC
open scoped LiftChain

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {X : Warp R (Paint K)}
  {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
  {S : Shader p I} {T : Staff X I} {O : Coat S T}
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} {D : Finset (Place ℚ)}
  {x y z : ℕ} {E : Seam K}
  {ax cx ay cy l h b : ℝ}
  {r s t : Paint K}
  (c : O.Crew ρ D) (o : Orchestra X ρ D)
  {l' h' b' : ℝ} {E' : Seam K}
  (e : O.Price D x y E ax cx ay cy l h b r)

open Ghost Armor

local notation "sp" m:max => Fabric.powSpokes (X.F m) I
local notation "mv" m:max x:max y:max E:max a:max c:max u:max v:max r:max =>
  Warp.CoOp.op (T.move x y E a c u v r) m
local notation "rs" m:max x:max a:max c:max u:max v:max =>
  Warp.CoOp.op (T.raise x a c u v) m
local notation "patchF" m:max x:max a:max c:max => Warp.F (T.patch x a c) m

namespace Coat.Crew

include c o e

theorem move_matches (f : O.Price D x y E ax cx ay cy l' h' b' s) (m) :
    (mv m x y E ax cx ay cy r).Matches (mv m x y E ax cx ay cy s) := by
  obtain ⟨d,V,v⟩ := o.music m e.ne e.neat
  apply (c.edge o m e.ne e.neat x ax cx).matching
  apply c.wink_cancel
  rw [c.wink_move e v,c.wink_move f v]

theorem move_raise {ax' cx' ay' cy'}
    (f : O.Price D x y E ax' cx' ay' cy' l' h' b' s)
    (sx : S.Step ax cx ax' cx') (sy : S.Step ay cy ay' cy') (m) :
    (((rs m x ax cx ax' cx').cut (Set.empty_subset _)).putL (mv m x y E ax cx ay cy r)).Matches
      ((mv m x y E ax' cx' ay' cy' s).putR
        ((rs m y ay cy ay' cy').cut (Set.empty_subset _))) := by
  obtain ⟨d,V,v⟩ := o.music m e.ne e.neat
  apply (c.edge o m e.ne e.neat x ax' cx').matching
  apply c.wink_cancel
  rw [whisper_putL,whisper_putR,← Ghost.assoc,c.wink_raise x sx,c.wink_move e v,
    ← Ghost.assoc _ ((mv m x y E ax' cx' ay' cy' s).whisper _),c.wink_move f v,
    Ghost.assoc,c.wink_raise y sy]

theorem shrink (f : O.Price D x y E' ax cx ay cy l' h' b' s) (sub : E' ≤ E) (m) :
    ((mv m x y E ax cx ay cy r).restrict
      (edgeCover _ _ _ f.sash.nonneg sub)).Matches (mv m x y E' ax cx ay cy s) := by
  obtain ⟨d,V,v⟩ := o.music m e.ne e.neat
  apply (c.edge o m f.ne f.neat x ax cx).matching
  apply c.wink_cancel
  have k := edgeCover (X.F m) x y f.sash.nonneg sub
  have u : Score ρ (V.map fun g => g.restrict k) :=
    ⟨v.nn,v.snd,v.tint.restrict f.sash.nonneg sub⟩
  rw [c.wink_move f u,c.wink_res e v _ ((sp m).covers k),
    (sp m).block_restrict _ _ k ((sp m).covers k)]

theorem price_shrink (nn : 0 ≤ E') (sub : E' ≤ E) :
    O.Price D x y E' ax cx ay cy l h b r := by
  have h := e.sash.subedge nn sub
  refine ⟨e.ne,h,e.pos,e.eligible,e.oars,fun m => ?_⟩
  have k := edgeCover (patchF m x ax cx) x y nn sub
  obtain ⟨f,j⟩ := (e.grants m).witness
  refine ⟨c.edge o m e.ne (neat h) x ax cx _ ((e.oars.sub .tariff).neg.snd),
    f.restrict k, ?_⟩
  simpa only [Op.restrict_id] using j.restrict k

theorem move_shrink (nn : 0 ≤ E') (sub : E' ≤ E) (m) :
    (mv m x y E ax cx ay cy r).restrict (edgeCover _ _ _ nn sub) =
      mv m x y E' ax cx ay cy r :=
  (c.shrink o e (c.price_shrink o e nn sub) sub m).eq

theorem reverse {ay' cy'}
    (f : O.Price D y x E.flip ay' cy' ax cx l' h' b' s)
    (step : S.Step ay cy ay' cy') (m) :
    (((mv m y x E.flip ay' cy' ax cx s).restrict
      (ofRevCover _ x y E)).comp (mv m x y E ax cx ay cy r)).Matches
        ((rs m y ay cy ay' cy').cut (Set.empty_subset _)) := by
  obtain ⟨d,V,v⟩ := o.music m e.ne e.neat
  obtain ⟨d',U,u⟩ := o.music m f.ne f.neat
  have k := ofRevCover (X.F m) x y E
  have i := (sp m).covers k
  have h : (((sp m).block (sp m) U).restrict i).comp ((sp m).block (sp m) V) =
      (Op.id ..).pay (add_nonneg v.nn u.nn) := by
    apply (sp m).ext_entry (sp m)
    intro a n
    rw [(sp m).block_restrict _ _ k i,(sp m).block_comp,
      (sp m).entry_pay,(sp m).entry_id,(sp m).entry_block]
    simp only [Matrix.of_apply,Matrix.map_apply]
    rw [v.tint.reverse u.tint o.sound (o.clips m) (o.spark m) e.ne e.neat]
    split
    · rfl
    · exact (Op.pay_zero _).symm
  have ho := Step.hush (add_nonneg v.nn u.nn)
    (show 0 = d.2 + d'.2 by rw [v.snd,u.snd,add_zero])
  apply (c.edge o m e.ne e.neat y ay' cy').matching
  apply c.wink_cancel
  rw [whisper_comp, c.wink_raise y step, ← Ghost.assoc,c.wink_res f u _ i,
    Ghost.assoc,c.wink_move e v,← Ghost.assoc,← whisper_comp,h,whisper_pay _ ho,
    whisper_id,id_comp]

theorem reverse' {ax' cx'}
    (f : O.Price D y x E.flip ay cy ax' cx' l' h' b' s)
    (step : S.Step ax' cx' ax cx) (m) :
    ((mv m x y E ax cx ay cy r).comp
      ((mv m y x E.flip ay cy ax' cx' s).restrict (ofRevCover _ x y E))).Matches
        ((rs m x ax' cx' ax cx).cut (Set.empty_subset _)) := by
  have hh (F : Seam K) (hf : F = E.flip.flip)
      (p : O.Price D x y F ax cx ay cy l h b r)
      (i : (patchF m x ax cx).Covers {seam x y F} {seam y x E.flip}) :
      (((mv m x y F ax cx ay cy r).restrict i).comp
        (mv m y x E.flip ay cy ax' cx' s)).Matches
          ((rs m x ax' cx' ax cx).cut (Set.empty_subset _)) := by
    subst F
    exact c.reverse o f p step m
  have H := (hh E (by simp) e (revCover _ x y E)).restrict (ofRevCover _ x y E)
  rw [Op.restrict_comp _ _ _ (ofRevCover _ x y E),Op.restrict_restrict,Op.restrict_refl,
    Op.cut,Op.restrict_restrict] at H
  exact H

theorem triangle {az cz l'' h'' b'' E''}
    (f : O.Price D y z E' ay cy az cz l' h' b' s)
    (g : O.Price D x z E'' ax cx az cz l'' h'' b'' t)
    (tri : Triad E.flip E' E'') (m)
    {L} (ring : Ringing (X.F m) L)
    (silent : (patchF m x ax cx).Silent L)
    (i₁ : (X.F m).Covers {seam x y E} L)
    (i₂ : (X.F m).Covers {seam y z E'} L)
    (i₃ : (X.F m).Covers {seam x z E''} L)
    (j₁ : (patchF m x ax cx).Covers {seam x y E} L)
    (j₂ : (patchF m y ay cy).Covers {seam y z E'} L)
    (j₃ : (patchF m x ax cx).Covers {seam x z E''} L) :
    (((mv m x y E ax cx ay cy r).restrict j₁).comp
      ((mv m y z E' ay cy az cz s).restrict j₂)).Matches
        ((mv m x z E'' ax cx az cz t).restrict j₃) := by
  obtain ⟨d,U,u⟩ := o.music m e.ne e.neat
  obtain ⟨d',V,v⟩ := o.music m f.ne f.neat
  obtain ⟨d'',W,w⟩ := o.music m g.ne g.neat
  have k₁ := (sp m).covers i₁
  have k₂ := (sp m).covers i₂
  have k₃ := (sp m).covers i₃
  have h : ((((sp m).block (sp m) U).restrict k₁).comp
      (((sp m).block (sp m) V).restrict k₂)).Matches
        (((sp m).block (sp m) W).restrict k₃) := by
    rw [(sp m).block_restrict _ _ i₁ k₁,(sp m).block_restrict _ _ i₂ k₂,
      (sp m).block_restrict _ _ i₃ k₃,(sp m).block_comp]
    exact (sp m).block_matches (sp m) _ _ fun a n _ l₁ l₂ =>
      u.tint.triangle v.tint w.tint o.sound (o.clips m) (o.echo m) (o.chevron m)
        e.ne f.ne g.ne e.neat f.neat g.neat tri ring i₁ i₂ i₃ l₁ l₂ a n
  apply silent.matching
  apply c.wink_cancel
  rw [whisper_comp, ← Ghost.assoc, c.wink_res e u _ k₁,
    Ghost.assoc, c.wink_res f v _ k₂, c.wink_res g w _ k₃,
    ← Ghost.assoc, ← whisper_comp,
    h.hush (show d'.2 + d.2 = d''.2 by rw [u.snd,v.snd,w.snd,add_zero])]

end Coat.Crew
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
