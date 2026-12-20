module
public import OAI.NumberTheory.EllipticRank.Arrow.Booth
public import OAI.NumberTheory.EllipticRank.Arrow.Concert

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Performance
open OAI.NumberTheory.RankCircuits NSA Growth
open Gate Gems Arrow
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod

variable (z : Performance) [z.Airy] (m : FQ.Mill z.input)

private theorem rect_lane (i j k) :
    ((z.returnTo m i).comp (z.solo m j)).Links (z.strike m k) (z.strike m k) := by
  obtain ⟨a,e⟩ := z.proj_lane i j
  unfold returnTo solo; rw [← byMap_comp, ← e]
  exact z.strike_lane m k a

theorem stable_rect :
    (z.concert m).Stable (z.returnTo m 0).range := by
  intro k
  rw [Hom.image_le_iff]
  intro x hx
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hx
  rw [Hom.mem_range]
  have h := (z.rect_lane m 0 0 k).app (z.returnTo m 0 x)
  simp only [Hom.comp_apply,solo_return] at h
  exact ⟨_,h⟩

/-- Action after unpadding. All pad projections intertwine,
since action on hall commutes with pad matrix units.
Thus hall action is repetition of recital; `recital_active`
transfers the relative kernel bound. -/
def recital : Housing.Action z.env z.stock (z.booth m) :=
  (z.concert m).pullback _ (z.return_mono m 0) (z.stable_rect m)

abbrev act := (z.recital m).atKey

private theorem link_zero (k) :
    (z.returnTo m 0).Links (z.act m k) (z.strike m k) := by
  unfold Hom.Links
  ext x
  simpa only [Hom.comp_apply,act,recital] using (z.concert m).apply_pullback _ (z.return_mono m 0) (z.stable_rect m) k x

theorem link_pick (i k) :
    (z.solo m i).Links (z.strike m k) (z.act m k) :=
  (z.link_zero m k).of_comp_mono (z.return_mono m 0) (z.rect_lane m 0 i k)

private theorem simplify {X : m.C.Obj} (f : z.booth m ⟶ₕ X) (i) :
    (f.comp (z.solo m i)).comp (z.returnTo m i) = f := by ext; simp

theorem link_poke (i k) :
    (z.returnTo m i).Links (z.act m k) (z.strike m k) := by
  rw [← z.simplify m (z.returnTo m i) 0]
  exact (z.rect_lane m i 0 k).comp (z.link_zero m k)

theorem link_strut (M k) :
    ((z.booth m).byMap (z.booth m) (z.strut M)).Links (z.act m k) (z.act m k) := by
  rw [← z.simplify m ((z.booth m).byMap (z.booth m) (z.strut M)) 0]
  refine Hom.Links.comp ?_ (z.link_zero m k)
  apply (z.link_zero m k).of_comp_mono (z.return_mono m 0)
  obtain ⟨a,e⟩ := z.block_lane 0 0 M
  unfold returnTo solo; rw [← byMap_comp, ← byMap_comp, ← e]
  exact z.strike_lane m k a

theorem ht_act (k) : m.ht (z.act m k).graph.zone = 0 :=
  le_antisymm
    (((z.link_pick m 0 k).weight_epi (z.solo_epi m _) m.ht_isWeight).trans_eq (z.ht_strike m k))
    (m.ht_isWeight.nonneg _)

theorem recital_active {a tol} (h : z.Ready tol a) (nn : 0 ≤ tol) (mod : z.G.Mod tol) :
    ((z.recital m).gate a).ker.dim ≤ z.G.res tol * (z.booth m).dim := by
  have l := Hom.Links.many_pi z.Pad (fun i => z.link_pick m i (.inr a))
  have e := l.kernel (z.solos_bijective m)
  rw [Hom.kernel_many, card_pad] at e
  change (z.play m a).ker.dim = _ * ((z.recital m).gate a).ker.dim at e
  apply le_of_mul_le_mul_right _ z.pad_pos_res
  rw [mul_comm _ (z.G.res _), ← e, mul_assoc, mul_comm _ (z.G.res _), dims_booth]
  exact z.play_active m h nn mod

end OAI.NumberTheory.EllipticRank.Casting.Performance
