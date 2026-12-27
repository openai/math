module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rect.Backdrop.Soil
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Surface
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Spout
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.SoundG.Repr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.Fork

/-!
# Scalar packet restrictions in sharp coordinates

AQ-ground functoriality and sharp support. We calculate using a
point window exactly covering the footprints of the packets
involved. For same-face restrictions the projection is even split
epic over this support, because it is a sectionwise epimorphism in
the window, with projective target there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

open _root_.CategoryTheory CategoryTheory Limits Rect

variable {τ υ ξ : ℕ}
variable {C : Context} {p q r : Packet} {D E G : Backdrop C}

namespace WX

variable {W : WX C} {i : W.α}

namespace Box.SeesG
variable {g : Glass C.R} {x y : W.Box} {X Y : Dress C}

private lemma dead_cut (hx : x.SeesG g i X) (z : 0 ∈ x.ps) : IsZero (X.rawG g) := by
  have id : (x.slotG g).map (𝟙 x.d) = 0 :=
    (QSlot.killed _ z).eq_zero _ (by simp)
  have o : 𝟙 (x.secG g) = 0 :=
    ((Γ _).map_id _).symm.trans
      ((congrArg (sections _ _).map id).trans (Functor.map_zero ..))
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← hx.send_id,o,hx.send_zero]

private lemma seen_split (hx : x.SeesG g i X) (hy : y.SeesG g i Y)
    (one : Subsingleton W.α)
    {f : x.secG g ⟶ y.secG g} (e : Epi f) :
    ∃ v, v ≫ hx.send hy f = 𝟙 _ ∧ v.over (g.live (W.support i)) := by
  obtain ⟨_,⟨t⟩⟩ := (hy.sound one).repr
  have : Projective (y.secG g) := Projective.of_iso t inferInstance
  refine ⟨hy.send hx (Projective.factorThru (𝟙 _) f), ?_, hy.send_over _ _⟩
  rw [← send_comp,Projective.factorThru_comp,send_id]

end Box.SeesG

namespace Anchor

open Backdrop
variable {ps qs : List (Cut W.T)} {x y : W.I}

private lemma dead (h : W.Anchor i D τ p ps x) (z : 0 ∈ p.cuts τ) :
    IsZero (D.ground τ p) := by
  have hz : (W.stamp i).cut 0 = 0 := (W.stamp i).cut.toAddMonoidHom.map_zero'
  exact (h.baseFloor (.rat _) h.base_stamp).dead_cut (h.cut_mem (by rwa [hz]))

theorem cast_plumb (h : W.Anchor i D τ p ps x)
    (k : W.Anchor i E υ q qs y) (b : D ≤ E) (t : Spanway τ p υ q) :
    plumb b t = (h.baseFloor (.rat _) h.base_stamp).send
      (k.baseFloor (.rat _) k.base_stamp) (h.sends k _ t (h.base_mono k b) 1).hom :=
  (h.send_base k (.rat _) t b).symm

theorem cast_res (h : W.Anchor i D τ p ps x) (k : W.Anchor i D υ q qs y)
    (t : Spanway τ p υ q) {d} (hd : W.stamp i d = D.rect) :
    plumb (le_refl D) t = (h.baseFloor (.rat _) hd).send
      (k.baseFloor (.rat _) hd)
      ((Γmap (QSlot.res _ _ _ (h.restr k _ t 1))).app d) := by
  refine (h.send_baseFloor k (.rat _) t le_rfl le_rfl hd hd).symm.trans ?_
  exact congrArg _ (h.sends k (.rat _) t (le_refl d) 1).hom_eq_res_same

end Anchor
end WX

namespace Rect.Gravel

open WX Backdrop

variable (D)

private theorem dead (hp : Here C p.face) (z : 0 ∈ p.cuts τ) : IsZero (D.ground τ p) :=
  let ⟨_,_,_,_,_,h⟩ := D.exists_anchor τ hp
  h.dead z

theorem zero (hp : Here C p.face) : IsZero (D.ground 0 p) :=
  dead D hp (by simpa using p.cut_mem 0)

theorem cell (τ : ℕ) (A : Plate) (ha : Here C A.face) (h : ¬ A.Live) :
    IsZero (D.ground τ (.cell A)) := by
  rw [Plate.Live] at h
  push Not at h
  obtain ⟨i,m,b⟩ := h
  refine dead D ha ?_
  simpa [Slab.cut_zero _ _ b] using A.cut_mem τ m

theorem slab (τ : ℕ) (s : Scene) (hs : Here C s.face) (I : Slab) (h : I.hi ≤ I.lo) :
    IsZero (D.ground τ (.step s I)) :=
  dead D hs (by simp [I.cut_zero _ h])

open P3.Stars

theorem step (τ : ℕ) (s : Scene) (hs : Here C s.face) (I) (h : s.mask = ∅) :
    IsZero (D.ground τ (.step s I)) := by
  let Y : Ribbon := ⟨s.uniform,0,1,1⟩
  have ne : ¬ Y.star.mask.Nonempty :=
    (Aster.mask_uniform_nonempty s).not.mpr (by simp [h])
  obtain ⟨j,m,z⟩ := Y.star.exists_zero_wind ne
  refine dead D hs ?_
  apply Multiset.mem_cons.mpr
  right
  apply Y.mem_cuts.mpr
  refine ⟨j,Y.mem_leaves.mpr m,?_⟩
  rw [Ribbon.cut,show Y.star.spoke j = 0 from z,Spoke.cut_zero]


variable {D}

theorem over (b : D ≤ E) (t : Spanway τ p υ q) (hq : Here C q.face) :
    (plumb b t).over (C.inBlockQ (D.foot p.face ∪ E.foot q.face)) := by
  obtain ⟨_,_,c,s⟩ := ((D.foot_block p (here_of_spanway t hq)).union
    (E.foot_block q hq)).exists_exact
  obtain ⟨_,_,h⟩ := (c.mono Set.subset_union_left).anchor τ
  obtain ⟨_,_,k⟩ := (c.mono Set.subset_union_right).anchor υ
  rw [h.cast_plumb k,Context.inBlockQ, ← s]
  exact Box.SeesG.send_over _ _ _

theorem comp (b : D ≤ E) (t : Spanway τ p υ q)
    (d : E ≤ G) (u : Spanway υ q ξ r) (hr : Here C r.face) :
    plumb b t ≫ plumb d u = plumb (b.trans d) (t.trans u) := by
  have hq := here_of_spanway u hr
  have hp := here_of_spanway t hq
  obtain ⟨_,_,c⟩ := (((D.foot_block p hp).union (E.foot_block q hq)).union
    (G.foot_block r hr)).exists_cover
  obtain ⟨_,_,h⟩ := ((c.mono Set.subset_union_left).mono Set.subset_union_left).anchor τ
  obtain ⟨_,_,k⟩ := ((c.mono Set.subset_union_left).mono Set.subset_union_right).anchor υ
  obtain ⟨_,_,m⟩ := (c.mono Set.subset_union_right).anchor ξ
  rw [h.cast_plumb k,k.cast_plumb m,h.cast_plumb m,
    ← Box.SeesG.send_comp,Box.SendsG.hom_comp]

theorem rise (τ : ℕ) (b : D ≤ E) (e : D.SameOff E p.face) (hp : Here C p.face) :
    ∃ v, plumb b (.refl τ p) ≫ v = 𝟙 _ ∧ v ≫ plumb b (.refl τ p) = 𝟙 _ ∧
      v.over (C.inBlockQ (D.foot p.face ∪ E.foot p.face)) := by
  obtain ⟨_,_,c,s⟩ := ((D.foot_block p hp).union (E.foot_block p hp)).exists_exact
  obtain ⟨_,_,h⟩ := (c.mono Set.subset_union_left).anchor τ
  have k := h.change (c.mono Set.subset_union_right)
  have a : IsoOver (plumb b (.refl τ p)) (C.inBlockQ (D.foot p.face ∪ E.foot p.face)) := by
    rw [h.cast_plumb k,Context.inBlockQ, ← s,Box.SendsG.hom_eq_map]
    exact Box.SeesG.isoOver_send _ _ (h.iso_deck e (h.deck _) (k.deck _) _ _)
  have := a.iso
  exact ⟨_,IsIso.hom_inv_id _,IsIso.inv_hom_id _,a.back⟩


variable (D)

theorem face (t : Spanway τ p υ q) (e : p.face = q.face) (hq : Here C q.face) :
    ∃ v, v ≫ plumb (le_refl D) t = 𝟙 _ ∧ v.over (C.inBlockQ (D.foot q.face)) := by
  obtain ⟨_,_,s,_,_,k⟩ := D.exists_anchor υ hq
  obtain ⟨_,_,h⟩ := Covers.anchor (p := p) (D := D) (by rw [e]; exact k.covers) τ
  rw [h.cast_res k t k.base_stamp,Context.inBlockQ, ← s]
  refine Box.SeesG.seen_split (h.baseFloor (.rat _) k.base_stamp)
    (k.baseFloor (.rat _) k.base_stamp) k.one ?_
  exact h.epi_canopy (w := 1) k e (k.deck 0) (by simp) (h.restr k (.rat _) t 1)

end Rect.Gravel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
