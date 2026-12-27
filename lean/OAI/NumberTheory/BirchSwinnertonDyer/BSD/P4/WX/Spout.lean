module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Anchor.Ties
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Widening the whole packet

At an anchor, increasing pins only on the active axes can buy
arbitrarily large widths there. For fixed cuts, this can cover the
margins even at every corner of the restriction cube; all spectators
are quiet from the start (seam row zero against every other vertex).
Consequently on the widened box the projection to the packet slot is
epic on sections. Between packets on the same face, any rational
slot restriction is therefore epic on sections: it is unchanged
up to isomorphism at sufficiently large widths, by canopy pin
transfer.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat

namespace WX

open _root_.CategoryTheory CategoryTheory LegTwist Filter
open scoped Cut

variable {τ υ : ℕ}
variable {C : Context} {W : WX C}

namespace Box

variable {x : W.Box} (hw : W.Valid x.w) (S : Finset W.I)

/-- Pay a uniform fee on a list of axes. -/
def seedPin (b : W.Depth) (i : W.I) : W.P :=
  if i ∈ S then b • Ctrl.const _ Pole.H else 0

private lemma mass_seed {i : W.I} (b : W.Depth) (m : i ∈ S) :
    mass (seedPin S b i) = b := by
  rw [seedPin,ite_eq_left m]
  apply Ctrl.ext; funext j
  change (b j • Pole.H).width = _
  rw [Pole.width_smul,Pole.width_H,mul_one]

variable (hq : ∀ i ∉ S, x.Quiet i)


include hq in
private lemma seed_wide :
    ∀ᶠ b in atTop, Corners x.ps x.d (fun d =>
      let e := d + rectangle (seedPin S b)
      e.twist.WideWith (W.margins hw e.leg)) := by
  apply Corners.eventually
  intro qs m
  set d := x.d - qs.sum.val
  obtain ⟨c,t⟩ := d.twist.seam.exists_fits
  let fee := c + W.margins hw d.leg - d.twist.width
  have hf : ∀ᶠ b in atTop, ∀ i, fee i ≤ b :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  have corner := fun i hi => (hq i hi).away.corners x.d qs m
  filter_upwards [hf] with b hb
  change (d + rectangle _).twist.WideWith _
  rw [twist_add,twist_rectangle,leg_add,leg_rectangle,add_zero,
    Twist.WideWith,Twist.BigOn,Twist.seam_add,Twist.seam_rectangle,add_zero]
  refine SeamTuple.Fits.enlarge_of_zero ?_ (Set.subset_univ ↑S) ?_ ?_
  · refine (t.subset (Set.subset_univ _)).mono ?_
    intro i m
    rw [Pi.sub_apply,Twist.width_add_rectangle,mass_seed _ _ m]
    exact le_sub_iff_add_le.mpr (sub_le_iff_le_add'.mp (hb i))
  · intro i _ j n
    rw [← d.twist.seam.symm j i]
    rw [show d.twist.seam j i = 0 from
      ((corner j n.2).2.1 i).trans ((hq _ n.2).seam i)]
    exact map_zero _
  · intro i n
    rw [Pi.sub_apply,Twist.width_add_rectangle,seedPin,ite_eq_right (show i ∉ S from n.2),
      map_zero,add_zero,sub_nonneg]
    exact ((hq i n.2).margin hw d.leg (corner i n.2).2.2.1).trans
      (corner i n.2).2.2.2.ge


include hq hw in
lemma eventually_corners_pins (g : Glass C.R) :
    ∀ᶠ b in atTop, let r := seedPin S b; 0 ≤ r ∧ (∀ i j, (r i j).IsPin) ∧ (∀ i ∉ S, r i = 0) ∧
      Corners x.ps (x.d + rectangle r) (Concentrated (W.XG g x.w)) := by
  filter_upwards [eventually_ge_atTop 0, seed_wide hw S hq] with b b0 t
  dsimp only
  refine ⟨fun i => ?_,fun i => ?_,fun _ n => ite_eq_right n,?_⟩
  · change 0 ≤ seedPin ..
    rw [seedPin]; split
    · exact fun j z => mul_nonneg (b0 j) (Pole.H_nonneg z)
    · exact le_rfl
  · rw [seedPin]; split
    · exact fun j => Pole.isPin_H.smul (b j)
    · exact fun _ _ => rfl
  · intro qs m
    rw [add_sub_right_comm]
    refine ⟨by infer_instance, ?_⟩
    simpa using (W.flex_ord g hw).upper (t qs m)

end Box

private lemma epi_descend {A D : Type*} [Category* A] [Category* D]
    {X Y : A ⥤ D} (f : X ⟶ Y) {a b : A} (u : a ⟶ b)
    (s : IsIso (X.map u)) (t : IsIso (Y.map u))
    (e : Epi (f.app b)) : Epi (f.app a) := by
  have : Epi (f.app a ≫ Y.map u) := by rw [← f.naturality]; infer_instance
  rw [show f.app a = (f.app a ≫ Y.map u) ≫ inv (Y.map u) by simp]
  infer_instance


namespace Anchor

open Rect QSlot

variable {i : W.α} {D E : Backdrop C} {p q : Packet}
variable {ps qs : List (Cut W.T)} {x y : W.I}
variable {a : Rect.Caps} {d : W.T} {w : W.α → Wrd W.I}

theorem epi_canopy (h : W.Anchor i D τ p ps x)
    (k : W.Anchor i E υ q qs y)
    (face : p.face = q.face)
    (hd : W.Deck i E q a d)
    (hw : ∀ j, (w j).axes ⊆ k.nodes)
    (t : Restr (W.XG (.rat _) w) ps qs) :
    Epi ((Γmap (res _ _ _ t)).app d) := by
  have nodes : h.nodes = k.nodes := by ext; rw [h.mem_nodes,k.mem_nodes,face]
  have valid := W.valid_singleton h.one w
  obtain ⟨b,r0,pin,off,corner⟩ :=
    (Box.eventually_corners_pins (x := (W.shelf qs w).box d) valid k.nodes
      (fun _ => k.quiet hd hw) (.rat _)).exists
  let r := Box.seedPin k.nodes b
  have le : d ≤ d + rectangle r :=
    le_add_of_nonneg_right (map_nonneg _ r0)
  refine epi_descend _ (homOfLE le)
    (h.canopy_iso w r r0 (fun y => pin y i) (by rwa [nodes]) rfl _)
    (k.canopy_iso w r r0 (fun y => pin y i) off rfl _) ?_
  have reg := W.loose_rat.regular valid k.forest_canopy
  let f := (Γmap (π (W.XG (.rat _) w) ps)).app (d + rectangle r)
  have : Epi (f ≫ (Γmap (res _ _ _ t)).app _) := by
    unfold f
    rw [← NatTrans.comp_app, ← Γmap_comp, π_res]
    exact (reg.isProjection corner).epi
  exact epi_of_epi f _

end Anchor
end WX
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
