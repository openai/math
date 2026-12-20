module
public import OAI.NumberTheory.BSD.C07.Rays.Shear
public import OAI.NumberTheory.BSD.C07.Horiz.WallAPI

/-!
# Shear bound via horizontal packets
-/

noncomputable section
namespace OAI.NumberTheory.BSD.C07
open C06.Pair FMat Horiz
open ShaFiniteness Stage Obj RankCircuits.EC
open scoped ComplexOrder

private lemma turned_sq (v : MarkRow) : outer (Complex.I • v) = outer v := by
  rw [outer_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

namespace Rudder

variable {ch : Color} {η : Type} {z u} (k : Rudder ch z u)
variable (f : Focus η) (r : Row ch η)

private lemma axial (i) : WallRow r.scope ch (r i).row :=
  WallRow.axis_uniform (r.mem_scope i) r.uniform

private lemma residual_pd {c} (hc : ∀ i, 0 < c i) {d : ℚ} (hi : d < c f.i) (hj : d < c f.j) :
    ((r.diag c) - d • outer (r f.i).row - d • outer (r f.j).row).PD r.scope := by
  have h := f.diag_edit_add r c (c f.i - d) (c f.j - d) d d
  rw [sub_add_cancel, sub_add_cancel, f.edit_self, Rat.cast_smul_eq_qsmul,
    Rat.cast_smul_eq_qsmul] at h
  rw [h, sub_sub, add_sub_cancel_right]
  exact r.diag_pd (f.edit_pos c hc (sub_pos.mpr hi) (sub_pos.mpr hj))

include k

private lemma unimod : IntegralUnimod r.scope r.scope (f.shear r z) := by
  cases k
  · exact f.shear_unimod r (intCast_mem ZI _) (by simp)
  · exact f.shear_unimod r I_mem_ZI (by simp)

private lemma dir : WallRow r.scope ch (f.dir r z) :=
  f.shear_j r ▸ (axial r f.j).vecMul (k.unimod f r)

/- Fuse axial walls at any sufficiently high diagonal. -/
private lemma fuse [WallAPI] {A : AC} [A.Tensor] (C : A.Coord ⊤) (E : Geo)
    {d} (hd : 0 ≤ d) {c} (hc : ∀ i, 0 < c i) (hi : d < c f.i) (hj : d < c f.j)
    {V} (hv : Valid r.scope V) (e : r.diag c = V)
    (p q : Dyad) :
    wall C E r.scope V ch (r f.i).row p d ⊓ wall C E r.scope V ch (r f.j).row q d ≤
      wall C E r.scope V ch (f.dir r z) (u p + q) (d+d) := by
  subst V
  have hr := residual_pd f r hc hi hj
  have hx := axial r f.i
  have hy := axial r f.j
  have hz := k.dir f r
  cases k with
  | int _ n =>
    refine wall_triangle C E hv hx hy hz n 1 ?_ ?_ hd hd le_rfl hr
    · rw [one_smul, Focus.dir, Int.cast_smul_eq_zsmul]
    · rw [one_smul]
  | turn =>
    rw [← wall_turn C E hv hx p hd]
    refine wall_triangle C E hv hx.I_smul hy hz 1 1 ?_ ?_ hd hd le_rfl ?_
    · rw [one_smul, one_smul, Focus.dir]
    · rw [one_smul, one_smul]
    · rw [turned_sq]
      exact hr

end Rudder

private lemma zigzag {S : Stage} {X Y Z : S.Obj} (a : Y ≅ₒ X) (b : Y ≅ₒ Z)
    {u : X.DCut} {v : Y.DCut} {w : Z.DCut} (ha : a.hom.dmap u = v) (hb : b.hom.dmap w = v) :
    (a.symm.trans b).hom.dmap w = u := by
  rw [Iso.trans_hom, Hom.comp_dmap, hb, ← ha, ← Hom.comp_dmap,
    ← Iso.trans_hom, Iso.symm_trans_self]
  exact Hom.id_dmap _

variable [RFClosed] [DiagAPI] [UnaryAPI] [PlainAPI] [ZshortAPI] [OKAPI] [TorsAPI]

namespace Rudder

variable {S : ArithSys} {E G : Geo} {cv ch : Color} {κ η : Type}
  [Finite κ] [Finite η] {Y Z J : Scope} {C : Coupled S E G cv ch κ η Y Z J} (h : C.Valid)
  {z u} (k : Rudder ch z u) (f : Focus η)
  {d : ℚ} (hd : 0 ≤ d) {c : η → ℚ} {W : Width}

include h hd

private abbrev frame := Row.ofEquiv h.uni C.z

private lemma zMap_wall (c) (i) (p : Dyad) :
    (C.zMap c).fiber.dmap (horizPkt S.coord G c i p d) =
      wall S.coord E Z (C.zwidth c) ch (frame h i).row p d := by
  have s := diag_wall S.coord E (h.zdiag (c := c)) i p hd
  rw [(h.zFits i).color, ← h.geo] at s
  exact s

/- Transport a diagonal packet to the merged row wall at the tilted width. -/
private lemma tilt {z : ℂ}
    (ht : Changed Z Z (C.zwidth c) W (f.shear (frame h) z)) :
    ∃ e : C.H.gen.eval W ≅ₒ (horizObj S.coord c).fiber, ∀ p : Dyad,
      e.hom.dmap (horizPkt S.coord G c f.j p d) =
        wall S.coord E Z W ch (f.dir (frame h) z) p d := by
  refine ⟨(changeIso S.coord E ht).fiber.symm.trans (h.zIso c).fiber, fun p => ?_⟩
  refine zigzag _ _ ?_ (zMap_wall h hd c f.j p)
  rw [← f.shear_j]
  exact change_wall S.coord E ht (axial (frame h) f.j) p hd

include k

/- Push bound. -/
private lemma push [WallAPI] (hc : ∀ i, 0 < c i) (hi : d < c f.i) (hj : d < c f.j)
    (hw : Valid Z W) (p q : Dyad) :
    (C.liftEast W c).send (C.eastRect c f.i f.j p q d) ≤
      wall S.coord E Z W ch (f.dir (frame h) z) (u p + q) (d+d) := by
  have hv := h.zvalid (c := c)
  have hu : (C.zMap c).fiber.dmap (C.eastRect c f.i f.j p q d) ≤
      wall S.coord E Z (C.zwidth c) ch (f.dir (frame h) z) (u p + q) (d+d) := by
    refine le_trans ?_ (k.fuse f (frame h) S.coord E hd hc hi hj hv
      (Row.ofEquiv_diag ..) p q)
    exact le_inf
      (le_trans ((C.zMap c).fiber.dmap_mono inf_le_left) (zMap_wall h hd c f.i p).le)
      (le_trans ((C.zMap c).fiber.dmap_mono inf_le_right) (zMap_wall h hd c f.j q).le)
  rw [Coupled.liftEast, Burst.post_send]
  apply Burst.send_le
  intro s
  refine le_trans (Hom.dmap_mono _ hu) ?_
  exact dmap_act_wall S.coord (hw.step hv) s.prop (k.dir f (frame h))
    (u p + q) (add_nonneg hd hd)

end Rudder

public theorem fillShear [WallAPI] : ShearAPI where
  shear := by
    intro S E G cv ch κ η _ _ Y Z J C h f z u k d hd c hc hi hj t W he
    have ht : Changed Z Z (C.zwidth t) W (f.shear (Rudder.frame h) z) := by
      subst W
      exact h.zvalid.changed (k.unimod f (Rudder.frame h)) h.uni.2
    obtain ⟨e, tilt⟩ := Rudder.tilt h f (add_nonneg hd hd) ht
    refine ⟨e, fun p q => ?_⟩
    rw [two_mul, ← Rat.cast_add, tilt]
    exact k.push h f hd hc hi hj ht.tgt p q

end OAI.NumberTheory.BSD.C07
