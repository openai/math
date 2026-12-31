module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Rank and lattice exactness of tensor products
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I J : Ivl S} {X X' Y Y' : Cut S}

namespace Ivl

section
variable {P : PP Mat} {I : Ivl P} {X : Cut P}

theorem Bare.hi (b : I.Bare) : I.hi.Bare := b
theorem Bare.lo (b : I.Bare) : I.lo.Bare := b.has I.has_lo
theorem Bare.sub (b : I.Bare) (X) : (I.sub X).Bare := b.has (I.has_clamp X)
theorem Bare.quot (b : I.Bare) (X) : (I.quot X).Bare := b

end

theorem directKeys (b : J.Bare) (d : Apart J I) : DirectKeys I.hi.keys J.hi.keys :=
  d.hiK.symm.hiK.directKeys b.hi

theorem rect_eq (hx : I.Has X) (hy : J.Has Y) (b : J.Bare) (d : Apart J I) :
    I.rect J X Y = I.cyl J X ⊓ J.cyl I Y :=
  rect_eq_of hx hy (directKeys b d)

theorem rk_tensor (b : J.Bare) (d : Apart J I) :
    (I ⊗ᵥ J).rk = I.rk * J.rk := by
  have dh := d.symm.hiK.symm
  have dl := d.symm.loK.symm
  rw [rk_def, tensor_hi, tensor_lo, Cut.rk_sup, strip_inf I.has_lo J.has_lo (directKeys b d),
    Cut.rk_tensor b.hi dh.hiK, Cut.rk_tensor b.hi dh.loK, Cut.rk_tensor b.lo dl.hiK,
    Cut.rk_tensor b.lo dl.loK, rk_def, rk_def]
  ring

theorem size_rect (hx : I.Has X) (hy : J.Has Y) (b : J.Bare) (d : Apart (J,Y) (I,X)) :
    (I ⊗ᵥ J).size (I.rect J X Y) = I.size X * J.size Y := by
  have e := (d.fst.subI d.snd).symm
  rw [rect, size_sup, size_lo, add_zero, Cut.gap, inf_comm,
    tensor_lo_inf_tensor hx hy (directKeys b d.fst.symm.fst.symm),
    ← hx.rk_sub, ← hy.rk_sub,
    ← rk_tensor (b.sub _) (e.fst.subI e.snd).symm, rk_def, tensor_hi, tensor_lo, hx.sub_hi,
    hy.sub_hi, sub_lo, sub_lo]

theorem size_corect (hx : I.Has X) (hy : J.Has Y) (b : J.Bare) (d : Apart (J,Y) (I,X)) :
    (I ⊗ᵥ J).rk - (I ⊗ᵥ J).size (I.corect J X Y) =
      (I.rk - I.size X) * (J.rk - J.size Y) := by
  have e := (d.fst.quotI d.snd).symm
  rw [← (hx.corect hy).rk_quot, ← tensor_quot_quot hx hy, ← hx.rk_quot, ← hy.rk_quot]
  exact rk_tensor (b.quot _) (e.fst.quotI e.snd).symm

theorem size_cyl (hx : I.Has X) (b : J.Bare) (d : Apart J I) (dx : Apart J X) :
    (I ⊗ᵥ J).size (I.cyl J X) = I.size X * J.rk :=
  let e := (d.prod dx).symm
  size_rect hx J.has_hi b (e.prod e.hiK).symm

theorem size_cyl' (hx : I.Has X) (b : I.Bare) (d : Apart J I) (dx : Apart J X) :
    (I ⊗ᵥ J).size (I.cyl J X) = I.size X * J.rk := by
  rw [cyl, rect_comm, tensor_comm, mul_comm]
  have e := (d.prod dx).symm
  exact size_rect J.has_hi hx b (e.prod e.hiK)

theorem rect_sup_left (I J : Ivl S) (b : Y.Bare) (d : Apart Y X) (d' : Apart Y X') :
    I.rect J (X ⊔ X') Y = I.rect J X Y ⊔ I.rect J X' Y := by
  unfold rect
  rw [Cut.sup_tensor b d d', sup_sup_sup_comm (X ⊗ᵤ _) (I ⊗ᵥ J).lo, sup_idem]

theorem rect_sup_right (I J : Ivl S) (b : Y.Bare) (b' : Y'.Bare)
    (d : Apart X Y) (d' : Apart X Y') :
    I.rect J X (Y ⊔ Y') = I.rect J X Y ⊔ I.rect J X Y' := by
  unfold rect
  rw [Cut.tensor_sup b b' d d', sup_sup_sup_comm (X ⊗ᵤ _) (I ⊗ᵥ J).lo, sup_idem]

theorem cyl_sup (I : Ivl S) {J : Ivl S} (b : J.Bare) (d : Apart J X) (d' : Apart J X') :
    I.cyl J (X ⊔ X') = I.cyl J X ⊔ I.cyl J X' :=
  I.rect_sup_left J b.hi d.symm.hiK.symm d'.symm.hiK.symm

theorem cyl_sup' (I : Ivl S) {J : Ivl S} (b : X.Bare) (b' : X'.Bare)
    (d : Apart J X) (d' : Apart J X') :
    I.cyl J (X ⊔ X') = I.cyl J X ⊔ I.cyl J X' := by
  simp_rw [← J.rect_hi_left]
  exact rect_sup_right _ _ b b' d.symm.hiK.symm d'.symm.hiK.symm

theorem gap_eq_size_sup_sub (I : Ivl S) (X Y : Cut S) :
    X.gap Y = I.size (X ⊔ Y) - I.size Y := by rw [size_sup, add_sub_cancel_right]

theorem size_inf' (I : Ivl S) (X Y : Cut S) :
    I.size (X ⊓ Y) = I.size X - X.gap Y := by
  rw [I.gap_eq_size_sub_size, sub_sub_cancel]

theorem eq_of_le_of_size_eq (I : Ivl S) (h : X ≤ Y) (e : I.size X = I.size Y) : X = Y :=
  Cut.eq_of_le_of_rk_ge h (sub_left_inj.mp e).ge

theorem gap_cyl (hx : I.Has X) (hx' : I.Has X') (b : J.Bare)
    (d : Apart J I) (dx : Apart J X) (dx' : Apart J X') :
    (I.cyl J X).gap (I.cyl J X') = X.gap X' * J.rk := by
  rw [(I ⊗ᵥ J).gap_eq_size_sup_sub, I.gap_eq_size_sup_sub,
    ← I.cyl_sup b dx dx',
    size_cyl (hx.sup hx') b d (dx.supK dx'), size_cyl hx' b d dx', sub_mul]

theorem cyl_inf (hx : I.Has X) (hx' : I.Has X') (b : J.Bare)
    (d : Apart J I) (dx : Apart J X) (dx' : Apart J X') :
    I.cyl J (X ⊓ X') = I.cyl J X ⊓ I.cyl J X' := by
  apply eq_of_le_of_size_eq (I ⊗ᵥ J)
  · exact le_inf (I.cyl_mono J inf_le_left) (I.cyl_mono J inf_le_right)
  symm
  rw [size_cyl (hx.inf hx') b d (dx.infK dx'), size_inf', gap_cyl hx hx' b d dx dx',
    size_cyl hx b d dx, size_inf', sub_mul]

theorem gap_cyl' (hx : I.Has X) (hx' : I.Has X') (b : I.Bare)
    (d : Apart J I) (dx : Apart J X) (dx' : Apart J X') :
    (I.cyl J X).gap (I.cyl J X') = X.gap X' * J.rk := by
  rw [(I ⊗ᵥ J).gap_eq_size_sup_sub, I.gap_eq_size_sup_sub,
    ← I.cyl_sup' (b.has hx) (b.has hx') dx dx',
    size_cyl' (hx.sup hx') b d (dx.supK dx'), size_cyl' hx' b d dx', sub_mul]

theorem cyl_inf' (hx : I.Has X) (hx' : I.Has X') (b : I.Bare)
    (d : Apart J I) (dx : Apart J X) (dx' : Apart J X') :
    I.cyl J (X ⊓ X') = I.cyl J X ⊓ I.cyl J X' := by
  apply eq_of_le_of_size_eq (I ⊗ᵥ J)
  · exact le_inf (I.cyl_mono J inf_le_left) (I.cyl_mono J inf_le_right)
  symm
  rw [size_cyl' (hx.inf hx') b d (dx.infK dx'), size_inf', gap_cyl' hx hx' b d dx dx',
    size_cyl' hx b d dx, size_inf', sub_mul]

theorem rect_inf (hx : I.Has X) (hx' : I.Has X') (hy : J.Has Y) (hy' : J.Has Y')
    (b : J.Bare) (d : Apart J I)
    (dx : Apart J X) (dx' : Apart J X') (dy : Apart I Y) (dy' : Apart I Y') :
    I.rect J (X ⊓ X') (Y ⊓ Y') = I.rect J X Y ⊓ I.rect J X' Y' := by
  rw [rect_eq (hx.inf hx') (hy.inf hy') b d, cyl_inf hx hx' b d dx dx',
    cyl_inf' hy hy' b d.symm dy dy', rect_eq hx hy b d, rect_eq hx' hy' b d]
  ac_rfl

theorem corect_sup (hx : I.Has X) (hx' : I.Has X') (hy : J.Has Y) (hy' : J.Has Y')
    (b : J.Bare)
    (dx : Apart J X) (dx' : Apart J X') (dy : Apart I Y) (dy' : Apart I Y') :
    I.corect J (X ⊔ X') (Y ⊔ Y') = I.corect J X Y ⊔ I.corect J X' Y' := by
  rw [corect_eq (hx.sup hx') (hy.sup hy'), cyl_sup _ b dx dx',
    cyl_sup' _ (b.has hy) (b.has hy') dy dy', corect_eq hx hy, corect_eq hx' hy']
  ac_rfl

theorem corect_eq_cyl_quot (hx : I.Has X) (hy : J.Has Y) :
    I.corect J X Y = I.cyl (J.quot Y) X := by
  rw [corect, cyl_eq hx, hy.quot_lo]; rfl

theorem corect_inf_left (hx : I.Has X) (hx' : I.Has X') (hy : J.Has Y)
    (b : J.Bare) (d : Apart (J,Y) (I,X,X')) :
    I.corect J (X ⊓ X') Y = I.corect J X Y ⊓ I.corect J X' Y := by
  rw [corect_eq_cyl_quot (hx.inf hx') hy,
    corect_eq_cyl_quot hx hy, corect_eq_cyl_quot hx' hy]
  have e := (d.symm.fst.quotI d.symm.snd).symm
  exact cyl_inf hx hx' (b.quot _) e.fst e.snd.fst e.snd.snd

theorem corect_inf_right (hx : I.Has X) (hy : J.Has Y) (hy' : J.Has Y')
    (b : J.Bare) (d : Apart (J,Y,Y') (I,X)) :
    I.corect J X (Y ⊓ Y') = I.corect J X Y ⊓ I.corect J X Y' := by
  simp_rw [I.corect_comm J]
  rw [corect_eq_cyl_quot (hy.inf hy') hx,
    corect_eq_cyl_quot hy hx, corect_eq_cyl_quot hy' hx]
  have e := (d.fst.quotI d.snd).symm
  exact cyl_inf' hy hy' b e.fst e.snd.fst e.snd.snd

theorem cyl_le_cyl [IsStrictOrderedRing A] (hx : I.Has X) (hx' : I.Has X') (b : J.Bare)
    (d : Apart J I) (dx : Apart J X) (dx' : Apart J X') (ne : J.rk ≠ 0) :
    I.cyl J X ≤ I.cyl J X' ↔ X ≤ X' := by
  rw [← Cut.gap_eq_zero, gap_cyl hx hx' b d dx dx', mul_eq_zero, or_iff_left ne, Cut.gap_eq_zero]

variable {K : Ivl S} {Z : Cut S}

theorem tensor_assoc (b : J.Bare) (c : K.Bare) (d : Apart I J) (e : Apart I K)
    (f : Apart J K) : I ⊗ᵥ J ⊗ᵥ K = I ⊗ᵥ (J ⊗ᵥ K) := by
  have dh := d.symm.hiK.symm
  have eh := e.symm.hiK.symm
  have hh := f.symm.hiK.symm
  refine Ivl.ext ?_ (Cut.tensor_assoc b.hi c.hi dh.hiK eh.hiK hh.hiK)
  have ii := e.hiK.symm
  have jj := f.hiK.symm
  rw [tensor_lo, tensor_lo, tensor_hi, tensor_lo, tensor_hi, tensor_lo,
    Cut.sup_tensor c.hi (ii.loK.tensorK jj.hiK) (ii.hiK.tensorK jj.loK),
    Cut.tensor_sup (b.lo.tensor c.hi) (b.hi.tensor c.lo) (dh.loK.tensorK eh.hiK)
      (dh.hiK.tensorK eh.loK),
    Cut.tensor_assoc b.hi c.hi d.hiK.symm.loK.symm ii.loK.symm hh.hiK,
    Cut.tensor_assoc b.lo c.hi dh.loK eh.hiK jj.loK.symm,
    Cut.tensor_assoc b.hi c.lo dh.hiK eh.loK hh.loK, sup_assoc]

theorem tensor_right_comm (b : J.Bare) (c : K.Bare) (d : Apart I J) (e : Apart I K)
    (f : Apart J K) : I ⊗ᵥ J ⊗ᵥ K = I ⊗ᵥ K ⊗ᵥ J := by
  rw [tensor_assoc b c d e f, tensor_assoc c b e d f.symm, tensor_comm J K]

theorem rect_lo_sup_left (hy : J.Has Y) (b : J.Bare) (d : Apart Y I) (dx : Apart Y X) :
    I.rect J (X ⊔ I.lo) Y = I.rect J X Y := by
  rw [rect_sup_left I J (b.has hy) dx d.loK, rect_lo_left I hy]
  exact sup_eq_left.mpr le_sup_right

theorem rect_lo_sup_right (hx : I.Has X) (b : J.Bare) (hy : Y.Bare)
    (d : Apart X J) (dy : Apart X Y) :
    I.rect J X (Y ⊔ J.lo) = I.rect J X Y := by
  rw [rect_sup_right I J hy b.lo dy d.loK, rect_lo_right hx J]
  exact sup_eq_left.mpr le_sup_right

theorem rect_assoc (hx : I.Has X) (hy : J.Has Y) (hz : K.Has Z)
    (b : J.Bare) (c : K.Bare) (d : Apart (I,X) (J,Y)) (e : Apart (I,X) (K,Z))
    (f : Apart (J,Y) (K,Z)) :
    (I ⊗ᵥ J).rect K (I.rect J X Y) Z = I.rect (J ⊗ᵥ K) X (J.rect K Y Z) := by
  have y := b.has hy
  have z := c.has hz
  have p := e.snd.symm
  have q := f.snd.symm
  have u := d.symm.snd.symm
  have v := e.symm.snd.symm
  change (I ⊗ᵥ J).rect K ((X ⊗ᵤ Y) ⊔ _) Z = I.rect (J ⊗ᵥ K) X ((Y ⊗ᵤ Z) ⊔ _)
  rw [rect_lo_sup_left hz c (p.fst.tensorI q.fst) (p.snd.tensorK q.snd),
    rect_lo_sup_right hx (b.tensor c) (y.tensor z) (u.fst.tensorI v.fst) (u.snd.tensorK v.snd),
    rect, rect, Cut.tensor_assoc y z u.snd v.snd q.snd.symm,
    tensor_assoc b c d.fst.symm.fst.symm e.fst.symm.fst.symm f.fst.symm.fst.symm]

theorem cyl_cyl (hx : I.Has X)
    (b : J.Bare) (c : K.Bare) (d : Apart J I) (e : Apart K I)
    (dx : Apart J X) (ex : Apart K X) (f : Apart J K) :
    (I ⊗ᵥ J).cyl K (I.cyl J X) = I.cyl (J ⊗ᵥ K) X := by
  have g := (d.prod dx).symm
  have h := (e.prod ex).symm
  have k := (f.symm.prod f.symm.hiK).symm
  rw [cyl, cyl, rect_assoc hx J.has_hi K.has_hi b c (g.prod g.hiK) (h.prod h.hiK)
    (k.prod k.hiK), rect_hi_hi]

theorem corect_assoc (hx : I.Has X) (hy : J.Has Y) (hz : K.Has Z)
    (b : J.Bare) (c : K.Bare) (d : Apart (I,X) (J,Y)) (e : Apart (I,X) (K,Z))
    (f : Apart (J,Y) (K,Z)) :
    (I ⊗ᵥ J).corect K (I.corect J X Y) Z = I.corect (J ⊗ᵥ K) X (J.corect K Y Z) := by
  have p := (d.fst.quotI d.snd).symm
  have q := (e.fst.quotI e.snd).symm
  have t := (f.fst.quotI f.snd).symm
  rw [← ((hx.corect hy).corect hz).quot_lo, ← (hx.corect (hy.corect hz)).quot_lo,
    ← tensor_quot_quot (hx.corect hy) hz, ← tensor_quot_quot hx hy,
    ← tensor_quot_quot hx (hy.corect hz), ← tensor_quot_quot hy hz,
    tensor_assoc (b.quot _) (c.quot _) (p.fst.quotI p.snd).symm
      (q.fst.quotI q.snd).symm (t.fst.quotI t.snd).symm]

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
