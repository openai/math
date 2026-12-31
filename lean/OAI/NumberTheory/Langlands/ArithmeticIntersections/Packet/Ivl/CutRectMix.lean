module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.CutCylSize

/-!
# Interactions of rectangles and corectangles
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Ivl

private theorem mix {L : Type*} [Lattice L] [IsModularLattice L]
    {a b x y c d : L} (hc : c ≤ a) (hd : d ≤ b)
    (h : c ⊔ y = (a ⊔ y) ⊓ (x ⊔ y))
    (k : c ⊔ d = (c ⊔ b) ⊓ (c ⊔ y)) :
    a ⊓ b ⊓ (x ⊔ y) = c ⊓ b ⊔ a ⊓ d := calc
  _ = a ⊓ b ⊓ (c ⊔ y) := by
    rw [h, ← inf_assoc, inf_eq_left.mpr
      (show a ⊓ b ≤ a ⊔ y from le_trans inf_le_left le_sup_left)]
  _ = a ⊓ b ⊓ (c ⊔ d) := by
    rw [k, ← inf_assoc, inf_eq_left.mpr
      (show a ⊓ b ≤ c ⊔ b from le_trans inf_le_right le_sup_right)]
  _ = _ := by
    rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ hc, sup_comm,
      sup_inf_assoc_of_le _ (inf_le_left.trans hd), inf_comm d, sup_comm]

variable {A : Type} [CommRing A] [LinearOrder A] {S : RawSpace A}
  {I J K L : Ivl S} {X Y X' Y' Z W : Cut S}

section
variable (hx : I.Has X) (hy : J.Has Y) (hx' : I.Has X') (hy' : J.Has Y')
    (b : J.Bare) (d : Apart (J,Y,Y') (I,X,X'))
include hx hy hx' hy' b d

theorem rect_inf_corect :
    I.rect J X Y ⊓ I.corect J X' Y' =
      I.rect J (X ⊓ X') Y ⊔ I.rect J X (Y ⊓ Y') := by
  have e := d.fst.symm.fst.symm
  rw [rect_eq hx hy b e, corect_eq hx' hy', rect_eq (hx.inf hx') hy b e,
    rect_eq hx (hy.inf hy') b e]
  refine mix (I.cyl_mono J inf_le_left) (J.cyl_mono I inf_le_left) ?_ ?_
  · simpa only [corect_eq (hx.inf hx') hy', corect_eq hx hy', corect_eq hx' hy'] using
      corect_inf_left hx hx' hy' b (d.symm.fst.prod d.symm.snd.snd).symm
  · have g := hx.inf hx'
    simpa only [corect_eq g (hy.inf hy'), corect_eq g hy, corect_eq g hy'] using
      corect_inf_right g hy hy' b (d.fst.prod (d.snd.fst.infK d.snd.snd))

theorem rect_sup_corect :
    I.rect J X Y ⊔ I.corect J X' Y' =
      I.corect J (X ⊔ X') Y' ⊓ I.corect J X' (Y ⊔ Y') := by
  have e := d.fst.symm.fst.symm
  rw [sup_comm, rect_eq hx hy b e, corect_eq hx' hy', corect_eq (hx.sup hx') hy',
    corect_eq hx' (hy.sup hy'), sup_comm X X', sup_comm Y Y']
  refine mix (L := OrderDual (Cut S))
    (I.cyl_mono J (show X' ≤ X' ⊔ X from le_sup_left))
    (J.cyl_mono I (show Y' ≤ Y' ⊔ Y from le_sup_left)) ?_ ?_
  · have g := d.symm.snd.fst.symm
    have t := rect_sup_left I J (b.has hy) g.snd.snd g.snd.fst
    rw [rect_eq (hx'.sup hx) hy b e, rect_eq hx' hy b e, rect_eq hx hy b e] at t
    exact t
  · have g := (d.snd.snd.supK d.snd.fst).symm
    have t := rect_sup_right I J (b.has hy') (b.has hy) g.snd.snd g.snd.fst
    have f := hx'.sup hx
    rw [rect_eq f (hy'.sup hy) b e, rect_eq f hy' b e, rect_eq f hy b e] at t
    exact t

theorem gap_rect_corect :
    (I.rect J X Y).gap (I.corect J X' Y') = X.gap X' * Y.gap Y' := by
  have e := d.symm.fst.symm
  have f := d.fst.symm
  have g := (d.symm.fst.prod d.symm.snd.fst).symm
  have k := (d.symm.fst.prod (d.symm.snd.fst.infK d.symm.snd.snd)).symm
  have u := hx.inf hx'
  have v := hy.inf hy'
  rw [(I ⊗ᵥ J).gap_eq_size_sub_size, I.gap_eq_size_sub_size, J.gap_eq_size_sub_size,
    rect_inf_corect hx hy hx' hy' b d, size_sup, (I ⊗ᵥ J).gap_eq_size_sub_size,
    ← rect_inf u hx hy v b e.fst (e.snd.fst.infK e.snd.snd) e.snd.fst f.snd.fst
      (f.snd.fst.infK f.snd.snd),
    inf_eq_left.mpr (show X ⊓ X' ≤ X from inf_le_left),
    inf_eq_right.mpr (show Y ⊓ Y' ≤ Y from inf_le_left),
    size_rect hx hy b (g.fst.prod g.snd.fst),
    size_rect u hy b (g.fst.prod (g.snd.fst.infK g.snd.snd)),
    size_rect hx v b (k.fst.prod k.snd.fst),
    size_rect u v b (k.fst.prod (k.snd.fst.infK k.snd.snd))]
  ring

end

theorem tensor_exchange (b : J.Bare) (c : K.Bare) (d : L.Bare)
    (ij : Apart I J) (ik : Apart I K) (il : Apart I L)
    (jk : Apart J K) (jl : Apart J L) (kl : Apart K L) :
    (I ⊗ᵥ J) ⊗ᵥ (K ⊗ᵥ L) = (I ⊗ᵥ K) ⊗ᵥ (J ⊗ᵥ L) := by
  rw [← tensor_assoc c d (ik.symm.tensorI jk.symm).symm (il.symm.tensorI jl.symm).symm kl,
    tensor_right_comm b c ij ik jk,
    tensor_assoc b d (ij.symm.tensorI jk).symm (il.symm.tensorI kl.symm).symm jl]

variable (hx : I.Has X) (hy : J.Has Y) (hz : K.Has Z) (hw : L.Has W)
  (b : J.Bare) (c : K.Bare) (d : L.Bare)
  (ij : Apart (I,X) (J,Y)) (ik : Apart (I,X) (K,Z)) (il : Apart (I,X) (L,W))
  (jk : Apart (J,Y) (K,Z)) (jl : Apart (J,Y) (L,W)) (kl : Apart (K,Z) (L,W))

private theorem apart_rect_pair {α : Type} [MulAction Sym α] {a : α}
    (h : Apart a (I,X)) (k : Apart a (J,Y)) :
    Apart a (I ⊗ᵥ J, I.rect J X Y) :=
  (h.fst.tensorI k.fst).prod (h.fst.rectK k.fst h.snd k.snd)

include hx hy hz b c ij ik jk in
theorem rect_right_comm :
    (I ⊗ᵥ J).rect K (I.rect J X Y) Z = (I ⊗ᵥ K).rect J (I.rect K X Z) Y := by
  rw [rect_assoc hx hy hz b c ij ik jk, rect_assoc hx hz hy c b ik ij jk.symm,
    rect_comm J K, tensor_comm J K]

include hx hy hz hw b c d ij ik il jk jl kl in
theorem rect_exchange :
    (I ⊗ᵥ J).rect (K ⊗ᵥ L) (I.rect J X Y) (K.rect L Z W) =
      (I ⊗ᵥ K).rect (J ⊗ᵥ L) (I.rect K X Z) (J.rect L Y W) := by
  rw [← rect_assoc (hx.rect hy) hz hw c d (apart_rect_pair ik.symm jk.symm).symm
      (apart_rect_pair il.symm jl.symm).symm kl,
    rect_right_comm hx hy hz b c ij ik jk,
    tensor_right_comm b c ij.fst.symm.fst.symm ik.fst.symm.fst.symm jk.fst.symm.fst.symm,
    rect_assoc (hx.rect hz) hy hw b d (apart_rect_pair ij.symm jk).symm
      (apart_rect_pair il.symm kl.symm).symm jl]

private theorem apart_corect_pair {α : Type} [MulAction Sym α] {a : α}
    (h : Apart a (I,X)) (k : Apart a (J,Y)) :
    Apart a (I ⊗ᵥ J, I.corect J X Y) :=
  (h.fst.tensorI k.fst).prod (h.fst.corectK k.fst h.snd k.snd)

include hx hy hz b c ij ik jk in
theorem corect_right_comm :
    (I ⊗ᵥ J).corect K (I.corect J X Y) Z = (I ⊗ᵥ K).corect J (I.corect K X Z) Y := by
  rw [corect_assoc hx hy hz b c ij ik jk, corect_assoc hx hz hy c b ik ij jk.symm,
    corect_comm J K, tensor_comm J K]

include hx hy hz hw b c d ij ik il jk jl kl in
theorem corect_exchange :
    (I ⊗ᵥ J).corect (K ⊗ᵥ L) (I.corect J X Y) (K.corect L Z W) =
      (I ⊗ᵥ K).corect (J ⊗ᵥ L) (I.corect K X Z) (J.corect L Y W) := by
  rw [← corect_assoc (hx.corect hy) hz hw c d (apart_corect_pair ik.symm jk.symm).symm
      (apart_corect_pair il.symm jl.symm).symm kl,
    corect_right_comm hx hy hz b c ij ik jk,
    tensor_right_comm b c ij.fst.symm.fst.symm ik.fst.symm.fst.symm jk.fst.symm.fst.symm,
    corect_assoc (hx.corect hz) hy hw b d (apart_corect_pair ij.symm jk).symm
      (apart_corect_pair il.symm kl.symm).symm jl]

end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
