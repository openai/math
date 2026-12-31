module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.ScaleCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Scale
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Twine
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ScaleDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.SectorScale
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync.Embed

/-!
# Synchronizing literal blocks through a change of scale

Given a seating, we carry it through any change of degree units by c.
For size parameter a we use the old data at a/c. The active ordinary
component gains a ribbon of rank c from the rule for scaling
ordinary coordinates. Make the compensating change on the passive
factor: tensor it with the inverse ribbon.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith OC Filter
open scoped Ac Topology

variable {B : Base} {c : PosReal}

section Ribbons

variable (I : Ribbon B.R.B) (c : PosReal)

abbrev repad (P : B.R.Bundle) : (B.scale c).R.Bundle :=
  rise c ((I.bun (-(fee c))).tensor P)

abbrev band : (B.scale c).R.Bundle :=
  rise c (I.bun (fee c))

/-- Reassociate with a ribbon cancellation. -/
def repadIso (P : B.R.Bundle) :
    IsoA (rise c P).obj ((band I c).tensor (repad I c P)).obj :=
  (tLUnit P.obj).symm.trans <|
    (((I.cancelObjIso (fee c)).symm).tensor (IsoA.refl _)).trans <|
    tAssoc _ _ _

end Ribbons

variable {s : OC.Scale} {l : Lens s} {d : Realization s B} {b : Archive B}
  {d' : Realization (s.rescale c) (B.scale c)} {T : PlaceTower}
  {I : Ribbon B.R.B}

variable [B.R.NeutralTensor]

/-- The scaled seating. It depends on the chosen bundle isomorphisms `g`. -/
def scaleSeating (hI : I.Valid) (e : Seating l d b)
    (g : ∀ a X, IsoA ((rise c (active l d (a / c) X)).tensor (band I c)).obj
      (active (l.rescale c) d' a X).obj) :
    Seating (l.rescale c) d' (b.scale c) where
  pad a := repad I c (e.pad (a / c))
  neutral a := (Bundle.scale_neutral ..).mpr ((hI.neutral _).tensor (e.neutral _))
  rank a := by
    calc
      _ = (I.bun (-(fee c))).rank * (e.pad (a / c)).rank := B.R.rank_tensor _ _
      _ = _ := by
        rw [hI.rank, neg_neg, e.rank, fee, Nat.cast_one, one_mul, Real.exp_neg,
          Real.exp_log c.prop]
        change c.val⁻¹ * (a.val / c.val)⁻¹ = _
        rw [inv_div, ← mul_div_assoc, inv_mul_cancel₀ c.prop.ne', one_div]
  iso a p X :=
    IsoA.trans (C := (B.scale c).R.C) (e.iso (a / c) p X) <|
      twine (rise c (active l d (a / c) X)) (active (l.rescale c) d' a X)
        (band I c) (rise c (e.pad (a / c))) (repad I c (e.pad (a / c))) (repadIso ..) (g a X)

section Local

variable {F : LField} {v : Place F}
  [(B.place F v).Central] [((B.scale c).place F v).Central]
  {A A' D D' : B.R.Bundle}

omit [B.R.NeutralTensor] in
private theorem across_rise
    {f : (B.place F v).Lhom A A'} {g : (B.place F v).Lhom D D'}
    {e : IsoA A.obj D.obj} {e' : IsoA A'.obj D'.obj}
    (h : Across (B.place F v) f g e e') :
    Across ((B.scale c).place F v) (riseL B c v f) (riseL B c v g) e e' := by
  let k := grows B c v
  let u := B.place F v
  unfold Across
  calc
    _ = k.lMap f ≫ₐ k.lMap (u.ambToL e'.hom) :=
      congrArg (k.lMap f ≫ₐ ·) (k.lMap_ambToL e'.hom).symm
    _ = k.lMap (f ≫ₐ u.ambToL e'.hom) := (k.lMap_seq ..).symm
    _ = k.lMap (u.ambToL e.hom ≫ₐ g) := congrArg k.lMap h
    _ = k.lMap (u.ambToL e.hom) ≫ₐ k.lMap g := k.lMap_seq ..
    _ = _ := congrArg (· ≫ₐ k.lMap g) (k.lMap_ambToL e.hom)

omit [B.R.NeutralTensor] in
private theorem rise_padded [SlopeTensor B.R] [SlopeTensor (B.scale c).R]
    (f : (B.place F v).Lhom A A') (P : B.R.Bundle) :
    riseL B c v (f ⊗ₐ aid ((B.place F v).atL P.inB)) =
      riseL B c v f ⊗ₐ aid (((B.scale c).place F v).atL (rise c P).inB) := by
  erw [riseL, (grows B c v).lMap_tensor, (grows B c v).lMap_aid]
  rfl

end Local

variable [B.Regular] [(B.scale c).Regular]
  [B.R.Grouping] [(B.scale c).R.Grouping]

omit [B.R.NeutralTensor] in
private theorem res_scale (hb : b.Valid)
    (a : PosReal) {p : Nat.Primes} {n : ℕ} (v : AbovePrime (T.K n) p)
    [(B.place _ (Place.finite v.1)).Central]
    [((B.scale c).place _ (Place.finite v.1)).Central]
    {X Y : Block} {M : Ink X Y (Place.finite v.1).Comp} (hm : M.Bound 0) :
    restriction (b.scale c) a ((B.scale c).place _ (Place.finite v.1))
      (embed (T.castComp _ v) M) =
    riseL B c (Place.finite v.1)
      (restriction b (a / c) _ (embed (T.castComp _ v) M)) := by
  let := (b p).central
  let := (b.scale c p).central
  have k : (B.prime p).Scales ((B.scale c).prime p) c := (B.prime p).scales_scale c
  exact resL_scale k (grows B c (Place.finite v.1))
    (B.subsector_prime v.2) ((B.scale c).subsector_prime v.2)
    (cast_integral T v hb (a / c) hm)

variable [SlopeTensor B.R] [SlopeTensor (B.scale c).R]
  {C : Centers B} {C' : Centers (B.scale c)}

/-- Preserve agreement using specified isomorphisms for active blocks. -/
theorem scaleSeating_agrees (hI : I.Valid) (hb : b.Valid)
    {e : Seating l d b} (he : Agrees C T e)
    (g : ∀ a X, IsoA ((rise c (active l d (a / c) X)).tensor (band I c)).obj
      (active (l.rescale c) d' a X).obj)
    (hg : ∀ a (F : LField) (v : Place F) [(B.place F v).Central]
      [((B.scale c).place F v).Central]
      (X Y : Block) (M : Ink X Y v.Comp), M.Bound 0 →
      Across ((B.scale c).place F v)
        (riseL B c v (act l d (a / c) v M ⊗ₐ aid ((B.place F v).atL (I.obj (fee c)))))
        (act (l.rescale c) d' a v M) (g a X) (g a Y)) :
    Agrees C' T (scaleSeating hI e g) := by
  intro a p n v X Y M hm
  let w := Place.finite v.1
  let := C _ w
  let := C' _ w
  have hs := across_rise (c := c) (f := restriction b _ _ _)
    (g := act l d (a / c) w M ⊗ₐ aid ((B.place _ w).atL (e.pad (a / c)).inB))
    (e := e.iso (a / c) p X) (e' := e.iso (a / c) p Y) (he _ p n v X Y M hm)
  rw [rise_padded, ← res_scale hb a v hm] at hs
  have k := hg a _ w X Y M hm
  erw [rise_padded (act l d (a / c) w M) (I.bun (fee c))] at k
  exact hs.trans (across_twine (P := rise c (e.pad (a / c)))
    (D := band I c) (Q := repad I c (e.pad (a / c))) k (repadIso ..))

/-- Synchronization persists through scaling. -/
theorem synced_scale (hI : I.Valid) (hb : b.Valid) (hr : Rescaled l c I d d')
    (hs : Synced C l d T b) :
    Synced C' (l.rescale c) d' T (b.scale c) := by
  choose g hg using hr
  obtain ⟨e, he⟩ := hs
  exact ⟨_, scaleSeating_agrees hI hb he g hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
