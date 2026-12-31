module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.ResL
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Scales.ScaleL

/-!
# Compatibility of sector restriction with changes of scale

We compare two ways from `u.L` to `v'.L` where `v` is a sector
of `u` and `u',v'` are their rescalings. Sector restriction
commutes with scaling. We treat integral arrows, using windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync

open Arith Filter
open scoped Ac

variable {R : Arith} {c d : {x : ℝ // 0 < x}}
  [R.Grouping] [(R.scale c).Grouping]
  {u v : R.Place} {u' v' : (R.scale c).Place}
  (hu : u.Scales u' d) (hv : v.Scales v' d)
  (h : v.SectorOf u) (h' : v'.SectorOf u')
  {a b : ℝ} (e : d * a = b)
  {A B : R.Bundle}

set_option backward.isDefEq.respectTransparency.types false in
include h h' in
private theorem tailOut_scale (X : R.C) :
    (hu.tailId e X).hom ≫ₐ u'.tailOut v' b X =
    u.tailOut v a X ≫ₐ (hv.tailId e X).hom := by
  apply (u.cutTail_epic a X).cancel.mp
  rw [← Mor.seq_assoc, ← Mor.seq_assoc, h.cut_tailOut, hu.cut_tailId, hv.cut_tailId]
  exact h'.cut_tailOut b X

variable [u.Central] [u'.Central]

omit [R.Grouping] [(R.scale c).Grouping] in
private theorem onTail_scale (f : Mor (u.formal A) (u.formal B)) :
    (hu.tailId e A.obj).hom ≫ₐ u'.readTail (A := A.scale c) (B := B.scale c) b (hu.formalScale f) =
    u.readTail a f ≫ₐ (hu.tailId e B.obj).hom := by
  erw [← hu.read_formalScale e]
  erw [Place.Scales.carry, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

variable [v.Central] [v'.Central]

include h h'

private theorem resF_scale (f : Mor (u.formal A) (u.formal B)) :
    hv.formalScale (u.resF v f) =
      u'.resF v' (X := (A.scale c).inB) (Y := (B.scale c).inB) (hu.formalScale f) := by
  erw [h'.eq_resF_iff (X := (A.scale c).inB) (Y := (B.scale c).inB)]
  intro b
  have e := Place.Scales.div_eqn d b
  apply (hu.tailId e A.obj).hom_epic.cancel.mp
  erw [← Mor.seq_assoc, tailOut_scale hu hv h h', Mor.seq_assoc,
    onTail_scale hv,
    ← Mor.seq_assoc (hu.tailId e A.obj).hom, onTail_scale hu, Mor.seq_assoc,
    tailOut_scale hu hv h h', ← Mor.seq_assoc, ← Mor.seq_assoc (u.readTail _ f)]
  erw [h.tailOut_resF _ (X := A.inB) (Y := B.inB) f]
  rfl

theorem resL_scale {f : u.Lhom A B} (hf : u.HasBound f 0) :
    u'.resL v' (hu.lMap f) = hv.lMap (u.resL v f) := by
  obtain ⟨g, hg⟩ := (u.hasBound_zero_iff _).mp hf
  rw [← hg]
  conv_lhs => erw [hu.lMap_formalToL, h'.resL_toL]
  conv_rhs => erw [h.resL_toL, hv.lMap_formalToL]
  exact congrArg v'.toL (resF_scale hu hv h h' g).symm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Sync
