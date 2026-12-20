module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.OverWidth
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Detect
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Fields
import OAI.NumberTheory.BSD.RADCOM.EC.Local.Galois
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Descent to number fields

Sections of every width over KB are defined over a number field.
We use this in particular for the stationary multipliers.

Tuple points (torsion, or on finitely many axes) also descend.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.RADCOM.Curve

open CategoryTheory AG AG.Space

variable (E : Curve)

lemma exists_over_point (p : pt KB ⟶ E.X KB) : ∃ F, p.Over F := by
  obtain ⟨P,rfl⟩ := (E.points KB).surjective p
  exact ⟨E.pointField P, (E.over_points_iff_map P).mpr
    (fun σ h => (E.mem_fix_pointField P σ).mp h)⟩

lemma over_point_gridField {n : ℕ} [NeZero n] {p : pt KB ⟶ E.X KB} (hp : n • p = 0) :
    p.Over (E.gridField n) := by
  obtain ⟨P,rfl⟩ := (E.points KB).surjective p
  refine (E.over_points_iff_map P).mpr fun σ h =>
    (E.mem_fix_gridField n σ).mp h P (E.mem_grid.mpr ?_)
  apply (E.points KB).injective
  rw [map_nsmul, hp, map_zero]

variable {ι : Type} (c : ι → Color)

lemma exists_over_tuple [Finite ι] (p : pt KB ⟶ E.powX KB c) : ∃ F, p.Over F := by
  let := Fintype.ofFinite ι
  choose F h using fun i => ((c i).curve E).exists_over_point (p ≫ E.axis KB c i)
  exact ⟨Finset.univ.sup F, Hom.Over.of_proj fun i =>
    (h i).mono (Finset.le_sup (f := F) (Finset.mem_univ i))⟩

lemma over_tuple_gridField {n : ℕ} [NeZero n] {p : pt KB ⟶ E.powX KB c}
    (hp : n • p = 0) :
    p.Over (E.gridField n ⊔ aux.gridField n) := by
  refine Hom.Over.of_proj fun i => ?_
  have a := E.axis_additive KB c i
  have e : n • (p ≫ E.axis KB c i) = 0 := by
    rw [← a.nsmul_comp, hp, a.zero_comp]
  apply (((c i).curve E).over_point_gridField e).mono
  cases c i
  · exact le_sup_left
  · exact le_sup_right

lemma exists_over_tuple_tors {p : pt KB ⟶ E.powX KB c} (hp : IsOfFinAddOrder p) :
    ∃ F, p.Over F := by
  obtain ⟨n,hn,h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hp
  have : NeZero n := ⟨hn.ne'⟩
  exact ⟨_, E.over_tuple_gridField c h⟩

lemma exists_over_width [WidthRank] (I : OptI KB) {W : HMat ι}
    {s : (E.powX KB c).Fn} (hs : s ∈ (E.width I c W).sects) :
    ∃ F, s.Over F := by
  obtain ⟨S,hS⟩ := W.exists_on
  let f : S → ι := Subtype.val
  have := WidthRank.finite E I c W
  refine Line.exists_over (E.over_width I c (fun _ => le_rfl) W) ?_ hs
  intro t ht ht0
  refine (E.dense_powX_kb c).eq_zero_value ht ?_
  intro p _
  obtain ⟨F,hF⟩ := E.exists_over_tuple _ (p ≫ E.axes KB c f)
  refine Eq.trans (E.width_sect_apply I c hS ht ?_)
    (ht0 F _ (E.width_point I c W _) (hF.comp (E.over_pad c f)))
  intro i hi
  exact (E.pad_apply KB c (f := f) Subtype.val_injective
    (value (p ≫ E.axes KB c f)) ⟨i,hi⟩).symm

end OAI.NumberTheory.BSD.RADCOM.Curve
