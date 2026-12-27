module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Restriction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Aster.Fork
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Consonant

/-!
# Restrictions agree

For plain same-root restriction, an elementary refinement:
the source spokes vanish even by literal domination
(some target cut is smaller). This includes the dead case,
not by comparing corresponding spokes, but due to a zero
target cut.

Thus we identify `Ribbon.res` with `TreeWire.res`.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict

open P2 SharedCat P3.Stars

variable {C : Context} {X Y : Ribbon}
variable (h : X.Restrict Y)

include h

lemma spoke_le (ne : Y.star.mask.Nonempty) {i} (hi : i ∈ X.leaves) :
    Y.star.spoke i ≤ X.star.spoke i :=
  Aster.wind_le_of_le h.star h.root ne (X.mem_leaves.mp hi)

variable (hx : X.Valid C) (hy : Y.Valid C)
include hx hy

lemma cut_le (ne : Y.star.mask.Nonempty) {i} (hi : i ∈ X.leaves) :
    Y.cut i ≤ X.cut i := by
  rw [cut,cut,h.root]
  exact Spoke.Valid.cut_mono _ _
    (hy.spoke (h.leaves hi)) (hx.spoke hi) (h.spoke_le ne hi)

lemma cell_refines :
    X.cell.Refines Y.cell := by
  refine .of_le h.word ((X.twist_le_twist).mpr h.base) ?_
  intro p hp
  obtain ⟨i,hi,rfl⟩ := X.mem_cuts.mp hp
  by_cases ne : Y.star.mask.Nonempty
  · exact ⟨_,Y.cut_mem (h.leaves hi),h.cut_le hx hy ne hi⟩
  obtain ⟨j,hj,hz⟩ := Y.star.exists_zero_wind ne
  change Y.star.spoke j = 0 at hz
  refine ⟨_,Y.cut_mem (Y.mem_leaves.mpr hj),?_⟩
  rw [cut,hz,Spoke.cut_zero]
  exact (X.cut i).property

lemma refines :
    (X.wireData C).Refines (Y.wireData C) :=
  ⟨h.root,h.cell_refines hx hy⟩

lemma res_eq :
    res C X Y = (X.wire C).res (Y.wire C) := by
  exact h.consonant hx hy (h.refines hx hy)

lemma res_spec :
    (X.wire C).ResSpec (Y.wire C) (res C X Y) := by
  rw [h.res_eq hx hy]
  exact hx.wire.res_spec hy.wire (h.refines hx hy)

lemma res_onE {a b} (ha : (X.wide C).High a) (hb : (Y.wide C).High b) (ab : a ≤ b) :
    (res C X Y).onE ha hb ((h.fits hx hy).le ab) =
      ((X.wire C).dressE a).res ((Y.wire C).dressE b) :=
  (h.res_spec hx hy).onE ha hb ab

lemma res_app (v k l) :
    ((res C X Y).localMap v).app ((h.fits hx hy v).refl k) ((h.fits hx hy v).refl l) =
      ((X.wire C).dressB v k l).res ((Y.wire C).dressB v k l) :=
  (h.res_spec hx hy).app v k l

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Restrict
