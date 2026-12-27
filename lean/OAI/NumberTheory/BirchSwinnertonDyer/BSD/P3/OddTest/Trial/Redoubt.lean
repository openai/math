module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Plain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Overpass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Stable
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Sheet.Loc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Tests
import OAI.NumberTheory.BirchSwinnertonDyer.LongExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation

/-!
# The quotient system
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial

open Stars P4 Raw SharedCat _root_.CategoryTheory CategoryTheory Limits

variable {C : Context} (T : Trial C)

variable (M : T.Rep)

@[expose] public section

abbrev garrison : T.Arc ⥤ Actual C := (T.atlas.M M).system T.D

abbrev hillside : T.Arc ⥤ Actual C :=
  (Stars.restrict (fun _ h => (T.chart ⟨_,h⟩ arch).property)).obj ((T.atlas.L M arch).system T.D)

def besiege : T.garrison M ⟶ T.hillside M where
  app a := T.loc M a arch
  naturality _ _ f := T.move_loc M arch f.le

@[instance_reducible] def redoubt : T.Arc ⥤ Actual C where
  obj a := cokernel ((T.besiege M).app a)
  map f := cokernel.map _ _ _ _ ((T.besiege M).naturality f).symm
  map_id a := by
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, (T.hillside M).map_id,
      Category.id_comp, Category.comp_id]
  map_comp f g := by
    rw [← cancel_epi (cokernel.π _), cokernel.π_desc, cokernel.π_desc_assoc,
      Category.assoc, cokernel.π_desc, (T.hillside M).map_comp, Category.assoc]

@[instance_reducible] def skyline : T.hillside M ⟶ T.redoubt M where
  app _ := cokernel.π _
  naturality _ _ _ := (cokernel.π_desc ..).symm

lemma skyline_ses : IsSES (T.besiege M) (T.skyline M) :=
  .of_app (fun a => IsSES.cokernel (T.loc M a arch))

abbrev country := (Node.glob T.S).base C.model.axes

end

/-! ## Insertion cube -/

variable {J : Finset ℝ} (e : Insertion ((Node.glob T.S).Ok C.model.axes) J)

abbrev bloom : Insertion (Valid C) J :=
  e.relax (fun _ h => Wheel.valid (⟨_,h⟩ : T.Arc))

abbrev fieldL := T.D.insertions (.laur arch) (T.bloom e) M.ab

lemma fieldL_map {s t} (f : s ⟶ t) :
    (T.fieldL M e).map f = (T.hillside M).map (e.stars.map f) :=
  (((T.atlas.L M arch).system_map_root rfl T.D (T.chart (e.stars.obj s) arch)
      (T.chart (e.stars.obj t) arch) (homOfLE (e.stars.map f).le) rfl).trans (move_app ..)).symm

def billow : T.fieldL M e ⟶ e.diagram (T.redoubt M) where
  app s := (T.skyline M).app (e.stars.obj s)
  naturality _ _ f := by
    rw [T.fieldL_map]
    exact (T.skyline M).naturality (e.stars.map f)

open _root_.HomologicalComplex HomologicalComplex

lemma redoubt_insert : AcyclicInsert (T.redoubt M) (Real.log 2) T.D.width := by
  intro J e he i hi
  have p : Plump T.D.width (T.bloom e) := Plump.of_Large he
  let v : Common.SPlace ℚ T.S := ⟨arch,T.arch_mem⟩
  have s : IsSES (T.D.insertLoc T.S (T.bloom e) M.ab v) (T.billow M e) :=
    .of_app fun j => (T.skyline_ses M).app (e.stars.obj j)
  rw [exactAt_iff_isZero_homology]
  refine ((s.map (cubeFr J).cochainFunctor).les.isZero₃_iff i).mpr ⟨?_,?_⟩
  · exact (T.D.insertions_exact _ _ p _ i hi).isZero_homology.epi _
  · rcases lt_or_ge (i+1) (J.card:ℤ) with k|k
    · exact (T.D.insertions_exact _ _ p _ _ k).isZero_homology.mono _
    · rw [show i+1 = (J.card:ℤ) by omega]
      exact T.D.top_loc T.S _ p M.ab v

public theorem stable :
    Stars.Stable (T.redoubt M) T.country (Real.log 2) T.D.width :=
  Stars.Stable.right (Node.stage _ _)
    ((T.atlas.M M).tests_full T.D rfl _)
    (((T.atlas.L M arch).tests_full T.D rfl _).restrict _)
    (T.skyline_ses M) (T.redoubt_insert M)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.OddTest.Trial
