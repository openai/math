module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Surface
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Beacon.Beam

/-!
# Wide insertion cube
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P3.Raw.Sheet
open SharedCat Stars P4 Common Beacon

variable {C : Context} (D : Sheet C) {J : Finset ℝ}

/-- Wide insertion cube. -/
@[instance_reducible] def cresset (e : Insertion (Valid C) J) (M : FAb) :
    Subsets J ⥤ Wide (Place ℚ) (Curr C) where
  obj s := D.wide (e.stars.obj s).val M
  map _ := D.shift D _ _ M
  map_id s := D.shift_refl (e.stars.obj s).property M
  map_comp {s t u} f g :=
    let hp : Pass D D (e.stars.obj s).val (e.stars.obj t).val :=
      ⟨le_rfl,(e.stars.map f).le,(e.stars.obj s).property,(e.stars.obj t).property⟩
    let hq : Pass D D (e.stars.obj t).val (e.stars.obj u).val :=
      ⟨le_rfl,(e.stars.map g).le,(e.stars.obj t).property,(e.stars.obj u).property⟩
    (hp.shift_shift hq M).symm

lemma cresset_fits (e : Insertion (Valid C) J) (M : FAb) {s t} (f : s ⟶ t) :
    ((D.cresset e M).map f).Fits 1 :=
  let hp : Pass D D (e.stars.obj s).val (e.stars.obj t).val :=
    ⟨le_rfl,(e.stars.map f).le,(e.stars.obj s).property,(e.stars.obj t).property⟩
  hp.strict rfl M

lemma sconce (e : Insertion (Valid C) J) (M : FAb) :
    Wide.Static (D.cresset e M) := ⟨fun _ _ f => D.cresset_fits e M f⟩

end BSD.P3.Raw.Sheet

end OAI.NumberTheory.BirchSwinnertonDyer
