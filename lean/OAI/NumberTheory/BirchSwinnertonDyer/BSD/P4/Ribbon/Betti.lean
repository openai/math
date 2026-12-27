module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coefficient
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Lit

/-!
# Betti moves on the arch band

`bettiOut_link`, `bettiIn_link`: the arch band with primary coefficient
identifies with the Betti-template band via identity normalized signals,
strictly (Fits identity toll).

`betaRow`, `betaCol`: the corresponding vertical matrix rows and columns,
to and from scalar bands.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

open _root_.CategoryTheory CategoryTheory

variable {C : Context} {X : Ribbon}

lemma bettiOut_link (hx : X.Valid C) (A c) :
    BLink C (X.prim A c) (X.betti A.obj) := by
  exact (litOut A c hx).1

lemma bettiOut_fits (hx : X.Valid C) (A c) :
    (bres C (X.prim A c) (X.betti A.obj)).Fits 1 := by
  exact (litOut A c hx).2

lemma bettiIn_link (hx : X.Valid C) (A : Primary) (c) :
    BLink C (X.betti A.obj) (X.prim A c) := by
  exact (litIn A c hx).1

lemma bettiIn_fits (hx : X.Valid C) (A : Primary) (c) :
    (bres C (X.betti A.obj) (X.prim A c)).Fits 1 := by
  exact (litIn A c hx).2

/-- Betti identification on arch band. -/
@[simps!]
def bettiIso (hx : X.Valid C) (A c) :
    (X.prim A c).arch C ≅ (X.betti A.obj).arch C :=
  (bettiOut_link hx A c).iso (bettiIn_link hx A c)

/-- Read one Betti coordinate in the vertical frame. -/
def betaRow (C : Context) (X : Ribbon) (A : Primary) (c : ℝ) (i : A.obj.ι) :
    (X.prim A c).arch C ⟶ (X.tag 1).arch C :=
  bres C _ (X.betti A.obj) ≫ (bettiRow C X A.obj i).localMap _

/-- Insert one Betti coordinate. -/
def betaCol (C : Context) (X : Ribbon) (A : Primary) (c : ℝ) (i : A.obj.ι) :
    (X.tag 1).arch C ⟶ (X.prim A c).arch C :=
  (bettiCol C X A.obj i).localMap _ ≫ bres C (X.betti A.obj) _

lemma betaRow_fits (hx : X.Valid C) (A c i) : (betaRow C X A c i).Fits 1 := by
  simpa using! (bettiOut_fits hx A c).comp (bettiRow_fits hx A.obj i _)

lemma betaCol_fits (hx : X.Valid C) (A c i) : (betaCol C X A c i).Fits 1 := by
  simpa using! (bettiCol_fits hx A.obj i _).comp (bettiIn_fits hx A c)

lemma betaCol_row (hx : X.Valid C) (A c i j) :
    betaCol C X A c i ≫ betaRow C X A c j = if i = j then 𝟙 _ else 0 := by
  rw [betaCol,betaRow,Category.assoc,← Category.assoc (bres ..),
    (bettiIn_link hx A c).cancel (bettiOut_link hx A c),
    Category.id_comp,← Wide.Hom.localMap_comp,bettiCol_row hx]
  split <;> rfl

lemma sum_betaRow_col (hx : X.Valid C) (A c) :
    ∑ i, betaRow C X A c i ≫ betaCol C X A c i = 𝟙 _ := by
  simp only [betaRow,betaCol,Category.assoc]
  rw [← Preadditive.comp_sum]
  simp only [← Category.assoc]
  rw [← Preadditive.sum_comp]
  simp only [← Wide.Hom.localMap_comp]
  rw [← Wide.Hom.localMap_sum,sum_bettiRow_col hx,Wide.Hom.localMap_id,Category.id_comp]
  exact (bettiOut_link hx A c).cancel (bettiIn_link hx A c)

/-- Naturality for switches, restrictions, and width changes. -/
lemma bettiOut_naturality {Y : Ribbon} {A c d}
    (h : Link C (X.prim A c) (Y.prim A d))
    (k : Link C (X.betti A.obj) (Y.betti A.obj)) :
    (res C (X.prim A c) (Y.prim A d)).localMap (.infinite ratInf) ≫
        bres C (Y.prim A d) (Y.betti A.obj) =
      bres C (X.prim A c) (X.betti A.obj) ≫
        (res C (X.betti A.obj) (Y.betti A.obj)).localMap (.infinite ratInf) := by
  rw [h.band_res,k.band_res]
  exact h.band.comm (bettiOut_link (h.tgt.tag _) A d)
    (bettiOut_link (h.src.tag _) A c) k.band

lemma bettiIn_naturality {Y : Ribbon} {A c d}
    (h : Link C (X.prim A c) (Y.prim A d))
    (k : Link C (X.betti A.obj) (Y.betti A.obj)) :
    bres C (X.betti A.obj) (X.prim A c) ≫
        (res C (X.prim A c) (Y.prim A d)).localMap (.infinite ratInf) =
      (res C (X.betti A.obj) (Y.betti A.obj)).localMap (.infinite ratInf) ≫
        bres C (Y.betti A.obj) (Y.prim A d) := by
  rw [h.band_res,k.band_res]
  exact (bettiIn_link (h.src.tag _) A c).comm h.band k.band
    (bettiIn_link (h.tgt.tag _) A d)

/-- Entrywise comparison. -/
lemma betaCol_res_row {Y : Ribbon} {A c d}
    (h : Link C (X.prim A c) (Y.prim A d))
    (k : Link C (X.betti A.obj) (Y.betti A.obj)) (i j) :
    betaCol C X A c i ≫ (res C (X.prim A c) (Y.prim A d)).localMap (.infinite ratInf) ≫
        betaRow C Y A d j =
      (bettiCol C X A.obj i ≫ res C (X.betti A.obj) (Y.betti A.obj) ≫
        bettiRow C Y A.obj j).localMap (.infinite ratInf) := by
  rw [betaRow,← Category.assoc (Wide.Hom.localMap ..), bettiOut_naturality h k, betaCol,
    Category.assoc, Category.assoc (bres C (X.prim A c) _),
    ← Category.assoc (bres C (X.betti A.obj) _)]
  have hx : X.Valid C := h.src.tag _
  rw [(bettiIn_link hx A c).cancel (bettiOut_link hx A c), Category.id_comp]
  rfl

lemma bettiOut_hom (hx : X.Valid C) {A B : Primary} (f : A.obj ⟶ B.obj) (c) :
    (arrow C (X.prim A c) (X.prim B c) f.matrix).localMap (.infinite ratInf) ≫
        bres C (X.prim B c) (X.betti B.obj) =
      bres C (X.prim A c) (X.betti A.obj) ≫
        (arrow C (X.betti A.obj) (X.betti B.obj) f.matrix).localMap (.infinite ratInf) := by
  have h := primary_has hx f c
  have k := betti_has hx _ _ f.conj
  rw [h.band_arrow,k.band_arrow]
  exact ((bettiOut_link hx A c).naturality (bettiOut_link hx B c) h.band k.band HEq.rfl).symm

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon
