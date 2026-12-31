module

public import OAI.AlgebraicGeometry.Langlands.Betti.An.AnPlot
public import OAI.AlgebraicGeometry.Langlands.Betti.Form.Cohom
public import OAI.AlgebraicGeometry.Langlands.Betti.SS
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.DiagonalTheory

/-!
# Betti cohomology

Line classes will be introduced separately on smooth proper schemes only
(`Z.Classes`): `Bt.theory` is an HTheory purely for the sake of its functor.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y Z : Over (spec ℂ)} {i : ℕ}

abbrev Bt (X : Over (spec ℂ)) := Form.H (An X)

namespace Bt

abbrev pull (f : X ⟶ Y) : (Bt Y).Hom (Bt X) := Form.pullH (An.holo f)

abbrev antiPull (f : X.left ⟶ Y.left)
    (w : f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ)) : (Bt Y).Hom (Bt X) :=
  Form.antiPullH (An.anti f w)

abbrev cc (X : Over (spec ℂ)) (i : ℕ) := Form.ccH (An X) i

lemma pull_id (x : Bt X i) : pull (𝟙 X) i x = x := Form.pullH_id x

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : Bt Z i) :
    pull (f ≫ g) i x = pull f i (pull g i x) :=
  Form.pullH_comp (An.holo g) (An.holo f) x


/-- HTheory with dummy c (zero). -/
abbrev theory : HTheory ℂ ℂ where
  H := Bt
  pull := pull
  c _ := 0
  pull_id _ := GAlg.Hom.ext (funext fun _ => LinearMap.ext fun x => pull_id x)
  pull_comp f g := GAlg.Hom.ext (funext fun _ => LinearMap.ext fun x => pull_comp f g x)

abbrev fil : theory.Filtration := fun X => Form.filH (An X)

end Bt

lemma SS.of_sp (h : HTheory.SP X) : SS X := of_proper h.smooth h.proper

abbrev AntiOver (X Y : Over (spec ℂ)) (f : X.left ⟶ Y.left) :=
  f ≫ Y.hom = X.hom ≫ sp (starRingEnd ℂ)

namespace AntiOver

lemma pre (f : X ⟶ Y) {g : Y.left ⟶ Z.left} (w : AntiOver Y Z g) :
    AntiOver X Z (f.left ≫ g) := by rw [AntiOver, Category.assoc, w, Over.w_assoc]

lemma post {f : X.left ⟶ Y.left} (w : AntiOver X Y f) (g : Y ⟶ Z) :
    AntiOver X Z (f ≫ g.left) := by rwa [AntiOver, Category.assoc, Over.w]

@[reassoc] lemma sq : sp (starRingEnd ℂ) ≫ sp (starRingEnd ℂ) = 𝟙 _ :=
  ext_spec An.conjTest_sq

def comp {f : X.left ⟶ Y.left} {g : Y.left ⟶ Z.left}
    (w : AntiOver X Y f) (w' : AntiOver Y Z g) : X ⟶ Z :=
  Over.homMk (f ≫ g) (by rw [Category.assoc, w', ← Category.assoc, w, Category.assoc,
    sq, Category.comp_id])

end AntiOver


namespace An

lemma antiMap_pre (f : X ⟶ Y) {g} (w : AntiOver Y Z g) :
    antiMap (f.left ≫ g) (w.pre f) = antiMap g w ∘ map f := rfl

lemma antiMap_post {f} (w : AntiOver X Y f) (g : Y ⟶ Z) :
    antiMap (f ≫ g.left) (w.post g) = map g ∘ antiMap f w := by
  funext x
  apply hom_injective
  simp only [Function.comp_apply, hom_antiMap, hom_map, Category.assoc]

lemma map_comp_anti {f g} (w : AntiOver X Y f) (w' : AntiOver Y Z g) :
    map (w.comp w') = antiMap g w' ∘ antiMap f w := by
  funext x
  apply hom_injective
  simp only [Function.comp_apply, hom_antiMap, hom_map, Category.assoc, AntiOver.sq_assoc]
  rfl

end An

lemma Form.pullH_congr {U V : Type} [TopologicalSpace U] [PlotSpace U]
    [TopologicalSpace V] [PlotSpace V]
    {f g : U → V} {hf : Holo f} {hg : Holo g} (e : f = g) :
    Form.pullH hf = Form.pullH hg := by cases e; rfl

lemma Form.antiPullH_congr {U V : Type} [TopologicalSpace U] [PlotSpace U]
    [TopologicalSpace V] [PlotSpace V]
    {f g : U → V} {hf : Anti f} {hg : Anti g} (e : f = g) :
    Form.antiPullH hf = Form.antiPullH hg := by cases e; rfl


namespace Bt

lemma antiPull_pre (f : X ⟶ Y) {g} (w : AntiOver Y Z g) (x : Bt Z i) :
    antiPull (f.left ≫ g) (w.pre f) i x = pull f i (antiPull g w i x) :=
  Form.antiPullH_comp_holo (An.anti g w) (An.holo f) x

lemma antiPull_post {f} (w : AntiOver X Y f) (g : Y ⟶ Z) (x : Bt Z i) :
    antiPull (f ≫ g.left) (w.post g) i x = antiPull f w i (pull g i x) := by
  unfold pull antiPull
  rw [← Form.antiPullH_holo_comp]
  exact congrArg (fun f : (Bt Z).Hom (Bt X) => f i x)
    (Form.antiPullH_congr (An.antiMap_post w g))

lemma pull_comp_anti {f g} (w : AntiOver X Y f) (w' : AntiOver Y Z g) (x : Bt Z i) :
    pull (w.comp w') i x = antiPull f w i (antiPull g w' i x) := by
  unfold pull antiPull
  rw [← Form.pullH_comp_anti]
  exact congrArg (fun f : (Bt Z).Hom (Bt X) => f i x)
    (Form.pullH_congr (An.map_comp_anti w w'))

lemma antiPull_congr {f g} {w : AntiOver X Y f} {w' : AntiOver X Y g}
    (e : f = g) : antiPull f w = antiPull g w' := by cases e; rfl

end Bt
end OAI.AlgebraicGeometry.Langlands.Betti
