module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Loom
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Across
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Plot

/-! # Charts and their forms -/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG

variable {K : Type} [CommRing K] {X Y Z : Over (spec K)}

structure Die (X : Over (spec K)) extends Plot X.left

namespace Die

lemma exists_of (h : IsAffine X.left) : Nonempty (Die X) :=
  (Plot.exists_of h).map Die.mk

variable (a : Die X) (b : Die Y) (c : Die Z)

abbrev f := a.base X.hom
abbrev Ω := Forms a.f

abbrev res (g : Y ⟶ X) := a.ringMap b.toPlot g.left

lemma over (g : Y ⟶ X) (r) : a.res b g (a.f r) = b.f r :=
  DFunLike.congr_fun ((a.base_comp b.toPlot X.hom g.left).symm.trans
    (congrArg _ (Over.w g))) r

lemma res_id (r) : a.res a (𝟙 _) r = r :=
  DFunLike.congr_fun a.id r

lemma res_res (g : Y ⟶ X) (h : Z ⟶ Y) (r) :
    b.res c h (a.res b g r) = a.res c (h ≫ g) r :=
  DFunLike.congr_fun (a.comp b.toPlot c.toPlot g.left h.left).symm r

lemma allows (g : Y ⟶ X) : Forms.Allows a.f b.f (a.res b g) :=
  .of_comm (.id K) _ (a.over b g)

abbrev bar (g : Y ⟶ X) := Forms.map _ (a.allows b g)

lemma bar_id (x) : a.bar a (𝟙 _) x = x := by
  unfold bar
  have e : a.res a (𝟙 _) = .id _ := a.id
  refine Eq.trans ?_ (Forms.map_id a.f x)
  congr 2

lemma bar_bar (g : Y ⟶ X) (h : Z ⟶ Y) (x) :
    b.bar c h (a.bar b g x) = a.bar c (h ≫ g) x := by
  unfold bar
  rw [← Forms.map_comp]
  congr 2
  exact RingHom.ext (a.res_res b c g h)

variable {I : Band} {i : ℕ}

abbrev see : ((forms I K).val X.hom).X i →+ a.Ω := read X.hom a.x

lemma see_inj : Function.Injective (a.see (I:=I) (i:=i)) := read_inj X.hom a.x

lemma grade (x : ((forms I K).val X.hom).X i) :
    a.see x ∈ Forms.grade _ i := read_graded ..

lemma see_shift (g : Y ⟶ X) (x : ((forms I K).val X.hom).X i) :
    b.see ((shift (forms I K) g).f i x) = a.bar b g (a.see x) :=
  read_res g.left (Over.w g) a.x b.x _ (a.w b.toPlot g.left) x

lemma realize (l : I.lo ≤ i) (h : I.sees i)
    {x} (hx : x ∈ Forms.grade a.f i) :
    ∃ y : ((forms I K).val X.hom).X i, a.see y = x :=
  read_range X.hom a.x l h hx

end Die
end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
