module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GeometryQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FunctionField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.AffineCharts

/-! # Cofiltering nonempty charts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory AlgebraicGeometry Filter
namespace BSD.Plate.QP
open Common Sch

variable {R : Type} [CommRing R]

/-- A nonempty affine chart with its coordinate data.
When X is integral these form a filtering family (atBot). -/
structure Pool (X : QP R) extends X.space.AffChart where
  nontriv : Nontrivial S

attribute [instance] Pool.nontriv

namespace Pool
variable {X : QP R} (c : X.Pool)

-- Access the underlying chart via c.toAffChart, and its
-- fields by c.a etc. (no coercion).

abbrev obj := X.chart c.toAffChart

abbrev ι : c.obj ⟶ X := X.chartι c.toAffChart

instance : Preorder X.Pool := Preorder.lift toAffChart

variable {c} {d e : X.Pool}

lemma le_iff : c ≤ d ↔ c.toAffChart ≤ d.toAffChart := Iff.rfl

abbrev res (h : c ≤ d) : d.S →+* c.S := AffChart.res (le_iff.mp h)

lemma res_a (h : c ≤ d) : (res h).comp d.a = c.a :=
  AffChart.res_a _

lemma map_res (h : c ≤ d) :
    X.space.map _ (res_a h) d.pt = c.pt :=
  AffChart.map_res _

lemma res_refl : res (le_refl c) = .id _ := AffChart.res_refl

lemma res_trans (h : c ≤ d) (k : d ≤ e) :
    res (h.trans k) = (res h).comp (res k) :=
  AffChart.res_trans _ _

/-- Transition morphism from a smaller chart. -/
def homOfLE (h : c ≤ d) : c.obj ⟶ d.obj :=
  ⟨specMap _ (res_a h)⟩

lemma commute (h : c ≤ d) : homOfLE h ≫ d.ι = c.ι := by
  apply QP.hom_ext
  exact (specMap_ofPt X.space d.pt _ (res_a h)).trans
    (congrArg _ (map_res h))


lemma ext_over {Y : QP R} (f g : Y ⟶ c.obj) (h : f ≫ c.ι = g ≫ c.ι) : f = g := by
  apply QP.hom_ext
  apply Sch.hom_ext
  intro A _ a x
  exact (X.chartι c.toAffChart).hom.app_injective_of_mono a
    (congrArg (fun k => QP.Hom.hom k |>.app a x) h)

lemma homOfLE_refl : homOfLE (le_refl c) = 𝟙 _ := by
  apply ext_over
  rw [commute, Category.id_comp]

lemma homOfLE_comp (h : c ≤ d) (k : d ≤ e) :
    homOfLE h ≫ homOfLE k = homOfLE (h.trans k) := by
  apply ext_over
  rw [Category.assoc, commute, commute, commute]

lemma range_ι (c : X.Pool) :
    Set.range c.ι.hom.scheme.left = c.opens :=
  c.range_hom

lemma exists_mem_le {p : X.space.scheme.left} {U : X.space.scheme.left.Opens}
    (hp : p ∈ U) :
    ∃ c : X.Pool, p ∈ c.opens ∧ c.opens ≤ U := by
  obtain ⟨c,h,k⟩ := exists_affChart_le hp
  exact ⟨⟨c,c.nontrivial h⟩,h,k⟩

instance [Nonempty X.space.scheme.left] : Nonempty X.Pool := by
  obtain ⟨c,h⟩ := exists_affChart_nontrivial X.space
  exact ⟨⟨c,h⟩⟩

instance [AlgebraicGeometry.IsIntegral X.space.scheme.left] : IsCodirectedOrder X.Pool where
  directed c d := by
    obtain ⟨e,-,h⟩ := exists_mem_le (X:=X) (U:=c.opens ⊓ d.opens)
      ⟨c.genericPoint_mem,d.genericPoint_mem⟩
    exact ⟨e,le_inf_iff.mp h⟩


lemma eventually_opens_le (U : X.space.scheme.left.Opens) (hu : (U : Set X.space.scheme.left).Nonempty) :
    ∀ᶠ c : X.Pool in atBot, c.opens ≤ U := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨c,-,k⟩ := exists_mem_le (X:=X) (U:=U) hx
  filter_upwards [eventually_le_atBot c] with d h
  exact le_trans (show d.opens ≤ c.opens from h) k

lemma eventually_range_le (U : X.space.scheme.left.Opens) (hu : (U : Set X.space.scheme.left).Nonempty) :
    ∀ᶠ c : X.Pool in atBot, Set.range c.ι.hom.scheme.left ⊆ U := by
  filter_upwards [eventually_opens_le U hu] with c h
  rw [range_ι]
  exact h

end Pool
end BSD.Plate.QP

end OAI.NumberTheory.BirchSwinnertonDyer
