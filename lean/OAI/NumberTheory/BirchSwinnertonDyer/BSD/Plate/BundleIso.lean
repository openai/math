module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.LocallyProd
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Basic
public import Mathlib.Topology.Homotopy.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Homotopy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProductTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AnalyticPt
import Mathlib.Analysis.Convex.Contractible
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Local

/-!
# Invariance for bundles with contractible fiber

A Zariski local product from `LocallyProd` gives a topological local
product on complex points. Pullback then induces an isomorphism on
Betti when the fiber is contractible (e.g. affine space).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open _root_.Topology Topology TopologicalSpace Function CategoryTheory
open scoped BSD.Common.Analytic

section Top

variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace W]

private lemma local_homeo {u : X → Y} {i : W × Z → X} {j : W → Y}
    (hi : IsEmbedding i) (hj : IsEmbedding j) (c : ∀ p, u (i p) = j p.1)
    (lift : ∀ x w, u x = j w → ∃ p, i p = x ∧ p.1 = w)
    (V : Set Y) (h : V ⊆ Set.range j) :
    ∃ e : V × Z ≃ₜ (u ⁻¹' V), ∀ p, u (e p) = p.1 := by
  choose f hf using fun y : V => h y.2
  have emb : IsEmbedding f := by
    apply hj.of_comp_iff.mp
    have : j ∘ f = Subtype.val := funext hf
    rw [this]
    exact .subtypeVal
  have val (p : V × Z) : u (i (f p.1,p.2)) = p.1 := (c _).trans (hf _)
  let g : V × Z → (u ⁻¹' V) := fun p =>
    ⟨i (f p.1,p.2), show u _ ∈ V by rw [val]; exact p.1.prop⟩
  have hg : IsEmbedding g :=
    IsEmbedding.subtypeVal.of_comp_iff.mp (hi.comp (emb.prodMap .id))
  have surj : Surjective g := by
    intro x
    let y : V := ⟨u x,x.2⟩
    obtain ⟨⟨_,z⟩,hz,rfl⟩ := lift x (f y) (hf y).symm
    exact ⟨(y,z),Subtype.ext hz⟩
  exact ⟨(Equiv.ofBijective g ⟨hg.injective,surj⟩).toHomeomorphOfIsInducing hg.isInducing,val⟩

open Sing

private lemma iso_of_homeo [ContractibleSpace Z] {u : X → Y} (hu : Continuous u)
    (V : Set Y) (e : V × Z ≃ₜ (u ⁻¹' V)) (he : ∀ p, u (e p) = p.1)
    (M : Type) [AddCommGroup M] :
    Bijective (bPull (hu.restrictPreimage (s := V)) M) := by
  have hb : Bijective (bPull e.continuous M) := pull_qi_homeomorph e M
  apply (hb.of_comp_iff' _).mp
  have h := hu.restrictPreimage (s := V)
  change Bijective ((bPull e.continuous M).comp (bPull h M))
  rw [← bPull_comp, bPull_congr _ continuous_fst M (fun p => Subtype.ext (he p))]
  exact pull_qi_fst _ _ _

end Top

namespace QP

open AlgebraicGeometry
variable {R : Type} [CommRing R] {X Y Z : QP R} {u : X ⟶ Y}

lemma contractible_affine (s : R →+* ℂ) (I : Type) [Finite I] :
    ContractibleSpace ((affine R I).space.pt s) :=
  (Common.Sch.AffineSpace.homeo I s).contractibleSpace

lemma LocallyProd.exists_homeo (h : LocallyProd u Z) (s : R →+* ℂ) (y : Y.space.pt s) :
    ∃ U, y ∈ U ∧ IsOpen U ∧ ∀ V : Set (Y.space.pt s), V ⊆ U →
      ∃ e : V × Z.space.pt s ≃ₜ (u.hom.app s ⁻¹' V), ∀ p, u.hom.app s (e p) = p.1 := by
  obtain ⟨W,j,i,hj,hy,sq⟩ := h.chart y
  have hj' := j.hom.isOpenEmbedding_app s
  have hi := sq.flip.prop @IsOpenImmersion hj
  refine ⟨_,hy,hj'.isOpen_range,local_homeo
    ((i.hom.isOpenEmbedding_app s).isEmbedding.comp
      (W.space.prodHomeo Z.space s).symm.isEmbedding)
    hj'.isEmbedding ?_ ?_⟩
  · intro p
    exact congrArg (fun f => f.app s p) sq.w
  · exact fun x w => sq.lift x w

/-- Betti invariance under a locally trivial bundle with contractible fiber. -/
theorem LocallyProd.bijective (h : LocallyProd u Z) (s : R →+* ℂ)
    (ha : ContractibleSpace (Z.space.pt s)) (M : Type) [AddCommGroup M] :
    Bijective (Sing.bPull (u.pt s).hom.continuous M) := by
  refine Sing.pull_qi_of_local (u.hom.continuous_app s) M (fun y => ?_)
  obtain ⟨U,hy,o,k⟩ := h.exists_homeo s y
  refine ⟨U,hy,o,fun V hV _ => ?_⟩
  obtain ⟨e,he⟩ := k V hV
  exact iso_of_homeo (u.hom.continuous_app s) V e he M

theorem LocallyProd.bijective_affine {I : Type} [Finite I] (h : LocallyProd u (affine R I))
    (s : R →+* ℂ) (M : Type) [AddCommGroup M] :
    Bijective (Sing.bPull (u.pt s).hom.continuous M) :=
  h.bijective s (contractible_affine s I) M

end QP
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
