module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.SES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.piComplex.PiHomology
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber.LES
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Prism
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Early
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Exact sequences for compact cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
open _root_.CategoryTheory CategoryTheory _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

variable {K : Type} [Field K] [NumberField K] [Places K]
    {S : Finset Nat.Primes} (r : Ref K)

lemma Ref.loc_injective (v : Place K) : Function.Injective (r.loc v) :=
  r.loc_injective_of_canon v v.loc_injective

namespace CRep
variable {R : Type} [CommRing R] {M N P : CRep R (GalS K S)}

/-! ## The ambient model computes the ordinary one -/

lemma quasiIso_ambientLocalRes : QuasiIso (M.ambientLocalRes r) :=
  piComplex.map_quasiIso _ (fun v => ambientRes_quasiIso _ _ (r.loc_injective v))

lemma quasiIso_ambientCompactRes : QuasiIso (M.ambientCompactRes r) := by
  have := quasiIso_ambientLocalRes (M := M) r
  exact mappingFiber.quasiIso_map ..


/-! ## Exact sequences for coefficients -/

namespace StrictSES
variable {f : M ⟶ N} {g : N ⟶ P} (e : StrictSES f g)
include e

lemma loc (v : Place K) : StrictSES (f.loc r v) (g.loc r v) := e.res _

lemma localCochains : IsSES (f.localCochains r) (g.localCochains r) :=
  piComplex.map_isSES _ _ (fun v => (e.loc r v).cochains)

lemma compact : IsSES (f.compact r) (g.compact r) :=
  mappingFiber.isSES_map e.cochains (e.localCochains r)

lemma ambientLocal : IsSES (f.ambientLocal r) (g.ambientLocal r) :=
  piComplex.map_isSES _ _ (fun v => (e.loc r v).ambient _ (r.loc_injective v))

lemma ambientCompact : IsSES (f.ambientCompact r) (g.ambientCompact r) :=
  mappingFiber.isSES_map e.homogeneous (e.ambientLocal r)

abbrev δc (i : ℤ) : P.Hc r i ⟶ M.Hc r (i+1) :=
  (e.compact r).δ i

lemma exactc₁ (i : ℤ) : ExactPair (e.δc r i) (f.Hc r (i+1)) :=
  (e.compact r).exact₁ i

lemma exactc₂ (i : ℤ) : ExactPair (f.Hc r i) (g.Hc r i) :=
  (e.compact r).exact₂ i

lemma exactc₃ (i : ℤ) : ExactPair (g.Hc r i) (e.δc r i) :=
  (e.compact r).exact₃ i

end StrictSES

namespace Hom

lemma compact_id : compact (𝟙 M) r = 𝟙 _ := (compactFunctor R S r).map_id _

lemma compact_comp (f : M ⟶ N) (g : N ⟶ P) :
    compact (f ≫ g) r = f.compact r ≫ g.compact r :=
  (compactFunctor R S r).map_comp f g

lemma compact_zero : compact (0 : M ⟶ N) r = 0 :=
  (compactFunctor R S r).map_zero _ _

lemma compact_add (f g : M ⟶ N) :
    compact (f + g) r = f.compact r + g.compact r :=
  (compactFunctor R S r).map_add

lemma compact_smul (f : M ⟶ N) (a : R) :
    compact (a • f) r = a • f.compact r :=
  (compactFunctor R S r).map_smul a f

lemma Hc_comp (f : M ⟶ N) (g : N ⟶ P) (i : ℤ) :
    Hom.Hc (f ≫ g) r i = f.Hc r i ≫ g.Hc r i := by
  rw [Hom.Hc, compact_comp, homologyMap_comp]

lemma Hc_id (i : ℤ) : Hom.Hc (𝟙 M) r i = 𝟙 _ := by
  rw [Hom.Hc, compact_id, homologyMap_id]

lemma Hc_zero (i : ℤ) : Hom.Hc (0 : M ⟶ N) r i = 0 := by
  rw [Hom.Hc, compact_zero, homologyMap_zero]

lemma Hc_add (f g : M ⟶ N) (i : ℤ) :
    Hom.Hc (f + g) r i = f.Hc r i + g.Hc r i := by
  rw [Hom.Hc, compact_add, homologyMap_add]

lemma Hc_smul (f : M ⟶ N) (a : R) (i : ℤ) :
    Hom.Hc (a • f) r i = a • f.Hc r i := by
  rw [Hom.Hc, compact_smul, homologyMap_smul]

end Hom

lemma StrictSES.δc_naturality {M' N' P' : CRep R (GalS K S)}
    {f : M ⟶ N} {g : N ⟶ P} {f' : M' ⟶ N'} {g' : N' ⟶ P'}
    (e : StrictSES f g) (e' : StrictSES f' g')
    (a : M ⟶ M') (b : N ⟶ N') (c : P ⟶ P')
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (i : ℤ) :
    c.Hc r i ≫ e'.δc r i = e.δc r i ≫ a.Hc r (i+1) :=
  (e.compact r).δ_natural (e'.compact r) (a.compact r) (b.compact r) (c.compact r)
    (by rw [← Hom.compact_comp, ← Hom.compact_comp, hf])
    (by rw [← Hom.compact_comp, ← Hom.compact_comp, hg]) i

/-! ## The long exact localization sequence -/

section
variable (M : CRep R (GalS K S)) (r : Ref K)

abbrev localH (i : ℤ) := (M.localCochains r).homology i

/-- Cohomology of the product of local cochains, as a product. -/
def localHEquiv (i : ℤ) :
    M.localH r i ≃ₗ[R] (∀ v : SPlace K S, (M.loc r v).H i) :=
  piComplex.homologyEquiv _ i

abbrev locH (i : ℤ) : M.H i ⟶ M.localH r i :=
  homologyMap (M.locMap r) i

abbrev locAtH (v : Place K) (i : ℤ) : M.H i ⟶ (M.loc r v).H i :=
  M.restH _ i

abbrev fromCompact (i : ℤ) : M.Hc r i ⟶ M.H i :=
  homologyMap (mappingFiber.π (M.locMap r)) i

abbrev toCompact (i : ℤ) : M.localH r i ⟶ M.Hc r (i+1) :=
  mappingFiber.δ (M.locMap r) i

lemma loc_exact₁ (i : ℤ) : ExactPair (M.toCompact r i) (M.fromCompact r (i+1)) :=
  mappingFiber.exact₁ ..

lemma loc_exact₂ (i : ℤ) : ExactPair (M.fromCompact r i) (M.locH r i) :=
  mappingFiber.exact₂ ..

lemma loc_exact₃ (i : ℤ) : ExactPair (M.locH r i) (M.toCompact r i) :=
  mappingFiber.exact₃ ..

abbrev localIncl (v : SPlace K S) (i : ℤ) :
    (M.loc r v).H i ⟶ M.localH r i :=
  homologyMap (piComplex.ι (fun w : SPlace K S => (M.loc r w).cochains) v) i

abbrev localProj (v : SPlace K S) (i : ℤ) :
    M.localH r i ⟶ (M.loc r v).H i :=
  homologyMap (piComplex.π _ v) i

abbrev toCompactAt (v : SPlace K S) (i : ℤ) :
    (M.loc r v).H i ⟶ M.Hc r (i+1) :=
  M.localIncl r v i ≫ M.toCompact r i

lemma localIncl_proj (v : SPlace K S) (i : ℤ) :
    M.localIncl r v i ≫ M.localProj r v i = 𝟙 _ := by
  rw [localIncl, localProj, ← homologyMap_comp, piComplex.ι_π, homologyMap_id]

lemma localIncl_proj_ne {v w : SPlace K S} (h : v ≠ w) (i : ℤ) :
    M.localIncl r v i ≫ M.localProj r w i = 0 := by
  rw [localIncl, localProj, ← homologyMap_comp, piComplex.ι_π_ne _ h, homologyMap_zero]

lemma locH_proj (v : SPlace K S) (i : ℤ) :
    M.locH r i ≫ M.localProj r v i = M.locAtH r v i := by
  rw [locH, localProj, ← homologyMap_comp, locMap, piComplex.lift_π]

lemma localHEquiv_apply (i : ℤ) (x : M.localH r i) (v : SPlace K S) :
    M.localHEquiv r i x v = M.localProj r v i x := rfl

lemma localHEquiv_locH (i : ℤ) (x : M.H i) (v : SPlace K S) :
    M.localHEquiv r i (M.locH r i x) v = M.locAtH r v i x :=
  ConcreteCategory.congr_hom (M.locH_proj r v i) x

lemma localH_ext {i : ℤ} {x y : M.localH r i}
    (h : ∀ v, M.localProj r v i x = M.localProj r v i y) : x = y :=
  (M.localHEquiv r i).injective (funext h)

variable [Fintype (SPlace K S)]

lemma sum_localIncl (i : ℤ) (x : M.localH r i) :
    ∑ v, M.localIncl r v i (M.localProj r v i x) = x := by
  apply M.localH_ext r
  intro v
  rw [map_sum, Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
  · exact ConcreteCategory.congr_hom (M.localIncl_proj r v i) _
  · intro w _ h
    exact ConcreteCategory.congr_hom (M.localIncl_proj_ne r h i) _

lemma sum_toCompactAt (i : ℤ) (x : M.localH r i) :
    ∑ v, M.toCompactAt r v i (M.localProj r v i x) = M.toCompact r i x := by
  change ∑ v, M.toCompact r i (M.localIncl r v i _) = _
  rw [← map_sum, sum_localIncl]

end

abbrev Hom.localH (f : M ⟶ N) (r : Ref K) (i : ℤ) :
    M.localH r i ⟶ N.localH r i :=
  homologyMap (f.localCochains r) i

lemma locH_naturality (f : M ⟶ N) (i : ℤ) :
    f.H i ≫ N.locH r i = M.locH r i ≫ f.localH r i :=
  homologyMap_square (locMap_naturality r f) i

lemma fromCompact_naturality (f : M ⟶ N) (i : ℤ) :
    f.Hc r i ≫ N.fromCompact r i = M.fromCompact r i ≫ f.H i :=
  mappingFiber.π_natural ..

lemma toCompact_naturality (f : M ⟶ N) (i : ℤ) :
    f.localH r i ≫ N.toCompact r i = M.toCompact r i ≫ f.Hc r (i+1) :=
  mappingFiber.δ_natural ..

lemma localIncl_naturality (f : M ⟶ N) (v : SPlace K S) (i : ℤ) :
    M.localIncl r v i ≫ f.localH r i = (f.loc r v).H i ≫ N.localIncl r v i :=
  homologyMap_square (piComplex.ι_map _ _) i

lemma localProj_naturality (f : M ⟶ N) (v : SPlace K S) (i : ℤ) :
    f.localH r i ≫ N.localProj r v i = M.localProj r v i ≫ (f.loc r v).H i :=
  homologyMap_square (piComplex.map_π _ _) i

lemma toCompactAt_naturality (f : M ⟶ N) (v : SPlace K S) (i : ℤ) :
    (f.loc r v).H i ≫ N.toCompactAt r v i = M.toCompactAt r v i ≫ f.Hc r (i+1) := by
  rw [toCompactAt, toCompactAt, ← Category.assoc, ← localIncl_naturality, Category.assoc,
    toCompact_naturality, Category.assoc]

end CRep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
