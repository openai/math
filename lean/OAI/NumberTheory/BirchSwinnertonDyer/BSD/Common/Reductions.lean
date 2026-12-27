module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ModTower
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.UCT
public import OAI.NumberTheory.BirchSwinnertonDyer.ProIso

/-!
# Pro-UCT

Given a complex and its reductions, the reduced cohomology tower maps to
cohomology of the reductions. This map is a pro-isomorphism provided
cohomology in the next degree is finitely generated.

See `UCT` for the single-precision result with naturality. Here we extract
the pro consequence for a tower given as a functor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Opposite _root_.HomologicalComplex HomologicalComplex

universe u v
variable {p : Nat.Primes}

/-- A tower of reductions under a complex. -/
structure Reductions (A : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ)
    (U : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ) where
  red (n : ℕ) : A ⟶ U.obj (op n)
  isRed (n : ℕ) : IsReduction n (red n)
  comm {m n : ℕ} (i : op m ⟶ op n) : red m ≫ U.map i = red n

namespace Reductions

variable {A : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  {U : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  (r : Reductions A U) (i : ℤ)

/-- Comparison on towers. -/
def compare :
    (modPowTower p).obj (A.homology i) ⟶ U ⋙ homologyFunctor _ _ i where
  app n := ModuleCat.ofHom ((r.isRed n.unop).incl i)
  naturality _ _ a := ModuleCat.hom_ext (LinearMap.ext
    ((r.isRed _).incl_desc i (r.isRed _) (leOfHom a.unop) _ (r.comm a)))


@[reassoc (attr := simp)]
lemma π_compare (n : ℕ) :
    modPowTower.π (A.homology i) n ≫ (r.compare i).app (op n) =
      homologyMap (r.red n) i :=
  ModuleCat.hom_ext (LinearMap.ext ((r.isRed n).incl_mk i))

instance (n) : Mono ((r.compare i).app n) :=
  (ModuleCat.mono_iff_injective _).mpr ((r.isRed n.unop).incl_injective i)

private lemma factors {R : Type*} [Ring R] {X Y Z : ModuleCat.{u} R}
    (f : X ⟶ Z) [Mono f] (g : Y ⟶ Z) (h : Set.range g ⊆ Set.range f) :
    ∃ a : Y ⟶ X, a ≫ f = g := by
  let t := g.hom.codRestrict f.hom.range (fun x ↦ h ⟨x, rfl⟩)
  let e := LinearEquiv.ofInjective f.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)
  refine ⟨ModuleCat.ofHom (e.symm.toLinearMap.comp t), ?_⟩
  exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
    congrArg Subtype.val (e.apply_symm_apply (t x)))

/-- Cohomology pro-comparison is an isomorphism.
The hypothesis is to bound torsion uniformly in precision. -/
lemma proIso [Module.Finite ℤ_[p] (A.homology (i+1))] :
    (r.compare i).IsProIso := by
  rintro ⟨m⟩
  let n := m + alog p (Submodule.torsion ℤ_[p] (A.homology (i+1)))
  let a : op n ⟶ op m := (homOfLE (Nat.le_add_right ..)).op
  have e := (r.isRed n).range_desc i (r.isRed m) _ (r.comm a) le_rfl
  obtain ⟨v,hv⟩ := factors ((r.compare i).app (op m))
    ((U ⋙ homologyFunctor _ _ i).map a) e.subset
  refine ⟨op n, a, v, ?_, hv⟩
  rw [← cancel_mono ((r.compare i).app (op m)), Category.assoc, hv, (r.compare i).naturality]

section
variable {A' : CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  {U' : ℕᵒᵖ ⥤ CochainComplex (ModuleCat.{u} ℤ_[p]) ℤ}
  (r' : Reductions A' U')

lemma comm_compare_app (j : ℤ) (n : ℕ)
    (a : A.homology i ⟶ A'.homology j)
    (b : (U.obj (op n)).homology i ⟶ (U'.obj (op n)).homology j)
    (h : homologyMap (r.red n) i ≫ b = a ≫ homologyMap (r'.red n) j) :
    (r.compare i).app (op n) ≫ b =
      ((modPowTower p).map a).app (op n) ≫ (r'.compare j).app (op n) := by
  erw [← cancel_epi (modPowTower.π _ n),
    π_compare_assoc, modPowTower.π_map_assoc, π_compare]
  exact h

lemma naturality (a : A ⟶ A') (b : U ⟶ U')
    (h : ∀ n, r.red n ≫ b.app (op n) = a ≫ r'.red n) :
    r.compare i ≫ Functor.whiskerRight b (homologyFunctor _ _ i) =
      (modPowTower p).map (homologyMap a i) ≫ r'.compare i :=
  NatTrans.ext (funext fun n ↦
    r.comm_compare_app i r' i n.unop _ _ (homologyMap_square (h n.unop) i))

end

end Reductions
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
