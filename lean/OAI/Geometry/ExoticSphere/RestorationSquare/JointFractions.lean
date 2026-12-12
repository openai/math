import OAI.Geometry.ExoticSphere.RestorationSquare.Denominators
import OAI.Geometry.ExoticSphere.RestorationSquare.TransportOfBases

/-!
Localizing a family of commuting denominators gives a calculus of fractions. Iterated localizations
factor through the joint localization.
-/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
open Function OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

variable {d : Set (Morita.AlgebraCohomology A)}

structure Localizes (f : Morita.AlgebraMorphismClass A B) (d : Set (Morita.AlgebraCohomology A)) :
    Prop where
  denominators : Denominators d
  unit (x) : x ∈ d → IsUnit (f.algebraMap x)
  kernelCriterion (x) : f.algebraMap x = 0 → ∃ a ∈ Submonoid.closure d, a*x = 0
  fractions (y) : ∃ a ∈ Submonoid.closure d, ∃ x, f.algebraMap a * y = f.algebraMap x

lemma localizes_iff {F : Morita.AlgebraMorphism A B} :
    Localizes F.algebraClass d ↔ Morita.IsLocalization (Morita.generatedFamilies d) F := by
  constructor
  · intro m
    refine localization m.denominators.ore (inverts_generatedFamilies m.unit) ?_ ?_
    · rintro ⟨⟩ ⟨⟩ x h
      obtain ⟨a, ha, e⟩ := m.kernelCriterion x h
      exact ⟨fun _ => a, ha, e⟩

    · rintro ⟨⟩ ⟨⟩ y
      obtain ⟨a, ha, x, e⟩ := m.fractions y
      exact ⟨fun _ => a, ha, x, e⟩
  · intro l
    refine ⟨denominators_of_ore l.ore, ?_, ?_, ?_⟩
    · intro x hx
      exact l.inverts (fun _ => x) (Submonoid.subset_closure hx) ()
    · intro x e
      obtain ⟨s, hs, a⟩ := (l.post () ()).kernel_torsion _ e
      exact ⟨s (), hs, a⟩
    · intro y
      obtain ⟨s, hs, x, e⟩ := (l.post () ()).clearsDenominators y
      exact ⟨s (), hs, x, e⟩

lemma Localizes.loc {f : Morita.AlgebraMorphismClass A B} (l : Localizes f d) :
    Morita.IsLocalization (Morita.generatedFamilies d) f.representative :=
  localizes_iff.mp (by rwa [ofMorphism_representative])

lemma Localizes.unit_closure {f : Morita.AlgebraMorphismClass A B} (l : Localizes f d)
    (a : Morita.AlgebraCohomology A) (ha : a ∈ Submonoid.closure d) :
    IsUnit (f.algebraMap a) := by
  induction ha using Submonoid.closure_induction with
  | mem _ h => exact l.unit _ h
  | one => rw [map_one]; exact isUnit_one
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul b

lemma localizes_pool (p : Morita.LocalizationAt d) : Localizes p.map.algebraClass d :=
  localizes_iff.mpr p.isLocalization

lemma localizes_stay (c : Denominators d) (u : ∀ a ∈ d, IsUnit a) : Localizes (id A) d where
  denominators := c
  unit a h := (u a h).map _
  kernelCriterion x h := ⟨1, one_mem _, by simpa only [id_algebraMap, one_mul] using h⟩
  fractions y := ⟨1, one_mem _, y, by rw [map_one, one_mul, id_algebraMap]⟩

section Across
open Transport
variable {S : Morita.AlgebraMorphism A B} {U : Morita.AlgebraMorphism A C}
  {V : Morita.AlgebraMorphism B D} {T : Morita.AlgebraMorphism C D}
variable {r : Morita.RightAdjoint S} {q : Morita.RightAdjoint T}

private lemma column_left (U : Morita.AlgebraMorphism A C) (a : A.cohomHom () ())
    (x : C.cohomHom () ()) :
    U.column () () (U.mapCohomology a ⋄ x) = a ▷ U.column () () x := by
  change U.mark () ◁ (U.mapCohomology a ⋄ x) = a ▷ (U.mark () ◁ x)
  rw [←Morita.rightAction_assoc, U.lift_mark, Morita.actions_commute]

private lemma transported_action (e : PointedIso U r q V) (x : C.cohomHom () ()) :
    transportClass e (T.mapCohomology x) = r.generator () ⋈ U.column () () x := by
  rw [←Morita.id_cohomComp (T.mapCohomology x), transportClass_right, transportClass_one,
      Morita.barPairing_rightAction]
  rfl

private lemma killed_by_denominator (e : PointedIso U r q V)
    (cov : Morita.BimoduleFractions (Morita.generatedFamilies d) S)
    (x : C.cohomHom () ()) (zero : T.mapCohomology x = 0) :
    ∃ a ∈ Submonoid.closure d, U.mapCohomology a.val ⋄ x = 0 := by
  have hx : r.generator () ⋈ U.column () () x = 0 := by
    rw [←transported_action e, zero, map_zero]
  obtain ⟨s, hs, k⟩ := (cov.left U.bimodule r () ()).kernel_torsion _ hx
  refine ⟨s (), hs, ?_⟩
  have inj : Injective (U.column () ()) := (U.universal _ _).injective
  apply inj
  rw [column_left, map_zero]
  exact k

private lemma exists_fraction (e : PointedIso U r q V) (cov : Morita.BimoduleFractions
      (Morita.generatedFamilies d) S)
    (y : D.cohomHom () ()) :
    ∃ a ∈ Submonoid.closure d, ∃ x, V.mapCohomology (S.mapCohomology a.val) ⋄ y =
      T.mapCohomology x := by
  obtain ⟨s, hs, m, h⟩ := (cov.left U.bimodule r () ()).clearsDenominators (transportClass e y)
  have sur : Surjective (U.column () ()) := (U.universal _ _).surjective
  obtain ⟨x, rfl⟩ := sur m
  refine ⟨s (), hs, x, (bij e).injective ?_⟩
  rw [transportClass_left, transported_action]
  exact h

end Across

lemma map_closure (u : Morita.AlgebraMorphismClass A C) (a : Morita.AlgebraCohomology A)
    (ha : a ∈ Submonoid.closure d) :
    u.algebraMap a ∈ Submonoid.closure (u.algebraMap '' d) := by
  induction ha using Submonoid.closure_induction with
  | mem _ h => exact Submonoid.subset_closure (Set.mem_image_of_mem _ h)
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ x y => rw [map_mul]; exact mul_mem x y

lemma Localizes.across {s : Morita.AlgebraMorphismClass A B} {u : Morita.AlgebraMorphismClass A C}
    {v : Morita.AlgebraMorphismClass B D} {t : Morita.AlgebraMorphismClass C D}
    (fr : Morita.FractionCalculus) (l : Localizes s d) (p : BeckChevalley s u v t)
    (c : Denominators (u.algebraMap '' d)) : Localizes t (u.algebraMap '' d) := by
  have w x : t.algebraMap (u.algebraMap x) = v.algebraMap (s.algebraMap x) := by
    rw [←comp_algebraMap, ←comp_algebraMap, p.comm]
  induction s using ind with | ofAlgebraClass S =>
  induction u using ind with | ofAlgebraClass U =>
  induction v using ind with | ofAlgebraClass V =>
  induction t using ind with | ofAlgebraClass T =>
  obtain ⟨_, _, _, _, ⟨e⟩⟩ := (beckChevalley_iff.mp p).vertical
  have cov := fr.bimoduleFractions (localizes_iff.mp l)
  refine ⟨c, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [w]
    exact (l.unit x hx).map _
  · intro x hx
    obtain ⟨a, ha, r⟩ := killed_by_denominator e cov x hx
    exact ⟨_, map_closure U.algebraClass a ha, r⟩
  · intro y
    obtain ⟨a, ha, x, r⟩ := exists_fraction e cov y
    exact ⟨_, map_closure U.algebraClass a ha, x, by rw [w]; exact r⟩

end RestorationSquare

end

end OAI.Geometry.ExoticSphere

/-! ## Sequences of localizations -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions
  OAI.CategoryTheory.BigradedDG.Morita.CentralFractions

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp

structure LocalizationStep where
  fractions : Morita.FractionCalculus
  baseChange : Morita.LocalizationBaseChange

variable {X Y : Set (Morita.AlgebraCohomology A)} {Z : Set (Morita.AlgebraCohomology B)}

namespace Localizes

lemma clear {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X)
    {x : Morita.AlgebraCohomology A} (hx : AdLocallyNilpotent x) (h : ∀ d ∈ X, Commute x d) :
    AdLocallyNilpotent (f.algebraMap x) := by
  intro y
  obtain ⟨d, hd, z, hz⟩ := m.fractions y
  have c := (commute_closure h d hd).map f.algebraMap

  have recu (n : ℕ) :
      f.algebraMap d * ((ad (f.algebraMap x)) ^ n) y = f.algebraMap ((ad x ^ n) z) := by
    induction n with
    | zero => simpa only [pow_zero,Module.End.one_apply] using hz
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ad_apply, pow_succ', Module.End.mul_apply, ad_apply,
        mul_sub, ←mul_assoc, ← mul_assoc, ih, ← c.eq, mul_assoc, ih, map_sub, map_mul, map_mul]
  obtain ⟨n, hn⟩ := hx z
  exact ⟨n, (m.unit_closure d hd).mul_left_cancel (by rw [recu, hn, map_zero, mul_zero])⟩

lemma adNilpotentDiagonal {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X)
    {x : Morita.AlgebraCohomology A} (hx : AdNilpotentDiagonal x) (h : ∀ d ∈ X, Commute x d) :
    AdNilpotentDiagonal (f.algebraMap x) :=
  ⟨hx.1.map f, adLocallyNilpotent_iff.mp (m.clear hx.adLocallyNilpotent h)⟩

lemma push {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X) (cy : Denominators Y)
    (h : ∀ x ∈ Y, ∀ d ∈ X, Commute x d) :
    Denominators (f.algebraMap '' Y) :=
  cy.map f (fun x hx => m.adNilpotentDiagonal (cy.adLocallyNilpotent x hx) (h x hx))

variable (t : LocalizationStep)

include t

lemma beckChevalley {s : Morita.AlgebraMorphismClass A B} {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B D}
    (m : Localizes f X) (n : Localizes g Z)
    {k : Morita.AlgebraMorphismClass C D} (e : s.algebraMap '' X = Z) (w : s ≫ₜ g = f ≫ₜ k) :
    BeckChevalley s f g k := by
  subst Z

  induction s using ind
  induction f using ind
  induction g using ind
  induction k using ind
  exact beckChevalley_iff.mpr
    (t.baseChange _ X _ _ _ (localizes_iff.mp m) (localizes_iff.mp n) (ofMorphism_eq.mp w))

open OAI.CategoryTheory.DG.DerivedBimodule in
lemma adjointRetraction {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X) :
    AdjointRetraction f := by
  have cy := m.push m.denominators (fun x hx d hd => m.denominators.comm x d hx hd)
  have n := localizes_stay cy (by rintro _ ⟨d, hd, rfl⟩; exact m.unit d hd)
  have e := (m.beckChevalley t (s := f) (k := id B) n rfl rfl).leftBC
  rwa [adjointClass_stay, forwardClass_stay, MarkedClass.compose_unit] at e

lemma descend {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X)
    (g : Morita.AlgebraMorphismClass A C)
    (u : ∀ d ∈ X, IsUnit (g.algebraMap d)) :
    ∃ k, f ≫ₜ k = g := by
  induction f using ind with | ofAlgebraClass F =>
  induction g using ind with | ofAlgebraClass G =>
  let j := t.fractions.extendAlong (localizes_iff.mp m) G (inverts_generatedFamilies u)
  exact ⟨j.lift.algebraClass, ofMorphism_eq.mpr ⟨j.commutes⟩⟩

lemma link {f : Morita.AlgebraMorphismClass A C} {g : Morita.AlgebraMorphismClass B D}
    (m : Localizes f X) (n : Localizes g Z)
    (s : Morita.AlgebraMorphismClass A B) (e : s.algebraMap '' X = Z) :
    ∃ k, BeckChevalley s f g k := by
  subst Z

  obtain ⟨k, h⟩ := m.descend t (s ≫ₜ g) (by
    intro d hd
    rw [comp_algebraMap]
    exact n.unit _ ⟨d, hd, rfl⟩)
  exact ⟨_, m.beckChevalley t n rfl h.symm⟩

lemma exists_loc (cy : Denominators X) :
    ∃ (B : Morita.DGAlgebra) (f : Morita.AlgebraMorphismClass A B), Localizes f X :=
  ⟨_, _, localizes_pool (t.fractions.localize _ cy.ore)⟩

omit t in
lemma post_iso {f : Morita.AlgebraMorphismClass A B} (m : Localizes f X)
    {g : Morita.AlgebraMorphismClass B C} (i : g.IsIso) :
    Localizes (f ≫ₜ g) X where
  denominators := m.denominators
  unit d hd := by
    rw [comp_algebraMap]
    exact (m.unit d hd).map _
  kernelCriterion x h := m.kernelCriterion _ (i.algebraMap_bijective.1 (by rw [←comp_algebraMap, h, map_zero]))
  fractions y := by
    obtain ⟨z, rfl⟩ := i.algebraMap_bijective.2 y
    obtain ⟨d, hd, x, e⟩ := m.fractions z
    exact ⟨d, hd, x, by rw [comp_algebraMap, comp_algebraMap, ←map_mul, e]⟩

lemma recognize {f : Morita.AlgebraMorphismClass A B}
    (cy : Denominators X) (u : ∀ d ∈ X, IsUnit (f.algebraMap d))
    (epi : ∀ {C : Morita.DGAlgebra} {g h : Morita.AlgebraMorphismClass B C}, f ≫ₜ g = f ≫ₜ h → g =
        h)
    (univ : ∀ {C : Morita.DGAlgebra} (g : Morita.AlgebraMorphismClass A C),
      (∀ d ∈ X, IsUnit (g.algebraMap d)) → ∃ k, f ≫ₜ k = g) :
    Localizes f X := by

  obtain ⟨L, l, m⟩ := exists_loc t cy
  obtain ⟨a, p⟩ := univ l m.unit
  obtain ⟨b, q⟩ := m.descend t f u
  have i : b.IsIso :=
    (isIso_iff _).mpr ⟨a, (m.adjointRetraction t).epi (by rw [←assoc, q, p, comp_id]),
      epi (by rw [←assoc,p,q,comp_id])⟩
  rw [← q]
  exact m.post_iso i

lemma shorten {f : Morita.AlgebraMorphismClass A B} {g : Morita.AlgebraMorphismClass B C}
    (m : Localizes f X)
    (n : Localizes (f ≫ₜ g) (X ∪ Y)) :
    Localizes g (f.algebraMap '' Y) := by
  apply recognize t
  · exact m.push (n.denominators.mono (fun _ => Or.inr))
      (fun x hx d hd => n.denominators.comm _ _ (.inr hx) (.inl hd))
  · rintro _ ⟨y, hy, rfl⟩
    rw [←comp_algebraMap]
    exact n.unit y (.inr hy)
  · intro D k k' e
    exact (n.adjointRetraction t).epi (by rw [assoc, assoc, e])
  · intro D k u
    obtain ⟨a, h⟩ := n.descend t (f ≫ₜ k) (by
      intro d hd
      rw [comp_algebraMap]
      rcases hd with w | w
      · exact (m.unit d w).map _
      · exact u _ ⟨d, w, rfl⟩)
    exact ⟨a, (m.adjointRetraction t).epi (by rw [←assoc, h])⟩

lemma seq {f : Morita.AlgebraMorphismClass A B} {g : Morita.AlgebraMorphismClass B C}
    (m : Localizes f X)
    (cy : Denominators (X ∪ Y)) (n : Localizes g (f.algebraMap '' Y)) :
    Localizes (f ≫ₜ g) (X ∪ Y) := by

  apply recognize t cy
  · intro d hd
    rw [comp_algebraMap]
    rcases hd with w | w
    · exact (m.unit d w).map _
    · exact n.unit _ ⟨d, w, rfl⟩
  · intro D k k' e
    rw [assoc, assoc] at e
    exact (n.adjointRetraction t).epi ((m.adjointRetraction t).epi e)
  · intro D k u
    obtain ⟨a, p⟩ := m.descend t k (fun d hd => u d (.inl hd))
    obtain ⟨b, q⟩ := n.descend t a (by
      rintro _ ⟨d, hd, rfl⟩
      rw [←comp_algebraMap, p]
      exact u d (.inr hd))
    exact ⟨b, by rw [assoc, q, p]⟩

lemma seq_of_subset {f : Morita.AlgebraMorphismClass A B} {g : Morita.AlgebraMorphismClass B C}
    (m : Localizes f X)
    (cy : Denominators Y) (sub : X ⊆ Y) (n : Localizes g (f.algebraMap '' Y)) :
    Localizes (f ≫ₜ g) Y := by
  have w := Set.union_eq_self_of_subset_left sub
  rw [←w]
  exact m.seq t (by rwa [w]) n

/-- Factor a total localization through a first stage. -/
lemma factor {f : Morita.AlgebraMorphismClass A B} {g : Morita.AlgebraMorphismClass A C}
    (m : Localizes f X) (n : Localizes g (X ∪ Y)) :
    ∃ k, f ≫ₜ k = g ∧ Localizes k (f.algebraMap '' Y) := by
  obtain ⟨k, rfl⟩ := m.descend t g (fun d hd => n.unit d (.inl hd))
  exact ⟨_, rfl, m.shorten t n⟩

end Localizes
end RestorationSquare

end

end OAI.Geometry.ExoticSphere
