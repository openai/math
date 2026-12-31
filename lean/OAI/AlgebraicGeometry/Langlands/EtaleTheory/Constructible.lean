module

public import OAI.NumberTheory.Langlands.AG.NoetherianDefs
public import OAI.NumberTheory.Langlands.AG.SpaceScheme
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Lisse

/-!
# Constructibility by Noetherian probes

Test a property after pullback to nonempty open subspaces of arbitrary
integral Noetherian affine spaces over the base. Thus the property is
available after finite stratification on Noetherian schemes. We always
include stability under further pullback in the test.

With the property of finite local constancy this defines constructibility,
in the sense of **Noetherian test spaces**; on Noetherian schemes and the
étale site this will have the usual meaning. We do not claim an equivalence
with other notions on non-Noetherian schemes.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

set_option autoImplicit false
open CategoryTheory NumberTheory.Langlands.AG Space

variable {X Y : Spc}

abbrev PullPredicate (X : Spc) := ∀ ⦃Y : Spc⦄, (Y ⟶ X) → Prop

/-- After any pull to an integral Noetherian affine the property holds,
universally, over a nonempty open. -/
def Stratified (P : PullPredicate X) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} ℤ⦄ [IsDomain A] [IsNoetherianRing A] (u : Spec A ⟶ X),
    ∃ B : CommAlgCat.{0} ℤ, IsDomain B ∧ IsNoetherianRing B ∧
    ∃ v : Spec B ⟶ Spec A, OpenImm v ∧ ∀ ⦃W⦄ (w : W ⟶ Spec B), P (w ≫ v ≫ u)

namespace Stratified

variable {P Q : PullPredicate X}

theorem of_forall (h : ∀ ⦃U⦄ (u : U ⟶ X), P u) : Stratified P :=
  fun A i j _ => ⟨A,i,j,𝟙 _,OpenImm.of_isIso _,fun _ _ => h _⟩

theorem pull (h : Stratified P) (u : Y ⟶ X) :
    Stratified (fun _ v => P (v ≫ u)) :=
  fun _ _ _ v => h (v ≫ u)

theorem mono (h : Stratified P) (k : ∀ ⦃U⦄ ⦃u : U ⟶ X⦄, P u → Q u) :
    Stratified Q := by
  intro A _ _ u
  obtain ⟨_,i,j,v,hv,e⟩ := h u
  exact ⟨_,i,j,v,hv,fun _ w => k (e w)⟩

theorem and (h : Stratified P) (k : Stratified Q) :
    Stratified (fun _ u => P u ∧ Q u) := by
  intro A _ _ u
  obtain ⟨_,_,_,v,hv,e⟩ := h u
  obtain ⟨_,i,j,w,hw,t⟩ := k (v ≫ u)
  exact ⟨_,i,j,_,hw.comp hv,fun _ a => ⟨e (a ≫ w), t a⟩⟩

theorem all_finite {I : Type*} [Finite I] {P : I → PullPredicate X}
    (h : ∀ i, Stratified (P i)) :
    Stratified (fun _ u => ∀ i, P i u) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ t : Finset I, Stratified (fun _ u => ∀ i ∈ t, P i u) from
    (this Finset.univ).mono (fun _ _ e i => e i (Finset.mem_univ _))
  intro t
  induction t using Finset.induction_on with
  | empty => exact of_forall (by simp)
  | @insert i _ _ ih =>
    refine ((h i).and ih).mono (fun _ _ e j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hj
    exacts [e.1,e.2 j hj]

end Stratified

variable {S : Site}

namespace Sh

/-- Constructible on Noetherian tests. -/
def Constructible (F : Sh S X) : Prop :=
  Stratified (fun _ u => (F.pull u).FinLisse)

variable {F : Sh S X}

theorem FinLisse.constructible (h : F.FinLisse) : F.Constructible :=
  Stratified.of_forall (fun _ u => h.pull u)

theorem Constructible.stratified (h : F.Constructible) :
    Stratified (fun _ u => (F.pull u).FinLisse) := h

theorem Constructible.pull (h : F.Constructible) (u : Y ⟶ X) :
    (F.pull u).Constructible :=
  h.stratified.pull u

theorem constructible_iff :
    F.Constructible ↔ ∀ ⦃A : CommAlgCat.{0} ℤ⦄ [IsDomain A] [IsNoetherianRing A]
      (u : Spec A ⟶ X), ∃ B : CommAlgCat.{0} ℤ, IsDomain B ∧ IsNoetherianRing B ∧
        ∃ v : Spec B ⟶ Spec A, OpenImm v ∧ (F.pull (v ≫ u)).FinLisse := by
  constructor
  · intro h A _ _ u
    obtain ⟨_,i,j,v,hv,e⟩ := h u
    exact ⟨_,i,j,v,hv,e (𝟙 _)⟩
  · intro h A _ _ u
    obtain ⟨_,i,j,v,hv,e⟩ := h u
    exact ⟨_,i,j,v,hv,fun _ w => e.pull w⟩

end Sh

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
