module
import Mathlib.Data.Finsupp.Encodable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.LandCore

/-!
Countability lemmas and lifting to lands.
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open AlgebraicGeometry CategoryTheory

namespace BSD.Moon

open Land

variable {P X Y Z : Land}

theorem countable_of_finiteType {R S : Type*} [CommRing R] [Countable R] [CommRing S]
    (g : R →+* S) (hg : g.FiniteType) : Countable S := by
  let := g.toAlgebra
  have h : Algebra.FiniteType R S := hg
  obtain ⟨n,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  have : Countable (MvPolynomial (Fin n) R) :=
    AddMonoidAlgebra.coeff_injective.countable
  exact hπ.countable

theorem Modest.of_lft {X Y : Scheme.{0}} (h : Modest Y) (f : X ⟶ Y)
    [LocallyOfFiniteType f] : Modest X := by
  intro x
  obtain ⟨U,hx,hU,hcnt⟩ := h (f x)
  obtain ⟨V,hV,hx',le⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ f ⁻¹ᵁ U from hx)
  exact ⟨V, hx', hV, countable_of_finiteType _
    (LocallyOfFiniteType.finiteType_appLE f hU hV le)⟩

namespace Land

instance countableStalk (X : Land) (x : X.scm) :
    Countable (X.scm.presheaf.stalk x) := by
  obtain ⟨U,hx,hU,hcnt⟩ := X.modest x
  let y : U := ⟨x,hx⟩
  let := X.scm.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  exact (IsLocalization.mk'_surjective (S := X.scm.presheaf.stalk y)
    (hU.primeIdealOf y).asIdeal.primeCompl).countable

instance countableResidue (X : Land) (x : X.scm) :
    Countable (X.scm.residueField x) :=
  (X.scm.residue_surjective x).countable

instance countableSections (X : Land) (U : X.scm.Opens) : Countable Γ(X.scm, U) := by
  have : ∀ x : U, ∃ V : X.scm.Opens, x.val ∈ V ∧ V ≤ U ∧ Countable Γ(X.scm, V) := by
    intro x
    obtain ⟨W,hx,hW,hcnt⟩ := X.modest x
    obtain ⟨V,hV,hx',le⟩ := exists_isAffineOpen_mem_and_subset
      (show x.val ∈ W ⊓ U from ⟨hx, x.property⟩)
    have e : V ≤ (𝟙 X.scm) ⁻¹ᵁ W := fun _ h => (le h).1
    exact ⟨V,hx',fun _ h => (le h).2, countable_of_finiteType _
      (LocallyOfFiniteType.finiteType_appLE _ hW hV e)⟩
  choose V hx le cnt using this
  obtain ⟨s,hs⟩ :=
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set X.scm)).elim_finite_subcover
      (fun x => (V x).carrier) (fun x => (V x).isOpen)
      (fun x h => Set.mem_iUnion.mpr ⟨⟨x,h⟩,hx _⟩)
  have cov : U ≤ ⨆ i : s, V i := by
    intro x h
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs h)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  let r (i : s) := homOfLE (le i)
  refine (show Function.Injective (fun z => fun i => X.scm.presheaf.map (r i).op z) from ?_).countable
  exact fun u v h => X.scm.sheaf.eq_of_locally_eq' _ U r cov u v (congrFun h)

@[instance_reducible] def over (Y : Land) {S : Scheme.{0}} (f : S ⟶ Y.scm)
    [LocallyOfFiniteType f] [QuasiCompact f] : Land where
  scm := S
  noeth := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian f
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace f }
  modest := Y.modest.of_lft f

theorem top_surjective (X : Land) : Function.Surjective (Pt.top (X := X)) := by
  intro x
  let k := X.scm.residueField x
  let c := Color.of k
  have : CharP k c.val := ringChar.charP k
  let j := (Ω.rich c k).some
  let f : Spec (.of (Ω c)) ⟶ X.scm :=
    Spec.map (CommRingCat.ofHom j) ≫ X.scm.fromSpecResidueField x
  refine ⟨⟨c, arrow f⟩, ?_⟩
  change (arrow f : spec (Ω c) ⟶ X).scm _ = _
  rw [arrow_scm]
  unfold f
  rw [Scheme.Hom.comp_apply]
  exact X.scm.fromSpecResidueField_apply x _

end Land

end BSD.Moon

end OAI.NumberTheory.BirchSwinnertonDyer
