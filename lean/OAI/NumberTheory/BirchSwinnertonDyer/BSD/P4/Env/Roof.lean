module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.PIP
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
import OAI.NumberTheory.BirchSwinnertonDyer.FullyFaithful
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Packet.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Passage between two matrix packets

A roof of quasi-isomorphisms in PIP induces a **homotopy equivalence**
of free packets provided the source already lives in PP (termwise).
-/



noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P4.Env
open SharedCat

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {E A B : Type*} [Category* E] [Preadditive E]
  [Category* A] [Category* B] [Abelian A] [Abelian B]
  {K L : CochainComplex E ℤ}

section Inj
open HomotopyCategory

local notation "q" => HomotopyCategory.quotient A (ComplexShape.up ℤ)

private lemma local_map {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [QuasiIso f]
    (Z : CochainComplex A ℤ) [Z.IsKInjective] :
    Function.Bijective (fun a : (q).obj Y ⟶ (q).obj Z => (q).map f ≫ a) := by
  have h := CochainComplex.IsKInjective.rightOrthogonal Z
  rw [← ObjectProperty.isLocal_trW, ← quasiIso_eq_trW_subcategoryAcyclic] at h
  apply h
  exact (quotient_map_mem_quasiIso_iff f).mpr (by exact inferInstanceAs (QuasiIso f))

private lemma roof₀ (F : E ⥤ A) [F.Additive] [F.Full] [F.Faithful]
    {X : CochainComplex A ℤ}
    (f : X ⟶ (↑ₕF).obj K) (g : X ⟶ (↑ₕF).obj L)
    [CochainComplex.IsKInjective ((↑ₕF).obj K)] [CochainComplex.IsKInjective ((↑ₕF).obj L)]
    [QuasiIso f] [QuasiIso g] :
    ∃ e : HomotopyEquiv K L, Nonempty (Homotopy (f ≫ (↑ₕF).map e.hom) g) := by
  obtain ⟨a, ha⟩ := (local_map f _).surjective ((q).map g)
  obtain ⟨b, hb⟩ := (local_map g _).surjective ((q).map f)
  dsimp only at ha hb
  have : IsIso a := by
    refine ⟨b, (local_map f _).injective ?_, (local_map g _).injective ?_⟩
    · rw [← Category.assoc, ha, hb, Category.comp_id]
    · rw [← Category.assoc, hb, ha, Category.comp_id]
  obtain ⟨u, rfl⟩ := (q).map_surjective a
  obtain ⟨v, rfl⟩ := (↑ₕF).map_surjective u
  have hv : IsIso ((quotient _ _).map v) := by
    rw [← isIso_iff_of_reflects_iso _ (F.mapHomotopyCategory _)]
    exact this
  obtain ⟨e, rfl⟩ :=
    (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences v).mp hv
  exact ⟨e, ⟨homotopyOfEq _ _ (by rw [Functor.map_comp]; exact ha)⟩⟩

end Inj

section Exact

variable (F : E ⥤ A) [F.Additive] [F.Full] [F.Faithful]
  (J : A ⥤ B) [J.Additive] [J.Full] [J.Faithful]
  [PreservesFiniteLimits J] [PreservesFiniteColimits J]
  (G : CochainComplex E ℤ ⥤ CochainComplex B ℤ)

open _root_.HomologicalComplex HomologicalComplex

private lemma roof₁ (η : (↑ₕF) ⋙ (↑ₕJ) ≅ G)
    {X : CochainComplex B ℤ}
    (h : ∀ n, J.essImage (X.X n))
    (f : X ⟶ G.obj K) (g : X ⟶ G.obj L)
    [CochainComplex.IsKInjective ((↑ₕF).obj K)]
    [CochainComplex.IsKInjective ((↑ₕF).obj L)]
    [QuasiIso f] [QuasiIso g] :
    ∃ e : HomotopyEquiv K L, Nonempty (Homotopy (f ≫ G.map e.hom) g) := by
  obtain ⟨Y, ⟨d⟩⟩ := Packet.lifts J h
  let a : Y ⟶ (↑ₕF).obj K := (↑ₕJ).preimage (d.hom ≫ f ≫ η.inv.app K)
  let b : Y ⟶ (↑ₕF).obj L := (↑ₕJ).preimage (d.hom ≫ g ≫ η.inv.app L)
  have : QuasiIso a := by
    rw [← quasiIso_map_iff_of_preservesHomology a J, Functor.map_preimage]
    exact inferInstanceAs (QuasiIso (d.hom ≫ f ≫ η.inv.app K))
  have : QuasiIso b := by
    rw [← quasiIso_map_iff_of_preservesHomology b J, Functor.map_preimage]
    exact inferInstanceAs (QuasiIso (d.hom ≫ g ≫ η.inv.app L))
  obtain ⟨e, ⟨k⟩⟩ := roof₀ F a b
  refine ⟨e, ⟨?_⟩⟩
  have j := ((J.mapHomotopy k).compRight (η.hom.app L)).compLeft d.inv
  erw [Functor.map_comp, Category.assoc ((↑ₕJ).map a), η.hom.naturality e.hom] at j
  dsimp only [a, b] at j
  erw [Functor.map_preimage, Functor.map_preimage, Category.assoc d.hom,
    Iso.inv_hom_id_assoc, Category.assoc f,
    (η.app K).inv_hom_id_assoc, Category.assoc d.hom, Iso.inv_hom_id_assoc,
    Category.assoc g, (η.app L).inv_hom_id, Category.comp_id] at j
  exact j

end Exact

section Packet
variable {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
  (J : E ⥤ D) [J.Additive]

private abbrev pp : E ⥤ Pro (Pro (FreeAb D)) :=
  J ⋙ free D ⋙ Pro.const ⋙ Pro.const

private lemma inj (K : CochainComplex E ℤ) (hk : ∀ n, n < 0 → IsZero (K.X n)) :
    CochainComplex.IsKInjective ((↑ₕ(pp J)).obj K) := by
  refine @CochainComplex.isKInjective_of_injective _ _ _ _ 0 ?_ ?_
  · exact (CochainComplex.isStrictlyGE_iff ..).mpr
      (fun n hn => (pp J).map_isZero (hk n hn))
  · intro n
    exact Packet.injective_propro (J.obj (K.X n))

private def compare :
    (↑ₕ(pp J)) ⋙ (↑ₕ(Pro.map Ind.yoneda)) ≅
      ↑ₕ(J ⋙ free D ⋙ PIP.const) :=
  NatIso.mapHomologicalComplex
    (Functor.isoWhiskerLeft (J ⋙ free D ⋙ Pro.const)
      (Pro.constCompMapIso Ind.yoneda)) _


/-- Transfer between unbounded packets over the same free envelope. -/
public theorem roof [J.Full] [J.Faithful]
    {X : CochainComplex (PIP (FreeAb D)) ℤ}
    (h : ∀ n, (Pro.map Ind.yoneda).essImage (X.X n))
    (f : X ⟶ (↑ₕ(J ⋙ free D ⋙ PIP.const)).obj K)
    (g : X ⟶ (↑ₕ(J ⋙ free D ⋙ PIP.const)).obj L)
    (hk : ∀ n, n < 0 → IsZero (K.X n)) (hl : ∀ n, n < 0 → IsZero (L.X n))
    (hf : QuasiIso f) (hg : QuasiIso g) :
    ∃ e : HomotopyEquiv K L,
      Nonempty (Homotopy (f ≫ (↑ₕ(J ⋙ free D ⋙ PIP.const)).map e.hom) g) := by
  have := inj J K hk
  have := inj J L hl
  exact roof₁ (pp J) _ _ (compare J) h f g

end Packet
end BSD.P4.Env

end OAI.NumberTheory.BirchSwinnertonDyer
