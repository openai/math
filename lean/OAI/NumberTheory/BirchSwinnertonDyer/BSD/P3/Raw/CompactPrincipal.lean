module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Principal
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberKernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Stable

/-!
# Computing compact cohomology on the principal complex

Compatibly with the boundary from each place (positive sign). Also
omission through principal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex mappingFiber

section

variable {C : Type*} [Category* C] [Abelian C]
  {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} (e : IsSES f g)

noncomputable def principalArrow (i j : ℤ) (hij : i+1=j) :
    (mappingFiber f).homology j ⟶ Z.homology i :=
  homologyMap (cokernelMap f g e.zero) j ≫ inv (loopH Z i j hij)

instance principalArrow_isIso (i j : ℤ) (hij : i+1=j) :
    IsIso (principalArrow e i j hij) := by
  have := quasiIso_cokernelMap f g e
  unfold principalArrow
  infer_instance

@[reassoc] lemma δ_principalArrow (i j : ℤ) (hij : i+1=j) :
    δ' f i j hij ≫ principalArrow e i j hij = homologyMap g i := by
  have h : ι f ≫ cokernelMap f g e.zero = loopMap g := by
    simp only [ι, cokernelMap, loopMap, ← map_comp, zero_comp, Category.id_comp]
    exact agreeFiber ((isZero_zero _).eq_of_src _ _) rfl
  unfold δ' principalArrow
  rw [Category.assoc, ← homologyMap_comp_assoc, h,
    ← loopH_natural_assoc, IsIso.hom_inv_id, Category.comp_id]

@[reassoc] lemma principalArrow_natural
    {X' Y' Z' : CochainComplex C ℤ} {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'}
    (e' : IsSES f' g') (a : X ⟶ X') (b : Y ⟶ Y') (c : Z ⟶ Z')
    (h : a ≫ f' = f ≫ b) (k : b ≫ g' = g ≫ c)
    (i j : ℤ) (hij : i+1=j) :
    homologyMap (map f f' a b h) j ≫ principalArrow e' i j hij =
      principalArrow e i j hij ≫ homologyMap c i := by
  rw [← cancel_mono (loopH Z' i j hij)]
  unfold principalArrow
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, loopH_natural,
    IsIso.inv_hom_id_assoc]
  exact homologyMap_square
    (cokernelMap_natural _ _ _ _ _ _ _ _ _ h k) j

end

open CategoryTheory Limits SharedCat Common

namespace Atlas

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {A : Atlas K S} (p : A.Partitions)
    {C : P4.Context} (D : Sheet C) {E F : Sheet C}
    (J : Finset ℝ)
    {N N' N'' : FRep (GalS K S)}


namespace Partitions

/-- Compact cohomology identified with principal cohomology one degree lower. -/
abbrev toPrincipal (N) (i j) (hij : i+1=j) :
    (A.compact D J N).homology j ⟶ (A.principal D J N).homology i :=
  principalArrow (p.principalSES D J N) i j hij

@[reassoc] lemma toCompact_toPrincipal (N i) :
    A.toCompact D J N i ≫ p.toPrincipal D J N i (i+1) rfl =
      homologyMap (p.quot D J N) i :=
  δ_principalArrow _ _ _ _

@[reassoc] lemma toCompactAt_toPrincipal (N w i) :
    A.toCompactAt D J N w i ≫ p.toPrincipal D J N i (i+1) rfl =
      homologyMap (p.quotAt D J N w) i := by
  rw [toCompactAt, Category.assoc, toCompact_toPrincipal, ← homologyMap_comp, ι_quot]

@[reassoc] lemma toPrincipal_naturality (f : N ⟶ N') (i j) (hij : i+1=j) :
    homologyMap ((A.compactFunctor D J).map f) j ≫ p.toPrincipal D J N' i j hij =
      p.toPrincipal D J N i j hij ≫ homologyMap ((A.principalFunctor D J).map f) i :=
  principalArrow_natural _ _ _ _ _
    (A.loc_naturality D J f) (p.quot_naturality D J f).symm i j hij

@[reassoc] lemma toPrincipal_omit {I J : Finset ℝ} (h : I ⊆ J) (N) (i j) (hij : i+1=j) :
    homologyMap (A.compactOmit D h N) j ≫ p.toPrincipal D I N i j hij =
      p.toPrincipal D J N i j hij ≫ homologyMap ((A.M N).omitY D h) i :=
  principalArrow_natural _ _ _ _ _
    (A.omit_loc D h N) (p.quot_omit D h N).symm i j hij

@[reassoc] lemma toPrincipal_inc {D} (d : D ≤ E) (J N) (i j) (hij : i+1=j) :
    homologyMap (A.compactInc d J N) j ≫ p.toPrincipal E J N i j hij =
      p.toPrincipal D J N i j hij ≫ homologyMap ((A.M N).complexIncY d J) i :=
  principalArrow_natural _ _ _ _ _
    (A.inc_loc d J N) (p.quot_inc d J N).symm i j hij

include p in
lemma isIso_compactOmit {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (N j) (hj : j < (I.card : ℤ)) :
    IsIso (homologyMap (A.compactOmit D h N) j) := by
  rw [← isIso_comp_right_iff _ (p.toPrincipal D I N (j-1) j (by omega)),
    toPrincipal_omit, isIso_comp_left_iff]
  exact (A.M N).isIso_omitY D h hJ _ (by omega)

include p in
lemma mono_compactOmit {I J : Finset ℝ} (h : I ⊆ J) (hJ : ↑J ⊆ C.model.axes)
    (N j) (hj : j ≤ (I.card : ℤ)) :
    Mono (homologyMap (A.compactOmit D h N) j) := by
  rw [← mono_comp_iff_of_mono _ (p.toPrincipal D I N (j-1) j (by omega)),
    toPrincipal_omit, mono_comp_iff_of_isIso]
  exact (A.M N).mono_omitY D h hJ _ (by omega)

@[reassoc] lemma laurentAlpha_quotAt (N) (w : SPlace K S) (i) :
    A.laurentAlpha D J N w.val i ≫ homologyMap (p.quotAt D J N w) i =
      D.PW.map (N.obj.toCompactAt A.ref w i) ≫ A.alpha D J N (i+1) ≫
        p.toPrincipal D J N i (i+1) rfl := by
  rw [← p.toCompactAt_toPrincipal, ← Category.assoc, laurentAlpha_toCompactAt, Category.assoc]

end Partitions
end Atlas

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
