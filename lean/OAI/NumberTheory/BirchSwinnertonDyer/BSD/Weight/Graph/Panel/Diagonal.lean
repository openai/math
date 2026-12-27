module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Panel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph.Value
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DGProducts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Local

/-!
# Diagonal array coefficients

The E and Y diagonal (Y: diagonal **block**) operators, compatible
with coefficients. Deck symmetry of the E coefficients. Reading
relative traces from diagonals.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
open Plate Common CategoryTheory Function
open scoped Analytic

@[expose] public noncomputable section


open Sing Classical
namespace Panel

variable {C : Camp} {S : Station C} (p : Panel S)

section

variable (A : Type) [CommRing A]

lemma arrE_bijective :
    Bijective (fun x (k : p.Edge × S.sh) ↦ p.arrE A k.1 k.2 x) := by
  have h := p.bow.array_bijective p.fibE (bunE C) A
  let d := discreteEquiv _ A _ p.label p.label.bijective
  exact (Equiv.curry p.Edge S.sh A).symm.bijective.comp
    ((Equiv.arrowCongr (.refl p.Edge) d.toEquiv).bijective.comp h)


def makePatch {A I M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (f : I → M →+ A) (lin : ∀ i (r : A) x, f i (r • x) = r • f i x)
    (h : Bijective (fun x i ↦ f i x)) : M ≃ₗ[A] (I → A) :=
  LinearEquiv.ofBijective
    { toFun := fun x i ↦ f i x
      map_add' := by intros; funext; rw [map_add]; rfl
      map_smul' := by intros; funext; rw [lin]; rfl } h

def patch : p.k.relB cx A ≃ₗ[A] (p.Edge × S.sh → A) :=
  makePatch (fun k ↦ p.arrE A k.1 k.2)
    (by intro k r x; rw [arrE_def,rawE,(Bow.array_linear _ _ _ _ A _).map_smul,bAtPt_smul]; rfl)
    (p.arrE_bijective A)

/-- A basis vector for the E arrays. -/
def spot (j : p.Edge) (e : S.sh) : p.k.relB cx A :=
  (p.patch A).symm (Pi.single (j,e) 1)

lemma arrE_spot (j e k z) :
    p.arrE A k z (p.spot A j e) = if k = j ∧ z = e then 1 else 0 := by
  change p.patch A (p.spot A j e) (k,z) = _
  rw [spot,LinearEquiv.apply_symm_apply]
  simp only [Pi.single_apply,Prod.mk.injEq]


lemma deck_spot (d : Deck C) (j e) :
    p.deckStar A d (p.spot A j (d.atSh S e)) = p.spot A j e :=
  (p.arrE_bijective A).injective (funext fun k ↦ by
    rw [arrE_deck,arrE_spot,arrE_spot]
    simp only [Equiv.apply_eq_iff_eq])


lemma singleE : (p.k.relB cx A).Single 1 := by
  intro x
  apply (p.bow.array_bijective p.fibE (bunE C) A).injective
  funext j
  dsimp only
  rw [DG.Hom.map_part]
  exact (betti_discrete _ A _).eq


variable {A} {R : Type} [CommRing R] (v : A →+* R)


lemma arrE_coeff (j e x) :
    p.arrE R j e (bRelCoeff _ v.toAddMonoidHom x) = v (p.arrE A j e x) := by
  rw [arrE_def,rawE,Bow.array_bRelCoeff,bAtPt_bCoeff]
  rfl

lemma coeff_spot (j e) :
    bRelCoeff _ v.toAddMonoidHom (p.spot A j e) = p.spot R j e := by
  apply (p.arrE_bijective R).injective
  funext k
  dsimp only
  rw [arrE_coeff,arrE_spot,arrE_spot]
  split <;> simp


variable (A) [GalTag A]

/-- A diagonal coefficient of the E array action. -/
def coeffE (t : Twist C) (j : p.Edge) (e : S.sh) : A :=
  p.arrE A j e (p.stepE A t (p.spot A j e))

variable {A}

lemma map_coeffE [GalTag R] (t : Twist C) (j e) :
    v (p.coeffE A t j e) = p.coeffE R t j e := by
  rw [coeffE,← arrE_coeff,stepE,bRelCoeff_relAct,coeff_spot]
  rfl


variable (A)

/-- Reindex an E entry by decks. This allows reading an off-diagonal
as a diagonal. -/
lemma entry_deck {d d' : Deck C} {t t' : Twist C} {z : S.sh}
    (h : d'.atSh S (t.atSh S z) = t'.atSh S (d.atSh S z))
    (j) (e) :
    p.arrE A j e (p.stepE A t (p.spot A j z)) =
    p.arrE A j (d'.atSh S e) (p.stepE A t' (p.spot A j (d.atSh S z))) := by
  rw [← deck_spot p A d,p.stepE_deck A h,arrE_deck]


lemma str_stepE (t : Twist C) :
    str A (p.stepE A t) = -(∑ j, ∑ e, p.coeffE A t j e) := by
  rw [str_entries (relAct_linear A p.k (p.k_w t)) (p.singleE A) (p.patch A),
    Fintype.sum_prod_type]
  rfl

end


lemma countL (ℓ : ℕ) [Fact ℓ.Prime] (t : Twist C) :
    χ ℓ p.L (p.kStep t) = fixedCount S t := by
  have f := Finite.of_equiv _ p.tag
  rw [χ_finite ℓ p.L _ f]
  have h (e : S.sh) : t.atSh S e = e ↔ (p.kStep t).run (p.tag e) = p.tag e := by
    rw [tag_run,Equiv.apply_eq_iff_eq]
  rw [fixedCount,Nat.card_congr (p.tag.subtypeEquiv (q := fun z ↦ (p.kStep t).run z = z) h)]


section

variable (A : Type) [CommRing A]

def blocks : (S.j.relB cx A).Hom (DG.pi (fun _ : p.Edge ↦ S.F.B cx A)) (-1) :=
  DG.pi.lift (p.arrY A)

lemma arrY_linear (j) : (p.arrY A j).Linear A :=
  p.bow.array_linear _ _ _ A j

lemma blocks_linear : (p.blocks A).Linear A :=
  DG.pi.lift_semilinear (p.arrY_linear A)

lemma blocks_bijective : Bijective (p.blocks A) :=
  p.bow.array_bijective ..

def insertY (j : p.Edge) : (S.F.B cx A).Hom (S.j.relB cx A) 1 :=
  ((p.blocks A).inverse (p.blocks_bijective A)).composeRight (DG.pi.single (fun _ ↦ S.F.B cx A) j)

lemma insertY_linear (j) : (p.insertY A j).Linear A :=
  (DG.Hom.Linear.inverse (p.blocks_linear A) _).composeRight (DG.pi.single_linear j)


lemma blocks_insert (j x) :
    p.blocks A (p.insertY A j x) = DG.pi.single (fun _ ↦ S.F.B cx A) j x :=
  (p.blocks A).apply_inverse (p.blocks_bijective A) _

lemma arrY_insert (j x k) :
    p.arrY A k (p.insertY A j x) = if k = j then x else 0 := by
  change p.blocks A (p.insertY A j x) k = _
  rw [blocks_insert]
  split
  · subst k; exact DG.pi.single_same ..
  · exact DG.pi.single_ne (A := fun _ ↦ S.F.B cx A) (show k ≠ j from ‹_›) x

lemma totalY (x) : ∑ j, p.insertY A j (p.arrY A j x) = x := by
  apply (p.blocks_bijective A).injective
  rw [map_sum]
  simp_rw [blocks_insert]
  exact DG.pi.sum_single (p.blocks A x)


variable {A} {R : Type} [CommRing R] (v : A →+* R)

lemma arrY_coeff (j x) :
    p.arrY R j (bRelCoeff _ v.toAddMonoidHom x) = bCoeff _ v.toAddMonoidHom (p.arrY A j x) :=
  p.bow.array_bRelCoeff ..

lemma insertY_coeff (j x) :
    p.insertY R j (bCoeff _ v.toAddMonoidHom x) = bRelCoeff _ v.toAddMonoidHom (p.insertY A j x) := by
  apply (p.blocks_bijective R).injective
  refine DG.pi.ext fun k ↦ ?_
  change p.arrY R k _ = p.arrY R k _
  rw [arrY_insert,arrY_coeff,arrY_insert]
  split
  · rfl
  · rw [map_zero]

end


/-- Diagonal block on Y relative arrays. -/
def diagY (j : p.Edge) : Operators S.F := fun A _ _ ↦
  (p.arrY A j).compose ((relAct A S.j S.w).composeLeft (p.insertY A j))

lemma diagY_linear (A : Type) [CommRing A] [GalTag A] (j) :
    (p.diagY j A).Linear A :=
  (p.arrY_linear A j).compose ((relAct_linear _ _ _).composeLeft (p.insertY_linear A j))


lemma diagY_apply (A : Type) [CommRing A] [GalTag A] (j x) :
    p.diagY j A x = p.arrY A j (relAct A S.j S.w (p.insertY A j x)) := rfl

lemma diagY_natural (j) : (p.diagY j).Natural := by
  intro _ _ _ _ _ _ _ _
  rw [diagY_apply,diagY_apply,← arrY_coeff,bRelCoeff_relAct,insertY_coeff]


lemma str_relY (A : Type) [Field A] [GalTag A]
    [Module.Finite A (S.F.B cx A)] [Module.Finite A (S.j.relB cx A)] :
    str A (relAct A S.j S.w) = -(∑ j, str A (p.diagY j A)) := by
  rw [str_blocks (relAct_linear _ _ _) (p.arrY A) (p.insertY A)
    (p.arrY_linear A) (p.insertY_linear A) (p.totalY A)
    (fun j ↦ p.diagY j A) (fun _ _ ↦ rfl)]
  simp

end Panel
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Graph
