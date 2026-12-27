module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.Adjoint.BlochPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Duality

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

open CategoryTheory

namespace AV
variable {K : Type} [Field K] {A B : AV K} {ι : Type} [Finite ι]

section pull
variable (q : ι → A.dual.pts K) (r : ι → B.dual.pts K)
  (f : A.Hom B) (h : ∀ i, (dualHom f).app (algebraMap K K) (r i) = q i)

/-- The map from the pullback of the Bloch extension along f. -/
def blochPull : A.bloch q ⟶ B.bloch r :=
  (Classical.choice (dualHom_isAdjoint f)).blochPull h

theorem blochPull_proj :
    blochPull q r f h ≫ B.blochProj r = A.blochProj q ≫ f := rfl

theorem blochPull_incl :
    A.blochIncl q ≫ blochPull q r f h = B.blochIncl r :=
  (Classical.choice (dualHom_isAdjoint f)).blochPull_incl h

instance [IsIso f] : IsIso (blochPull q r f h) := by unfold blochPull; infer_instance

theorem existsUnique_blochPull {S : Type} [CommRing S] (a : K →+* S) (b) (y)
    (e : (B.blochProj r).app a y = f.app a b) :
    ∃! x, (A.blochProj q).app a x = b ∧ (blochPull q r f h).app a x = y :=
  (Classical.choice (dualHom_isAdjoint f)).existsUnique_blochPull h a b y e

end pull

section times
variable (A) (q : ι → A.dual.pts K) (n : ℕ)

omit [Finite ι] in
theorem blochTimes_eq (i) :
    (dualHom (n • 𝟙 A.toGS)).app (algebraMap K K) (q i) = (n • q) i := by simp

/-- Pull along multiplication by n on A. -/
def blochTimes : A.bloch (n • q) ⟶ A.bloch q :=
  blochPull (n • q) q _ (A.blochTimes_eq q n)

theorem blochTimes_proj :
    A.blochTimes q n ≫ A.blochProj q = A.blochProj (n • q) ≫ (n • 𝟙 _) := rfl

theorem blochTimes_incl :
    A.blochIncl (n • q) ≫ A.blochTimes q n = A.blochIncl q :=
  blochPull_incl _ _ _ (A.blochTimes_eq q n)

theorem existsUnique_blochTimes {S : Type} [CommRing S] (a : K →+* S) (b) (y)
    (e : (A.blochProj q).app a y = n • b) :
    ∃! x, (A.blochProj (n • q)).app a x = b ∧ (A.blochTimes q n).app a x = y :=
  existsUnique_blochPull _ _ _ (A.blochTimes_eq q n) a b y e

end times

variable {L : Type} [Field L]
  (A) (q : ι → A.dual.pts K) (i : K →+* L)

/-- Scalar extension of the point tuple defining the Bloch extension. -/
def blochTupleBC : ι → (A.bc i).dual.pts L :=
  fun j => (A.dualBC i).hom.app (algebraMap L L) (A.dual.map i rfl (q j))

omit [Finite ι] in
theorem blochTupleBC_eq (j) :
    (A.dualBC i).inv.app (algebraMap L L) (A.blochTupleBC q i j) =
      A.dual.map i rfl (q j) := by
  unfold blochTupleBC
  rw [← GS.comp_app, (A.dualBC i).hom_inv_id]
  rfl

/-- The Bloch extension commutes with scalar extension. -/
def blochBC :
    (A.bloch q).bc i ≅ (A.bc i).bloch (A.blochTupleBC q i) :=
  A.poincare.blochBC q i ≪≫
    asIso ((Classical.choice (A.dualBC_inv_isAdjoint i)).blochPull (A.blochTupleBC_eq q i))

theorem blochBC_proj :
    (A.blochBC q i).hom ≫ (A.bc i).blochProj _ = (A.blochProj q).bc i := rfl

theorem blochBC_incl :
    (A.blochIncl q).bc i ≫ (A.blochBC q i).hom = (A.bc i).blochIncl _ := by
  unfold blochBC
  rw [Iso.trans_hom, ← Category.assoc, A.poincare.blochBC_incl]
  exact (Classical.choice (A.dualBC_inv_isAdjoint i)).blochPull_incl (A.blochTupleBC_eq q i)

theorem blochBC_inv_proj :
    (A.blochBC q i).inv ≫ (A.blochProj q).bc i = (A.bc i).blochProj _ := by
  rw [← A.blochBC_proj q i, Iso.inv_hom_id_assoc]

theorem blochBC_inv_incl :
    (A.bc i).blochIncl _ ≫ (A.blochBC q i).inv = (A.blochIncl q).bc i := by
  rw [← A.blochBC_incl q i, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
