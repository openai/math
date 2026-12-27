module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Answer
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Variable
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.New

/-!
# Short exact closure

Specification of the map T → S and of its kernel inclusions (one for
each new prime), on germ disk cohomology, simultaneously with analytic
variable and (complexified) coefficient operations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
open _root_.CategoryTheory CategoryTheory Limits P4 Invariant Joint P3 Germ

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

variable {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    (T : Finset Nat.Primes) (ht : Guarded T) (e : S ⊆ T)
    (i : Precision.Index) (D : Disk)

structure ClosureStep where
  enter (q : New S T) (U : Entries S) (n) :
    diskObj i D ((localPair d S hs q.p q.notMem).obj U) n ⟶
      diskObj i D ((analyticY d T ht).obj (enlarging e U)) n
  close (U : Entries S) (n) :
    diskObj i D ((analyticY d T ht).obj (enlarging e U)) n ⟶
      diskObj i D ((analyticY d S hs).obj U) n
  ses (U : Entries S) (n) :
    IsSES (biproduct.desc (fun q => enter q U n)) (close U n)
  enter_natural (q : New S T) {U V : Entries S} (z : ℂ) (f : U ⟶ V) (n) :
    (coho i D n).map (z • (localPair d S hs q.p q.notMem).map f) ≫ enter q V n =
      enter q U n ≫ (coho i D n).map (z • (analyticY d T ht).map (enlargingHom e f))
  close_natural {U V : Entries S} (z : ℂ) (f : U ⟶ V) (n) :
    (coho i D n).map (z • (analyticY d T ht).map (enlargingHom e f)) ≫ close V n =
      close U n ≫ (coho i D n).map (z • (analyticY d S hs).map f)
  enter_z (q) (U : Entries S) (n) :
    (coho i D n).map (zMap _) ≫ enter q U n =
      enter q U n ≫ (coho i D n).map (zMap _)
  close_z (U : Entries S) (n) :
    (coho i D n).map (zMap _) ≫ close U n =
      close U n ≫ (coho i D n).map (zMap _)

namespace ClosureStep
variable {d S hs T ht e i D} (s : ClosureStep d S hs T ht e i D)

section
variable {C : Type*} [Category* C] [Abelian C] {I : Type} [Fintype I] {X : I → C} {Y Z : C}
    {f : ∀ j, X j ⟶ Y} {g : Y ⟶ Z}

private lemma singleton (h : IsSES (biproduct.desc f) g) (j : I) (e : ∀ k, k = j) :
    IsSES (f j) g := by
  let i : X j ≅ ⨁ X :=
    ⟨biproduct.ι X j,biproduct.π X j,by simp,by
      apply biproduct.hom_ext
      intro k
      rw [e k]
      simp⟩
  exact h.of_iso i.symm (.refl _) (.refl _)
    (by
      rw [Iso.symm_hom,Iso.inv_comp_eq]
      simp [i])
    (by simp)

private lemma zero_sum :
    IsZero (⨁ X) ↔ ∀ j, IsZero (X j) :=
  ⟨fun h j => (IsZero.iff_id_eq_zero _).mpr (by rw [← biproduct.ι_π_self,
      h.eq_of_src (biproduct.π X j) 0,comp_zero]),
    fun h => (IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j => (h j).eq_of_tgt ..)⟩

private lemma zero_mid (h : IsSES (biproduct.desc f) g) :
    IsZero Y ↔ IsZero Z ∧ ∀ j, IsZero (X j) := by
  rw [← zero_sum]
  have := h.mono; have := h.epi
  exact ⟨fun hy => ⟨hy.of_epi g,hy.of_mono (biproduct.desc f)⟩, fun t => h.isZero t.2 t.1⟩
end

theorem close_iso_iff (U : Entries S) (n : ℤ) :
    IsIso (s.close U n) ↔ ∀ q : New S T,
      IsZero (diskObj i D ((localPair d S hs q.p q.notMem).obj U) n) :=
  (s.ses U n).isIso_g_iff.trans zero_sum

include s in
theorem vanish_iff (U : Entries S) (n : ℤ) :
    IsZero (diskObj i D ((analyticY d T ht).obj (enlarging e U)) n) ↔
    IsZero (diskObj i D ((analyticY d S hs).obj U) n) ∧
    ∀ q : New S T, IsZero (diskObj i D ((localPair d S hs q.p q.notMem).obj U) n) :=
  zero_mid (s.ses U n)

theorem ses_of_insert {p : Nat.Primes} {ht e}
    (s : ClosureStep d S hs (insert p S) ht e i D)
    (hp : p ∉ S) (U : Entries S) (n : ℤ) :
    IsSES (s.enter (New.insert p hp) U n) (s.close U n) :=
  singleton (s.ses U n) _ (New.eq_insert hp)

end ClosureStep
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta
