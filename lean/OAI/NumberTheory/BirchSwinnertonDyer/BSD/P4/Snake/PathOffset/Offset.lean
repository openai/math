module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Factorization
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Reorient
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Offset bookkeeping

Pass both conclusions (stable range and factorization) to a simplex
in any other degree convention, by shifting complexes. At the level
of individual face summands the two frame coordinate changes are by the
same sign, so the matrix entries of a chain map are unchanged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits BSD.SharedCat

namespace BSD.P4.Snake

open Log Preadditive HomologicalComplex

namespace PathOffset

set_option maxHeartbeats 30000

variable (d p : ℤ) -- new and old
variable {ι : Type*} [LinearOrder ι] {J L B : Finset ι}

abbrev c (J : Finset ι) := (simplex J).offset d

abbrev delta : ℤ := p - d

def change (J : Finset ι) : Cell.Change (c d J) (c p J) (delta d p) where
  e := OrderIso.refl _
  sign _ := 1
  deg _ := by simp only [c,Cell.offset_deg,delta,OrderIso.refl_apply]; omega
  inc _ _ := mul_comm ..

def sign (n : ℤ) := Int.negOnePow (n * delta d p)

lemma twist (i : Faces J) : (change d p J).twist i = sign d p ((c d J).deg i) :=
  one_mul _

section

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteProducts C]
variable (X : Faces J ⥤ C)

abbrev transfer : (c d J).cochain X ≅ ((c p J).cochain X)⟦delta d p⟧ :=
  (change d p J).cochainIso X

abbrev go (n) :
    ((c d J).cochain X).X n ⟶ ((c p J).cochain X).X (n + delta d p) :=
  (transfer d p X).hom.f n

abbrev undo (n) :
    ((c p J).cochain X).X (n + delta d p) ⟶ ((c d J).cochain X).X n :=
  (transfer d p X).inv.f n

lemma when (n) (i : Faces J) :
    (c p J).deg i = n + delta d p ↔ (c d J).deg i = n := by
  have : (c d J).deg i + delta d p = (c p J).deg i := (change d p J).deg i
  omega

lemma go_π (n i) : go d p X n ≫ (c p J).π X (n + delta d p) i =
    (sign d p n : ℤ) • (c d J).π X n i := by
  calc
    _ = ((change d p J).twist i : ℤ) • (c d J).π X n i :=
        (change d p J).termHom_π X rfl i
    _ = _ := by
      by_cases h : (c d J).deg i = n
      · rw [twist,h]
      · rw [Cell.π_zero _ _ h,smul_zero,smul_zero]

lemma undo_π (n i) : undo d p X n ≫ (c d J).π X n i =
    (sign d p n : ℤ) • (c p J).π X (n + delta d p) i := by
  calc
    _ = ((change d p J).twist i : ℤ) • (c p J).π X (n + delta d p) i :=
        (change d p J).termInv_π X rfl i
    _ = _ := by
      by_cases h : (c d J).deg i = n
      · rw [twist,h]
      · rw [Cell.π_zero _ _ ((when d p n i).not.mpr h),smul_zero,smul_zero]

lemma ι_go (n i) : (c d J).ι X n i ≫ go d p X n =
    (sign d p n : ℤ) • (c p J).ι X (n + delta d p) i := by
  refine (c p J).π_ext X fun j hj => ?_
  rw [Category.assoc, go_π, zsmul_comp, comp_zsmul]
  rcases eq_or_ne i j with rfl|hne
  · rw [Cell.ι_π _ _ hj,Cell.ι_π _ _ ((when d p n i).mp hj)]
  · rw [Cell.ι_π_ne _ _ _ hne,Cell.ι_π_ne _ _ _ hne]

variable {K : Finset ι} (Y : Faces K ⥤ C)
variable (f : (c p J).cochain X ⟶ (c p K).cochain Y)

def across : (c d J).cochain X ⟶ (c d K).cochain Y :=
  (transfer d p X).hom ≫ f⟦delta d p⟧' ≫ (transfer d p Y).inv

lemma across_f (n) : (across d p X Y f).f n =
    go d p X n ≫ f.f (n + delta d p) ≫ undo d p Y n := rfl

lemma entry_across (n i j) :
    (c d J).ι X n i ≫ (across d p X Y f).f n ≫ (c d K).π Y n j =
      (c p J).ι X (n + delta d p) i ≫ f.f (n + delta d p) ≫ (c p K).π Y (n + delta d p) j := by
  rw [across_f,Category.assoc,Category.assoc,undo_π,
    ← Category.assoc,ι_go,zsmul_comp,comp_zsmul,comp_zsmul,
    smul_smul,← Units.val_mul,Int.units_mul_self,Units.val_one,one_smul]

lemma across_comp (Z : Faces B ⥤ C) (g : (c p K).cochain Y ⟶ (c p B).cochain Z) :
    across d p X Y f ≫ across d p Y Z g = across d p X Z (f ≫ g) := by
  unfold across
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp, Category.assoc]

def acrossHomotopy {f g : (c p J).cochain X ⟶ (c p K).cochain Y} (h : Homotopy f g) :
    Homotopy (across d p X Y f) (across d p X Y g) :=
  ((h.shift _).compRight _).compLeft _

variable {D : Type*} [Category* D] [Abelian D]
variable (F : C ⥤ D) [F.Additive]

abbrev send := F.mapHomologicalComplex (ComplexShape.up ℤ)

lemma isoQi {A B A' B' : CochainComplex D ℤ}
    (p : A ⟶ B) (q : A' ⟶ B') (a : A ≅ A') (b : B ≅ B')
    (s : p ≫ b.hom = a.hom ≫ q) (i : ℤ) (h : QuasiIsoAt q i) : QuasiIsoAt p i := by
  rw [← quasiIsoAt_iff_comp_right _ b.hom,s]
  infer_instance

lemma quasiIsoAt_across (i) (h : QuasiIsoAt ((send F).map f) (delta d p + i)) :
    QuasiIsoAt ((send F).map (across d p X Y f)) i := by
  have shifted : QuasiIsoAt (((send F).map f)⟦delta d p⟧') i :=
    (CochainComplex.quasiIsoAt_shift_iff _ _ _ _ rfl).mpr h
  have swapped : QuasiIsoAt ((send F).map (f⟦delta d p⟧')) i := by
    exact isoQi _ (((send F).map f)⟦delta d p⟧')
      (((send F).commShiftIso (delta d p)).app _) (((send F).commShiftIso (delta d p)).app _)
      ((send F).commShiftIso_hom_naturality f _) i shifted
  rw [across, Functor.map_comp, Functor.map_comp]
  infer_instance

end

variable {R : Type*} [Ring R] {S U V : Subring R}
variable (l : L ⊆ J) (b : B ⊆ J)
variable (X : Faces J ⥤ RawOver S)

abbrev cut := (simplexFaceMap l).functor ⋙ X

lemma res_π (n i) : (restr d l X).f n ≫ (c d L).π (cut l X) n i =
    (c d J).π X n (simplexFaceMap l i) :=
  ((simplexFaceMap l).offset d).res_π ..

lemma across_restr :
    across d p X (cut l X) (restr p l X) = restr d l X := by
  ext n : 1
  refine (c d L).π_ext (cut l X) fun j _ => ?_
  rw [across_f,Category.assoc,Category.assoc,undo_π,comp_zsmul,res_π,comp_zsmul]
  erw [go_π d p X n (simplexFaceMap l j),smul_smul,← Units.val_mul,Int.units_mul_self,Units.val_one,one_smul,res_π]

lemma quasiIsoAt {D : Type*} [Category* D] [Abelian D]
    (F : RawOver S ⥤ D) [F.Additive]
    (h : ∀ i, i < ↑L.card + p → QuasiIsoAt ((send F).map (restr p l X)) i)
    (i) (hi : i < ↑L.card + d) :
    QuasiIsoAt ((send F).map (restr d l X)) i := by
  rw [← across_restr d p]
  exact quasiIsoAt_across d p X (cut l X) (restr p l X) F i (h _ (by unfold delta; omega))

lemma factorization (h : Nonempty (Factorization p l b X U V)) :
    Nonempty (Factorization d l b X U V) := by
  obtain ⟨e⟩ := h
  refine ⟨across d p (cut l X) (cut b X) e.P, ?_, ?_⟩
  · rw [← across_restr d p l, ← across_restr d p b, across_comp]
    exact acrossHomotopy d p X (cut b X) e.homotopy
  · intro n i j k m
    rw [entry_across]
    exact e.factor _ _ _ _ _

end PathOffset
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
