module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Beats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rope.Program
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Complex

/-!
# Projection in low degrees

At an apparent singleton there is no freedom: by the initial-entry
identity of the program the projection reads directly into the
new summand. In pair degree two (and beyond), it reads a small
family of centers and takes a sum. If the pair arises via a functor,
the two coefficients for each center are themselves the images
of two arrows; this allows depth control.

Correcting data on the two-center edge tests by a boundary
corrects the output by a boundary coming **just** from the
correction at vertex zero, read to the lane. We obtain this
identity from the pulse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral

open CategoryTheory Limits P3.Stars P3.Paired
open Rope (Sys Lines program)

variable {P : Rope.Config}
  {A B : Type*} [Category* A] [Category* B]
  {R : Sys P A}

open Rope (Center)

section Coefficients

variable [Preadditive A] {Z : ℤ → A} (L : Lines R Z)

/-- Readout to the old lane. -/
def hearOld (m : ℤ) (i : Center m) : R.cell 1 m i ⟶ Z (m-1) :=
  ∑ l, R.run ((program P).readOld m) i l ≫ L.give _ l

/-- Readout to the new lane. -/
def hearNew (m : ℤ) (i : Center m) : R.cell 1 m i ⟶ Z m :=
  ∑ l, R.run ((program P).readNew m) i l ≫ L.give _ l

lemma read_hear [HasBinaryBiproducts A] (m : ℤ) (i : Center m) :
    (program P).read L (std _) m i = biprod.lift (hearOld L m i) (hearNew L m i) :=
  BinSum.std_lift ..

lemma hearOld_one : hearOld L 1 Rope.first = 0 :=
  by
    have : IsEmpty (Center (1-1)) := inferInstanceAs (IsEmpty (Center 0))
    rw [hearOld, Fintype.sum_empty]

lemma hearNew_one (hs : (program P).Sound R) :
    hearNew L 1 Rope.first = R.arr (P.cellShrink (Nat.zero_le 1) 1 Rope.first).le ≫ L.give _ _ := by
  rw [hearNew, Fintype.sum_unique, Subsingleton.elim default Rope.first, hs.initial]

lemma read_one [HasBinaryBiproducts A] (hs : (program P).Sound R) :
    (program P).read L (std _) 1 Rope.first =
      R.arr (P.cellShrink (Nat.zero_le 1) 1 Rope.first).le ≫
      L.give _ _ ≫ (biprod.inr : _ ⟶ Z (1-1) ⊞ Z 1) := by
  rw [read_hear, hearOld_one, hearNew_one L hs]
  apply biprod.hom_ext <;> simp

variable [Preadditive B] (H : A ⥤ B) [H.Additive]

lemma hearOld_map (m : ℤ) (i : Center m) :
    hearOld (L.map H) m i = H.map (hearOld L m i) := by
  simp_rw [hearOld, H.map_sum, H.map_comp, R.map_run]
  rfl

lemma hearNew_map (m : ℤ) (i : Center m) :
    hearNew (L.map H) m i = H.map (hearNew L m i) := by
  simp_rw [hearNew, H.map_sum, H.map_comp, R.map_run]
  rfl

end Coefficients

/-- The singleton read in degree one. -/
abbrev tip (P : Rope.Config) := P.cell 0 1 Rope.first

section Shape

abbrev other (P : Rope.Config) := P.second

/-- Edge tests used by the projection. -/
abbrev edge (P : Rope.Config) := P.cell 1 2

lemma tip_face : (tip P).val.face = {0} := by
  change Relay.initial 1 = _
  decide
lemma other_face : (other P).val.face = {1} := by rfl
lemma edge_face (i) : (edge P i).val.face = {0,1} := by
  change Relay.initial 2 = _
  decide

lemma vertex_le {ι G : Type} [Group G] {a b : Aster ι G} {i}
    (ha : a.face = {i}) (hb : i ∈ b.face) : a ≤ b := by
  have h : a.face ⊆ b.face := ha.symm ▸ Finset.singleton_subset_iff.mpr hb
  refine ⟨h, fun _ t => ⟨fun _ l => t.1 _ (h l), fun _ l => (l.2 ?_).elim⟩⟩
  have on : ∀ x ∈ a.face, x = i := by simp [ha]
  exact (on _ l.1).trans (on _ a.root_mem).symm

end Shape

section To

variable [Preadditive A] [HasBinaryBiproducts A] {Z : ℤ → A} (L : Lines R Z)

def tipTo : R.obj (tip P) ⟶ Z 0 ⊞ Z 1 :=
  L.give 1 Rope.first ≫ biprod.inr

def edgeTo (i : Center 2) : R.obj (edge P i) ⟶ Z 1 ⊞ Z 2 :=
  biprod.lift (hearOld L 2 i) (hearNew L 2 i)

/-- Vertex differential (#greater, vertices listed in increasing order). -/
def tipDiff {U : A} (a : U ⟶ R.obj (tip P)) (b : U ⟶ R.obj (other P)) (i) :
    U ⟶ R.obj (edge P i) :=
  a ≫ R.arr (P.left i) - b ≫ R.arr (P.right i)

variable [Preadditive B] [HasBinaryBiproducts B] (H : A ⥤ B) [H.Additive]

omit [HasBinaryBiproducts A] in
lemma edgeTo_map (i) :
    edgeTo (L.map H) i =
      biprod.lift (H.map (hearOld L 2 i)) (H.map (hearNew L 2 i)) := by
  rw [edgeTo, hearOld_map, hearNew_map]
  rfl

end To

/-- The sums distribute through boundaries. -/
def SendsBoundaries [Preadditive A] [HasBinaryBiproducts A] (Y : Pair A ℤ) (L : Lines R Y.R) : Prop :=
  ∀ {U} (a : U ⟶ R.obj (tip P)) (b : U ⟶ R.obj (other P)),
    (∑ i, tipDiff a b i ≫ edgeTo L i) = a ≫ tipTo L ≫ Y.complex.d 1 2

variable [Preadditive A] [HasBinaryBiproducts A]
open Rope (first)

private lemma edge_sum {Z : ℤ → A} (L : Lines R Z)
    {U : A} (v : ∀ i, U ⟶ R.obj (edge P i)) :
    ∑ i, v i ≫ edgeTo L i = biprod.lift
      ((∑ i, v i ≫ R.run (program P).readTwo i first) ≫ L.give 1 first)
      (∑ j, (∑ i, v i ≫ R.run ((program P).readNew 2) i j) ≫ L.give 2 j) := by
  have k (i) : hearOld L 2 i = R.run (program P).readTwo i first ≫ L.give 1 first := by
    change ∑ j, R.run (program P).readTwo i j ≫ L.give 1 j = _
    rw [Fintype.sum_unique]
    rfl
  apply biprod.hom_ext
  · simp_rw [Preadditive.sum_comp,edgeTo,Category.assoc,biprod.lift_fst,k]
  · simp_rw [Preadditive.sum_comp,edgeTo,Category.assoc,biprod.lift_snd,
      hearNew, Preadditive.comp_sum]
    exact Finset.sum_comm

private lemma inr_d (Y : Pair A ℤ) :
    biprod.inr ≫ Y.complex.d 1 2 = biprod.lift (Y.blocks.p 1) (Y.blocks.c 1) := by
  erw [Pair.complex_d Y 1]
  change (std Y.R 1).inr ≫ _ = _
  erw [Blocks.d,Blocks.block',BinSum.inr_mat]
  change (std Y.R 2).lift (Y.blocks.p 1 ≫ 𝟙 _) (Y.blocks.c 1 ≫ 𝟙 _) = _
  erw [Category.comp_id,Category.comp_id]
  exact BinSum.std_lift ..

theorem sends {Y : Pair A ℤ} {L : Lines R Y.R} (r : (program P).Realizes Y L)
    (w : (program P).Pulse R) : SendsBoundaries Y L := by
  have left : ∑ i, R.arr (P.left i) ≫ edgeTo L i = tipTo L ≫ Y.complex.d 1 2 := by
    erw [edge_sum L (fun i => R.arr (P.left i)),w.left_p,tipTo,Category.assoc,
      inr_d,r.blocks]
    apply biprod.hom_ext
    · erw [biprod.lift_fst,Category.assoc,biprod.lift_fst]
      exact (w.give_p r.fits).symm
    · erw [biprod.lift_snd,Category.assoc,biprod.lift_snd]
      simp_rw [w.left_c]
      exact (w.give_c r.fits).symm
  have right : ∑ i, R.arr (P.right i) ≫ edgeTo L i = 0 := by
    rw [edge_sum L (fun i => R.arr (P.right i)),w.right_p]
    simp_rw [w.right_c]
    apply biprod.hom_ext <;> simp
  intro U a b
  simp_rw [tipDiff, Preadditive.sub_comp,Category.assoc]
  rw [Finset.sum_sub_distrib, ← Preadditive.comp_sum, ← Preadditive.comp_sum,
    left,right,comp_zero,sub_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spiral
