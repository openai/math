module

public import OAI.NumberTheory.Langlands.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSlice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Rat

/-!
# Based slice

Restricting to based objects preserves fullness; the resulting arithmetic
is trimmed and `Basy` (generated rationally by neutrals).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

class Basy (R : Arith) : Prop extends R.NeutralTensor where
  rat : R.nRat.toAF.SubquotDense

variable {R : Arith}

theorem Basy.based [R.Basy] (X : R.C) : Based X := by
  obtain ⟨Y,p,h,e⟩ := R.cover' X
  exact ⟨Y,⟨h⟩,Basy.rat _,p,e⟩

theorem Basy.gen [R.Basy] [R.Trimmed] : R.nGen.SubquotDense := by
  intro P
  obtain ⟨A,U,p,e⟩ := Trimmed.generated P
  exact ((((Basy.based A.obj).generic.of_epi A.iso.hom_epic).of_mono U.incl_monic).of_epi e)

variable [R.NeutralTensor]

theorem unbase_slice : R.unbase.Slice := ⟨unbase_sub, unbase_subG⟩

theorem unbase_strong : R.unbase.Strong := unbase_slice.strong

theorem unbase_full_rat : R.unbase.ratAF.Full :=
  unbase_slice.cutExact.full_rat unbase_fullG

instance : R.based.NeutralTensor := unbase_slice.neutralTensor

instance {R : Arith} [R.Full] : R.based.Full := unbase_slice.full

@[instance_reducible] def toBasedN (X : R.N) : R.based.N :=
  ⟨(R.ofN X).basedLift (Based.neutral X), (unbase_slice.neutral _).mp <| by
    rw [Bundle.unbase_basedLift]; exact R.neutral_ofN X⟩

@[simp] theorem unbase_ofN (X : R.N) :
    R.unbase.bundle (R.based.ofN (toBasedN X)) = R.ofN X :=
  Bundle.unbase_basedLift ..

theorem unbase_surj_rat (A : R.RatCat) (h : R.nRat.Covered A) :
    ∃ A', R.unbase.ratAF A' = A :=
  ⟨_, Bundle.unbase_basedLift A ((Based.bundle_iff A).mpr h)⟩

private theorem pull_cover (A : R.based.RatCat) : R.based.nRat.Covered A := by
  let B : R.Bundle := R.unbase.ratAF A
  have h := (Based.bundle_iff B).mp (unbase_based (Bundle.obj A))
  obtain ⟨X,Z,i,p,m,e⟩ := h
  obtain ⟨Z,rfl⟩ := unbase_surj_rat Z ((R.nRat.covered X).of_mono m)
  have g : R.nRat X = R.unbase.ratAF (R.based.nRat (toBasedN X)) := (unbase_ofN X).symm
  revert m; revert i
  rw [g]
  intro i m
  obtain ⟨j,rfl⟩ := unbase_full_rat i
  obtain ⟨q,rfl⟩ := unbase_full_rat p
  exact ⟨_,Z,j,q,m,e⟩

instance : R.based.Basy where
  rat := pull_cover

instance : R.based.Trimmed where
  generated := by
    rintro ⟨P,X,Z,i,p,m,e⟩
    let A := R.based.ofN (toBasedN X)
    let T : R.based.G := ⟨Z,(R.nGenT.covered X).of_mono m⟩
    let j : Mor T A.gen := i
    have k : j.Monic := m
    have d := j.range.incl_monic.iso k j.range.range_incl
    exact ⟨A,j.range,d.hom ≫ₐ p,d.hom_epic.seq e⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
