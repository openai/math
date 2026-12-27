module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Parcel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Reading
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Verse
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Rest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric.Overtone
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.LieShift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Action
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.HdrLaw

/-!
# The Betti comparison for the Fil coordinates
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
open _root_.CategoryTheory CategoryTheory Module Common P4 Log
open scoped _root_.Matrix ComplexConjugate

variable {C : Context} (P Q : Pool C) (A : AV ℚ)
local notation "B" => A.dual
local notation "Y" => A.dual.primary
local notation "X" => A.primary
local notation "T" => Primary.tate
local notation "U" => Raw.unit C.R.A

lemma blend (v : A.Lie) (x : A.cof.ι → ℂ) (h : A.per x = A.lieExtend ℂ v) :
    ∃ (a b : ℂ) (y z : A.cof.ι → ℂ), a + b = 1 ∧ a • y + b • z = x ∧
      (X).EvenCol y ∧ (X).EvenCol z ∧ A.per y = A.lieExtend ℂ v ∧ A.per z = A.lieExtend ℂ v := by
  let r := (X).mirror *ᵥ (fun i => conj (x i))
  have hr : A.per r = A.lieExtend ℂ v :=
    (A.emptyMotive.per_conj x).trans (by rw [h, GS.smul_lieExtend])
  have e (i) : conj (r i) = ((X).mirror *ᵥ x) i := by
    simp [r, Primary.mirror, Matrix.mulVec, dotProduct]
  have f : (X).mirror *ᵥ r = fun i => conj (x i) := by
    unfold r; rw [Matrix.mulVec_mulVec, Primary.mirror_sq, Matrix.one_mulVec]
    rfl
  have g (a b : ℂ) (h : conj a = b) : (X).EvenCol (a • x + b • r) := by
    subst b
    unfold Primary.EvenCol
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, f]
    funext i
    simp [e, add_comm]
  let a := (1 + Complex.I)/2
  let b := (1 - Complex.I)/2
  have s : a + b = 1 := by unfold a b; ring
  have star : conj a = b := by simp [a,b,map_ofNat,sub_eq_add_neg]
  refine ⟨a,b,b • x + a • r, a • x + b • r, s, ?_, g b a (by rw [← star, Complex.conj_conj]),
    g a b star, ?_, ?_⟩
  · have p : a*a + b*b = 0 := by unfold a b; linear_combination Complex.I_sq / 2
    have q : a*b + b*a = 1 := by unfold a b; linear_combination -Complex.I_sq / 2
    simp only [smul_add, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul, p, q, zero_smul, add_zero, one_smul]
  · rw [map_add, map_smul, map_smul, h, hr, ← add_smul, add_comm, s, one_smul]
  · rw [map_add, map_smul, map_smul, h, hr, ← add_smul, s, one_smul]

def readout (y : (B).cof.ι → ℂ) := Q.cRow X (fun i => chime A y (Pi.single i 1))

lemma combine (a b : ℂ) (y z) :
    readout Q A (a • y + b • z) =
      readout Q A y ≫ Q.cMass a + readout Q A z ≫ Q.cMass b := by
  unfold readout Pool.cRow
  rw [Preadditive.sum_comp, Preadditive.sum_comp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b, Q.cMass_add, Preadditive.comp_add,
    Category.assoc, Category.assoc, Q.cMass_mul, Q.cMass_mul]

variable {P Q A} (l : Lyric P Q A)
open Proj.Hom

lemma even (v : (B).Lie) (y : (B).cof.ι → ℂ)
    (h : (B).per y = (B).lieExtend ℂ v) (e : (Y).EvenCol y) :
    (l.row v).toReal = (Q.incF X).real ≫ readout Q A y := by
  apply ext_matrix
  have k : (l.row v).toReal.matrix =
      l.vibrato y * (Q.incF X).real.matrix := by
    refine l.row_at _ (C.R.paletteReal.live.crossUnion l.hd)
      ?_ ?_ v _ ?_ (P.cCol_over Y y)
    · exact fun _ _ => C.R.aAQ_mem_aqSupport.mpr ((Pool.shows_projF C Y).over P _ _)
    · exact fun _ _ => C.R.aAQ_mem_aqSupport.mpr ((Pool.shows_incF C X).over Q _ _)
    · exact (P.cCol_projJ (B).emptyMotive v y h).trans (P.lie_col_toReal _ _).symm
  rw [k, matrix_comp, readout, ← l.vibrato_eq e, Matrix.mul_assoc, ← matrix_comp, Category.comp_id]

lemma betti (v y) (hy : (B).per y = (B).lieExtend ℂ v) :
    (l.row v).toReal = (Q.incF X).real ≫ readout Q A y := by
  obtain ⟨a,b,y,z,s,rfl,g,k,h,h'⟩ := blend (B) v y hy
  rw [combine, Preadditive.comp_add, ← Category.assoc, ← l.even v y h g,
    ← Category.assoc (Q.incF X).real, ← l.even v z h' k,
    ← Preadditive.comp_add, ← Q.cMass_add, s, Q.cMass_one, Category.comp_id]

variable (C A)

public theorem solve :
    ∃ s : ∀ P : Pool C, Song P A,
      (∀ P, Reading P A (s P)) ∧
      (∀ w, C.R.W.plotAQ.Good (.basic 0) (fun P => ((s P).col w).matrix)) ∧
      (∀ u, C.R.W.plotAQ.Good (.basic 0) (fun P => ((s P).row u).matrix)) := by
  choose P h using fun Q : Pool C => Pool.exists_disjoint C Q.countable_supp
  let z (Q) : TwoPack.Duo C := ⟨P Q,Q,h Q⟩
  obtain ⟨l,r,c⟩ := concert C A
  exact ⟨fun Q => (l (z Q)).song, fun Q => (l (z Q)).plays (l (z Q)).betti,
    fun w => (c w).comp z, fun _ => (r _).comp z⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Lie.Grade.Lyric
