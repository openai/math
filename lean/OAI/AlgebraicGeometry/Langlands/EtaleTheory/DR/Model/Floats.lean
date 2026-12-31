module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model.Boost
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.QC.FreeRank
public import OAI.NumberTheory.Langlands.AG.Finite

/-! Standard properness and application of Scale. Projective piece. -/

@[expose] public section

noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model

open CategoryTheory NumberTheory.Langlands.AG Space QC


variable [Grass.API]

lemma proper_rose {Z : Spc} {M : QC Z} (c : M ⟶ QC.unit Z) (h : M.IsFinite) :
    Proper (Rose.π c) :=
  (Rose.ideal c).closedImm_zeros.finiteMap.proper.comp (Grass.proper_π h _)

variable (K : Type) [Field K] (d : ℕ)

omit [Grass.API] in
lemma affine : IsAffine (Y K d) :=
  (AffSpace.affine_π ..).isAffine (by exact IsAffine.spec _)

lemma proper : Proper (π K d) :=
  proper_rose (c K d) (fun _ x => ((free_hasRank _ _).isBundle x).finite)

lemma p_proper : Proper (p K d) :=
  Grass.proper_π (M:=free _ (Fin d)) (fun _ x => ((free_hasRank _ _).isBundle x).finite) _

lemma p_smooth : Smooth (p K d) :=
  Grass.smooth_π ((free_hasRank ..).isBundle) _

omit [Grass.API] in
lemma qc_of_proper {X Z : Spc} [QcSepScheme Z] {f : X ⟶ Z} (h : Proper f) :
    QcSepScheme X :=
  .of_base h.finiteType.locallyFiniteType.representable h.finiteType.quasiCompact h.separated

lemma qc : QcSepScheme (B K d) := by
  have := (affine K d).qcSepScheme
  exact qc_of_proper (proper K d)

lemma projQC : QcSepScheme (E K d) := qc_of_proper (p_proper K d)

lemma stage : Stage K d where
  high_affine {n} w := by
    cases n
    · exact affine K d
    · have := qc K d
      have : QcSepScheme (scene K d).B.left := this
      exact ((deck K d).studio (fun _ => affine K d)).meet w

lemma printed : (scene K d).Printed := (stage K d).printed

lemma proj [Entree] : (ink K).Proj :=
  First.Stair.proj fun d pos => by
    have := projQC K d
    exact (stage K d).stair pos

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Model
