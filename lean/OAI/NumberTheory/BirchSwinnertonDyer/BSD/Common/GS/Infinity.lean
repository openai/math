module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Components
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Lie.Norm
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LieMap

/-!
# Archimedean Lie algebras and period lattices over number fields
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Common.GS

variable {K : Type} [Field K] [NumberField K] [Places K] (G : GS K)

abbrev archLie : Type :=
  ∀ v : IPlace K, G.LieOver v.Completion

abbrev archPts : Type :=
  ∀ v : IPlace K, G.pts v.Completion

def archDiagonal : G.Lie →ₗ[ℚ] G.archLie :=
  LinearMap.pi fun v => (G.lieExtend v.Completion).restrictScalars ℚ

@[simp] lemma archDiagonal_apply (x : G.Lie) (v : IPlace K) :
    G.archDiagonal x v = G.lieExtend v.Completion x := rfl

def expAt (v : IPlace K) : G.LieOver v.Completion →+ G.pts v.Completion :=
  letI := v.rclike
  G.expOver v.Completion

/-- Simultaneous exponential map. -/
def archExp : G.archLie →+ G.archPts where
  toFun x v := G.expAt v (x v)
  map_zero' := funext fun v => map_zero (G.expAt v)
  map_add' x y := funext fun v => map_add (G.expAt v) (x v) (y v)

@[simp] lemma archExp_apply (x : G.archLie) (v : IPlace K) :
    G.archExp x v = G.expAt v (x v) := rfl

/-- Global period lattice at infinity. -/
def archLattice : Submodule ℤ G.archLie :=
  LinearMap.ker G.archExp.toIntLinearMap

lemma mem_archLattice (x : G.archLie) :
    x ∈ G.archLattice ↔ G.archExp x = 0 := Iff.rfl

/-- Total component count at infinity. -/
def archComponents : ℕ := G.archExp.range.index

section

variable {G} {H : GS K}

def NatHom.onArchPts (u : G ⟶ H) : G.archPts →+ H.archPts where
  toFun x v := u.onPts _ (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

@[simp] lemma NatHom.onArchPts_apply (u : G ⟶ H) (x : G.archPts) (v : IPlace K) :
    u.onArchPts x v = u.onPts _ (x v) := rfl

def NatHom.onArchLie (u : G ⟶ H) : G.archLie →ₗ[ℝ] H.archLie where
  toFun x v := u.lieOver _ (x v)
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' r x := funext fun v => (u.lieOver v.Completion).map_smul_of_tower r (x v)

@[simp] lemma NatHom.onArchLie_apply (u : G ⟶ H) (x : G.archLie) (v : IPlace K) :
    u.onArchLie x v = u.lieOver _ (x v) := rfl

lemma NatHom.onArchLie_diagonal (u : G ⟶ H) (x : G.Lie) :
    u.onArchLie (G.archDiagonal x) = H.archDiagonal (u.lie x) :=
  funext fun _ => u.lieOver_lieExtend x

end

section Rat

variable (A : GS ℚ)

/-- Over ℚ, the archimedean Lie algebra is the real one. -/
def ratArchLie : A.archLie ≃ₗ[ℝ] A.LieOver ℝ :=
  LinearEquiv.funUnique Unit ℝ (A.LieOver ℝ)

lemma ratArchLie_apply (x : A.archLie) : A.ratArchLie x = x ratInf := rfl

def ratArchPts : A.archPts ≃+ A.pts ℝ :=
  AddEquiv.funUnique Unit (A.pts ℝ)

lemma ratArchPts_apply (x : A.archPts) : A.ratArchPts x = x ratInf := rfl

@[simp] lemma ratArchPts_archExp (x : A.archLie) :
    A.ratArchPts (A.archExp x) = A.expOver ℝ (A.ratArchLie x) := rfl

@[simp] lemma ratArchLie_archDiagonal (x : A.Lie) :
    A.ratArchLie (A.archDiagonal x) = A.lieExtend ℝ x := rfl

lemma ratArchLie_mem (x : A.archLie) :
    A.ratArchLie x ∈ A.realLattice ↔ x ∈ A.archLattice := by
  rw [mem_realLattice, mem_archLattice, ← ratArchPts_archExp, EmbeddingLike.map_eq_zero_iff]

lemma map_ratArchLie_archLattice :
    A.archLattice.map (A.ratArchLie.restrictScalars ℤ).toLinearMap = A.realLattice := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (A.ratArchLie_mem x).mpr hx
  · obtain ⟨x, rfl⟩ := A.ratArchLie.surjective y
    intro hy
    exact ⟨x, (A.ratArchLie_mem x).mp hy, rfl⟩

lemma archComponents_rat : A.archComponents = A.realComponents :=
  index_range_eq_of_equiv _ _ A.ratArchLie.toAddEquiv A.ratArchPts A.ratArchPts_archExp

end Rat

abbrev latticeAt (v : IPlace K) : Submodule ℤ (G.LieOver v.Completion) :=
  letI := v.rclike
  (G.bc (algebraMap K v.Completion)).lattice

abbrev componentsAt (v : IPlace K) : ℕ :=
  letI := v.rclike
  (G.bc (algebraMap K v.Completion)).numComponents

lemma archLattice_eq :
    G.archLattice = Submodule.pi Set.univ G.latticeAt := by
  ext x
  change G.archExp x = 0 ↔ ∀ v ∈ Set.univ, G.expAt v (x v) = 0
  rw [funext_iff]
  simp

lemma range_archExp :
    G.archExp.range = AddSubgroup.pi Set.univ (fun v => (G.expAt v).range) := by
  ext y
  change y ∈ Set.range (Pi.map fun v => G.expAt v) ↔ _
  rw [Set.range_piMap]
  rfl

lemma archComponents_eq [Fintype (IPlace K)] :
    G.archComponents = ∏ v, G.componentsAt v := by
  rw [archComponents, range_archExp, index_pi]
  rfl

end BSD.Common.GS

end OAI.NumberTheory.BirchSwinnertonDyer
