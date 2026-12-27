module
public import OAI.NumberTheory.BirchSwinnertonDyer.Matrix.MatrixSplitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.MatRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.H1
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Strict
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Extension of a matrix representation by a cocycle

These will be used locally as the probe extensions, in the effective
calculation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open CategoryTheory Common
open scoped _root_.Matrix

variable {R S G H ι : Type}
  [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Fintype ι] [DecidableEq ι]

/-- Data for an extension by one column with fixed splitting. -/
structure Springlet (X : MatRep R G ι) where
  z : X.toCRep.Z1

namespace Springlet

variable {X : MatRep R G ι} (s : Springlet X)

def col (g : G) : Matrix ι Unit R :=
  Matrix.of (fun i _ => s.z g i)

lemma col_one : s.col 1 = 0 := by
  ext; rw [col, s.z.one]; rfl

lemma col_mul (g h : G) : s.col (g*h) = X.act g * s.col h + s.col g := by
  rw [add_comm]
  ext; rw [col, s.z.mul]; rfl

lemma continuous_col : Continuous s.col :=
  continuous_matrix fun i _ => (continuous_apply i).comp s.z.continuous


/-- Extension. -/
def E : MatRep R G (ι ⊕ Unit) where
  act := {
    toFun g := Matrix.fromBlocks (X.act g) (s.col g) 0 1
    map_one' := by rw [map_one,col_one,Matrix.fromBlocks_one]
    map_mul' _ _ := by simp [col_mul,Matrix.fromBlocks_multiply]
  }
  continuous_act := X.continuous_act.matrix_fromBlocks s.continuous_col
    continuous_const continuous_const

lemma act (g : G) :
    s.E.act g = Matrix.fromBlocks (X.act g) (s.col g) 0 1 := rfl

lemma inj : X.IsEquivariant s.E (.fromRows 1 0) := by
  intro g
  simp [act, Matrix.fromBlocks_mul_fromRows, Matrix.fromRows_mul]

lemma proj : s.E.IsEquivariant (.triv R G Unit) (.fromCols 0 1) := by
  intro g
  simp [act, Matrix.fromCols_mul_fromBlocks, MatRep.triv_act]

lemma inj_apply (x : ι → R) : s.inj.hom x = Sum.elim x 0 := by
  change Matrix.fromRows 1 0 *ᵥ x = _
  simp

lemma proj_apply (x : ι ⊕ Unit → R) : s.proj.hom x = (x ∘ Sum.inr) := by
  change Matrix.fromCols 0 1 *ᵥ x = _
  simp


/-- Last vector. -/
def lift : s.E.toCRep := Pi.single (.inr ()) 1

lemma proj_lift : s.proj.hom s.lift = fun _ => 1 := by
  rw [proj_apply]; funext i; simp [lift]

lemma diff (g : G) :
    s.E.toCRep.ρ g s.lift - s.lift = s.inj.hom (s.z g) := by
  rw [inj_apply, MatRep.toCRep_ρ_apply,lift,Matrix.mulVec_single_one,act]
  funext i
  cases i <;> simp [col]


def res (ρ : H →ₜ* G) : Springlet (X.res ρ) where
  z := .mk (fun h => s.z (ρ h)) (s.z.continuous.comp ρ.continuous) (by
    intro g h; rw [map_mul]; exact s.z.mul ..)

lemma res_z (ρ : H →ₜ* G) (h : H) : (s.res ρ).z h = s.z (ρ h) := rfl

lemma E_res (ρ : H →ₜ* G) : (s.res ρ).E = s.E.res ρ := rfl

variable (φ : R →+* S) (hφ : Continuous φ)

def map : Springlet (X.map φ hφ) where
  z := .mk (fun g => φ ∘ s.z g)
    (continuous_pi fun _ => hφ.comp ((continuous_apply _).comp s.z.continuous))
    (by
      intro g h
      rw [s.z.mul]
      ext i
      simp [MatRep.map_act, Matrix.mulVec, dotProduct])

lemma map_z (g : G) : (s.map φ hφ).z g = φ ∘ s.z g := rfl

lemma E_map : (s.map φ hφ).E = s.E.map φ hφ := by
  apply MatRep.ext
  intro g
  rw [act, MatRep.map_act, MatRep.map_act, act, Matrix.fromBlocks_map,
    Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.map_zero φ (map_zero φ)]
  rfl


end Springlet

lemma MatRep.IsEquivariant.strictSES
    {κ ν : Type} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]
    {X : MatRep R G ι} {Y : MatRep R G κ} {Z : MatRep R G ν}
    {f : Matrix κ ι R} {g : Matrix ν κ R}
    (hf : X.IsEquivariant Y f) (hg : Y.IsEquivariant Z g) (e : Matrix.Splitting f g) :
    CRep.StrictSES hf.hom hg.hom where
  injective := e.injective
  exact := e.exact_iff
  inducing := by
    let r : Y.toCRep → X.toCRep := e.r.mulVec
    have hc : Continuous r := continuous_const.matrix_mulVec continuous_id'
    have hr : Function.LeftInverse r hf.hom := by
      intro x; change e.r *ᵥ f *ᵥ x = _; simp
    exact .of_comp hf.hom.cont hc (hr.id ▸ .id)
  split := by
    refine ⟨⟨e.s.mulVec, continuous_const.matrix_mulVec continuous_id'⟩, ?_⟩
    intro x; change g *ᵥ e.s *ᵥ x = _; simp

lemma Springlet.ses {X : MatRep R G ι} (s : Springlet X) :
    CRep.StrictSES s.inj.hom s.proj.hom :=
  s.inj.strictSES s.proj (.standard ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
