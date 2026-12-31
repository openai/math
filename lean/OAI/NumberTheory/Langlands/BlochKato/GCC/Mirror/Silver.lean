module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Mirror.Paste
public import OAI.NumberTheory.Langlands.FRep.Continuous
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Matrix.Vec
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRep.FRepOp

/-!
Silvery criterion: tensor root.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Mirror

open _root_.Matrix
open scoped Kronecker

section

variable {G : Type} [Group G] {k : Type} [Field k] {I J : Type}
variable {X Y : FRep k G} (b : Module.Basis I k X) (c : Module.Basis J k Y)

def tb : Module.Basis (I × J) k (X.tensor Y) := b.tensorProduct c

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def db : Module.Basis I k X.dual := b.dualBasis

lemma db_matrix (g : G) :
    X.dual.toMatrix (db b) g = (X.toMatrix b g⁻¹)ᵀ :=
  LinearMap.toMatrix_transpose _

lemma tb_matrix (g : G) :
    (X.tensor Y).toMatrix (tb b c) g = X.toMatrix b g ⊗ₖ Y.toMatrix c g :=
  TensorProduct.toMatrix_map ..

end

open _root_.Matrix Filter Topology

variable [PeriodRings] {p : ℕ} [Fact p.Prime]
variable {G : Type} [Group G] [TopologicalSpace G]

variable {X : FRep (QpBar p) G} (r : Mirror p G)
variable {I : Type} [Fintype I] [DecidableEq I]
variable (b : Module.Basis I (QpBar p) X) (σ : Gp p)

section
omit [TopologicalSpace G]

lemma db_show (g : G) :
    showAt (db b) σ g = (showAt b σ g⁻¹)ᵀ := by
  change (X.dual.toMatrix (db b) g).map (see σ) = _
  rw [db_matrix]
  rfl

lemma end_show (g : G) :
    showAt (tb (db b) b) σ g = (showAt b σ g⁻¹)ᵀ ⊗ₖ showAt b σ g := by
  change ((X.dual.tensor X).toMatrix _ _).map (see σ) = _
  rw [tb_matrix, db_matrix]
  exact Matrix.ext fun _ _ => map_mul (see σ) _ _

end

variable [PeriodRingFacts]

lemma mild_show (h : X.IsContinuous) : Mild (showAt b σ) := by
  refine ⟨map_one _, showAt_level b σ, fun i j => ?_⟩
  change Continuous (fun g => BdR.coeff p 0 (algebraMap _ _ (σ • (X.toMatrix b g i j))))
  simp_rw [BdR.coeff_bar]
  simp_rw [Algebra.algebraMap_eq_smul_one]
  exact ((continuous_const (y := σ)).smul ((h.matrix b).matrix_elem i j)).smul
    (continuous_const (y := (1 : Cp p)))

lemma silver (h : (X.dual.tensor X).DRAdmissible r.i) :
    Submodule.span (BdR p) {A | r.Steady (showAt b σ) A} = ⊤ := by
  obtain ⟨Y, u, c⟩ := r.clear_of_dr (tb (db b) b) σ h
  let a k : Sq p I := of fun i j => Y (j, i) k
  have ha k : r.Steady (showAt b σ) (a k) := by
    filter_upwards [c] with g hg
    let D := (a k).map (r.op g)
    have eq : showAt (tb (db b) b) σ g *ᵥ D.vec = (a k).vec := funext fun i => congrArg (· i k) hg
    rw [end_show, kronecker_mulVec_vec, transpose_transpose, vec_inj] at eq
    nth_rw 2 [← eq]
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  apply top_unique
  intro A _
  obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.mpr u A.vec
  have eq : A = ∑ k, v k • a k := Matrix.ext fun i j => by
    rw [Matrix.sum_apply]
    exact (congrFun hv (j, i)).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  rw [eq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (ha k))

variable [Nonempty I] [IsTopologicalGroup G] {d : ℕ} {Y : FRep (QpBar p) G}

/-- Local tensor root criterion. -/
lemma root (t : Module.Basis (Fin d → I) (QpBar p) Y)
    (hi : Function.Injective r.i) (hd : 0 < d) (mt : ∀ g, Y.toMatrix t g = fan d (X.toMatrix b g))
    (h : X.IsContinuous) (he : (X.linHom X).DRAdmissible r.i) (hy : Y.DRAdmissible r.i)
    (edge : ∀ τ, Top (Y.htLabels r.i τ) ∨ Top (Y.dual.htLabels r.i τ)) :
    X.DRAdmissible r.i := by
  have ee := he.iso (X.dual_tensor_hom X).symm
  apply r.dr_of_clear b hi
  intro σ
  have eq : ⇑(showAt t σ) = fun g => fan d (showAt b σ g) := by
    funext g
    change (Y.toMatrix t g).map (see σ) = _
    rw [mt, fan_map]
    rfl
  rcases edge (r.spot σ) with w|w
  · refine rescue hd (fun g => (Group.isUnit g).map (showAt b σ))
      (mild_show b σ h) (r.silver b σ ee) ?_
    rw [← eq]
    exact r.sharp_of_top t σ hy w
  · have ed : (X.dual.dual.tensor X.dual).DRAdmissible r.i :=
      ee.iso ((X.dual.tensor_comm X).trans (X.dual_dual.symm.tensor (.refl _)))
    suffices r.Clear (showAt (db b) σ) from this.dual fun g => by
      rw [db_show, ← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one]
    refine rescue hd (fun g => (Group.isUnit g).map (showAt (db b) σ))
      (mild_show (db b) σ h.dual) (r.silver (db b) σ ed) ?_
    have edq : ⇑(showAt (db t) σ) = fun g => fan d (showAt (db b) σ g) := by
      funext g
      rw [db_show, db_show, eq, fan_transpose]
    rw [← edq]
    exact r.sharp_of_top (db t) σ (hy.dual r.isOpen.isOpen_range) w

end Mirror
end OAI.NumberTheory.Langlands.BlochKato.GCC
