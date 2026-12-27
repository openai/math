module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Graph
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Complex
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.CM
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Eventide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Crosswind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.ScopeImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.JetLaws

/-!
# Scalar identification by CM

We have two bona fide complex structures for a simple bead:

* graph, constructed in Graph;
* cMass, using the sector scalar theory. At i, cMass is arithmetic:
  `alpha i`.

We identify them using the CM endomorphism of Y. On J, it equals
the arithmetic operator lifted from the unary interpolation at i:
check at 5, then compare at infinity.
-/

noncomputable section

/-! ## Interpolation operators on D and J -/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Common.Hodge P2 Log Proj.Hom
variable {C : Context} (B : Bead C) (V : Primary) (z : Qbar) {τ : ℕ}

/-- Lifted interpolation scalar on D. -/
abbrev liftedD (τ : ℕ) : (B.D V τ).rational ⟶ (B.D V τ).rational :=
  B.liftedW (B.upper V) z τ

lemma lifted_asc (ht : Small τ) :
    (B.asc V τ).rational ≫ B.liftedD V z τ =
    B.liftedW (plus V B.lo) z τ ≫ (B.asc V τ).rational := by
  rw [liftedD, liftedW, liftedW, Linear.comp_smul, Linear.smul_comp,
    B.enactW_asc ht (B.tune_fit _)]

def liftedJ : (B.J V).rational ⟶ (B.J V).rational :=
  (B.incJ V).rational ≫ B.liftedD V z 1 ≫ (B.projJ V).rational

lemma lifted_projJ :
    B.liftedD V z 1 ≫ (B.projJ V).rational =
    (B.projJ V).rational ≫ B.liftedJ V z := by
  have t : (B.incF V).rational ≫ B.liftedD V z 1 ≫ (B.projJ V).rational = 0 := by
    rw [← lift_asc, rational_comp, Category.assoc, ← Category.assoc _ (B.liftedD ..),
      B.lifted_asc V z (.inl rfl)]
    rw [Category.assoc, ← rational_comp, asc_projJ, rational_zero,
      Limits.comp_zero, Limits.comp_zero]
  rw [← Category.id_comp (B.liftedD V z 1 ≫ _), ← rational_id,
    ← (B.bipro V).sum, rational_add, Preadditive.add_comp, rational_comp, rational_comp,
    Category.assoc, t, Limits.comp_zero, zero_add, Category.assoc, liftedJ]

lemma col_liftedD (ht : Small τ) (p : Nat.Primes) (x : V.dR p) :
    (B.jetD V p τ).col x ≫ (B.liftedD V z τ).toFinite p =
    (B.lifted z τ).toFinite p ≫ (B.jetD V p τ).col x := by
  apply Realization.ncancel (Scale.pos z)
  rw [← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,
    ← toFinite_nsmul, ← toFinite_nsmul, factor_lifted, liftedD, factor_liftedW]
  exact B.col_enactD V ht p (B.tune_fit _) x

lemma toReal_nsmul {R : Realization} {X Y : Raw R.W.AQ} (f : X ⟶ Y) (n : ℕ) :
    (n • f).toReal = n • f.toReal :=
  (Raw.baseChange _).map_nsmul

lemma liftedD_psi (ht : Small τ) (i : V.obj.ι) :
    (B.liftedD V z τ).toReal ≫ B.psi V i τ =
    B.psi V i τ ≫ (B.lifted z τ).toReal := by
  apply Realization.ncancel (Scale.pos z)
  rw [← Preadditive.nsmul_comp, ← Preadditive.comp_nsmul,
    ← toReal_nsmul, ← toReal_nsmul, factor_lifted, liftedD, factor_liftedW]
  exact enactD_psi V (B.tone _) ht i

end BSD.P4.Bead

/-! ## CM comparison -/

namespace BSD.P4.Bead
open _root_.CategoryTheory CategoryTheory Common Log Common.Hodge Proj.Hom
open scoped _root_.Matrix

variable {C : Context} (B : Bead C)

lemma compare_I (V : Primary) (φ : V.obj.GeoMap V.obj) (p : Nat.Primes)
    (h : ∀ x : V.dR p, ∃ y : V.dR p, V.tan p y = V.tan p x ∧
      φ.DRFormula x (fun _ : Unit => iQbar) (fun _ => y)) :
    B.liftedJ V iQbar = (B.jmap V V φ).rational := by
  have split : (B.incJ V).rational ≫ (B.projJ V).rational = 𝟙 _ := by
    rw [← rational_comp, (B.bipro V).jp, rational_id]
  have : Epi (B.projJ V).rational := by
    constructor; intro _ f _ e; rw [← Category.id_comp f, ← split, Category.assoc, e,
      ← Category.assoc, split, Category.id_comp]
  rw [← cancel_epi (B.projJ V).rational, ← lifted_projJ,
    ← rational_comp, proj_jmap, rational_comp]
  apply toFinite_inj p
  rw [toFinite_comp, toFinite_comp, rational_toFinite, rational_toFinite]
  refine (B.jetD V p).col_ext fun x => ?_
  obtain ⟨y,hy,e⟩ := h x
  rw [← Category.assoc, ← Category.assoc, B.col_liftedD V _ (.inl rfl), lifted_simple,
    B.jetD_dmap V V _ _ _ _ _ e, Fintype.sum_unique, Category.assoc, Category.assoc,
    jetD_projJ, jetD_projJ, hy]

def operand (z : ℂ) : B.S.real ⟶ (B.D Y.letter).real :=
  B.cCol Y.letter (fun i => (Y.period.symm z i : ℂ))

lemma operand_psi (z : ℂ) (i) :
    B.operand z ≫ B.psi Y.letter i = Y.period.symm z i • (𝟙 _) := by
  rw [operand, cCol_psi, B.cMass_real (.inl rfl)]

lemma operand_stamp (z : ℂ) :
    B.operand z ≫ (B.projJ Y.letter).real = B.stampY z := by
  simp only [operand, cCol, B.cMass_real (.inl rfl), Linear.smul_comp,
    Category.id_comp, Preadditive.sum_comp, stampY_apply, register]

lemma operand_cm (φ : Y.letter.obj.GeoMap Y.letter.obj)
    (h : ∀ γ : ArchSector, φ.conj γ.gal = φ.matrix)
    (hp : φ.matrix.castInt ℝ *ᵥ Y.period.symm 1 = Y.period.symm Complex.I) :
    B.operand 1 ≫ (B.dmap Y.letter Y.letter φ).real = B.operand Complex.I := by
  refine B.psi_ext Y.letter fun i => ?_
  rw [operand_psi, Category.assoc, B.dmap_psi_gauss _ _ _ h, ← hp]
  simp only [Preadditive.comp_sum, Preadditive.comp_zsmul, operand_psi,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul]
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

lemma operand_lifted :
    B.operand 1 ≫ (B.liftedD Y.letter iQbar 1).toReal = B.cMass Complex.I ≫ B.operand 1 := by
  have e : ArchSector.eval iQbar = .const _ Complex.I := by ext γ; exact γ.emb_I
  refine B.psi_ext Y.letter fun i => ?_
  rw [Category.assoc, B.liftedD_psi _ _ (.inl rfl), ← alpha_simple,
    toReal, ← theta_eval, e, ← Category.assoc, operand_psi, Category.assoc, operand_psi,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]
  rfl

attribute [local instance] stampY_iso

lemma rational_toReal {R : P2.Realization} {X Y : Raw R.A} (f : X ⟶ Y) :
    f.rational.toReal = f.real := rfl

lemma graph_i : B.graph Complex.I = B.cMass Complex.I := by
  obtain ⟨φ,h,hp,dr⟩ := Y.cm ⟨5, Nat.prime_five⟩
  have through : B.liftedD Y.letter iQbar 1 ≫ (B.projJ Y.letter).rational =
      (B.dmap _ _ φ).rational ≫ (B.projJ Y.letter).rational := by
    rw [lifted_projJ, B.compare_I _ φ _ dr, ← rational_comp, proj_jmap, rational_comp]
  have r := congrArg toReal through
  rw [toReal_comp, toReal_comp, rational_toReal, rational_toReal] at r
  rw [← cancel_mono (B.stampY 1), graph_stampY_one, ← operand_stamp, ← operand_stamp,
    ← B.operand_cm φ h hp, Category.assoc, ← r,
    ← Category.assoc, operand_lifted, Category.assoc]

public theorem ScalarImpl.graph_eq (z : ℂ) : B.graph z = B.cMass z := by
  have e : z.re • (1:ℂ) + z.im • Complex.I = z := by simp [Complex.real_smul]
  rw [← e, graph_add, cMass_add, graph_smul, graph_smul,
    cMass_smul, cMass_smul, graph_one, B.cMass_one (.inl rfl), graph_i]

end BSD.P4.Bead

end OAI.NumberTheory.BirchSwinnertonDyer
