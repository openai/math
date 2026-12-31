module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.Key.KeyAtom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual.KeyTheta
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Basic

/-!
# Positioning actual elliptic points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual

open _root_.CategoryTheory AG

variable {k l : Type} [Field k] [Field l]

open ED Sites Retune

/-- The canonical retag by σ, using the AG implementation. -/
def retagOf (σ : k ≃+* l) : Retag k l where
  equiv := σ
  alg S := inferInstanceAs (Algebra l (restrictAlg σ.symm.toRingHom S.unop))
  align S c := by
    change algebraMap k S.unop (σ.symm (σ c)) = _
    rw [σ.symm_apply_apply]

theorem retagOf_equiv (e : Retag k l) : retagOf e.equiv = e :=
  Retag.ext rfl

variable [Algebra K0 k] [Algebra K0 l]

open scoped Classical in
/-- The relative orientation bit. -/
def changeSign (σ : k ≃+* l) : Bool :=
  if σ (algebraMap K0 k K0.I) = algebraMap K0 l K0.I then false else true

lemma changeSign_false (σ : k ≃+* l) :
    changeSign σ = false ↔ σ (algebraMap K0 k K0.I) = algebraMap K0 l K0.I := by
  simp [changeSign]

variable [Curve] [OriginData] [CurveLaw] [IsAlgClosed k] [IsAlgClosed l]

def tune (σ : k ≃+* l) (w : Key σ.symm) : Tune (retagOf σ) (changeSign σ) where
  pi := w.pi
  i x := by
    unfold changeSign
    split
    · rename_i h
      exact w.pi_i x (by rw [← h, σ.symm_apply_apply])
    · rename_i h
      exact w.pi_i_neg x fun e => h (by rw [e, σ.apply_symm_apply])
  lcq := w.pi_lcq
  map := w.pi_map
  atoms a := by
    obtain ⟨b,rfl⟩ := w.surjective_atom a
    exact ⟨b, fun f => w.atom_coord b f _ _⟩
  atoms' b := ⟨w.atom b, fun f => w.atom_coord b f _ _⟩
  theta f := w.theta_coord f _ _

theorem tune_pi (σ : k ≃+* l) (w : Key σ.symm) (R : CommAlgCat.{0} k) (x : Ek k R) :
    (tune σ w).pi R (RPt.of x) = RPt.of (w.app R x) :=
  w.pi_of x

/-- Every retag admits a comparison of actual point data. -/
theorem tune_nonempty [MirrorLaw] (e : Retag k l) :
    Nonempty (Tune e (changeSign e.equiv)) := by
  rw [← retagOf_equiv e]
  obtain ⟨w⟩ := Key.nonempty e.equiv.symm
  exact ⟨tune _ w⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Actual
