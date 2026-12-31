module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.Seeds
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic.RealBackward
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Generation of the geometric tensor action
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic

open AG LatticeModifications Step
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {A B C A' B' : Word n E}

variable [BM (Space k)] [Biv (Space k)] [CorrMatrix p k n E] [ChainOrientation p k n E]
  [CorrMatrixLaws p k n E]

section
variable [NeZero n] [ChainOrientationLaws p k n E] [PairProper p k n E]

theorem Built.inImage (seed : Seeds p k n E) {f : Mat A B ℚ}
    (hf : Built f) : InImage p k f := by
  induction hf with
  | zero => exact ⟨_, realizes_zero⟩
  | add _ _ h k' =>
    obtain ⟨_, ha⟩ := h
    obtain ⟨_, hb⟩ := k'
    exact ⟨_, ha.add hb⟩
  | smul c _ h =>
    obtain ⟨_, ha⟩ := h
    exact ⟨_, ha.smul _⟩
  | one => exact ⟨_, realizes_id⟩
  | mul _ _ h k' =>
    obtain ⟨_, ha⟩ := h
    obtain ⟨_, hb⟩ := k'
    exact ⟨_, hb.thenCorr ha⟩
  | tensor _ _ h k' =>
    obtain ⟨_, ha⟩ := h
    obtain ⟨_, hb⟩ := k'
    exact ⟨_, ha.tensor hb⟩
  | transpose hg h =>
    obtain ⟨_, ha⟩ := h
    exact ⟨_, ha.transpose' (hg.intertwines _)⟩
  | swap => exact seed.swap ..
  | cup => exact seed.cup _
  | refineStep => exact seed.refine _

theorem Seeds.images [Finite E] (seed : Seeds p k n E)
    (gen : GenerationQ) : Images p k n E :=
  fun hf => ((gen _ _ _ _).1 _ hf).inImage seed

end

private def changeBasis : Mat A B ℚ →ₗ[ℚ] Mat A B (Fix.Frac n E ℚ) where
  toFun f := Matrix.of fun b a => (f b a : Fix.Frac n E ℚ) *
    basisFactor (Fix.z ℚ) b / basisFactor (Fix.z ℚ) a
  map_add' _ _ := by ext; simp [add_mul, add_div]
  map_smul' _ _ := by ext; simp [Rat.smul_def, mul_div_assoc', mul_assoc]

private def midLoc : midCorr p k A B →ₗ[ℚ] Mat A B (Fix.Frac n E ℚ) :=
  Corr.loc.comp (midCorr p k A B).subtype

variable (p k) in
/-- Assignment on rational matrices. It is defined everywhere and recovers
the unique correspondence if one exists (which it will, on intertwiners). -/
def assign : Mat A B ℚ →ₗ[ℚ] Corr p k A B :=
  (midCorr p k A B).subtype.comp (midLoc.leftInverse.comp changeBasis)

omit [ChainOrientation p k n E] [CorrMatrixLaws p k n E] in
lemma isMid_assign (f : Mat A B ℚ) : IsMid (assign p k f) :=
  (midLoc.leftInverse (changeBasis f)).property

lemma Realizes.assigned {α : Corr p k A B} {f : Mat A B ℚ}
    (ha : Realizes α f) : assign p k f = α := by
  have hi : Function.Injective (midLoc (p := p) (k := k) (A := A) (B := B)) := by
    intro α β h
    exact Subtype.ext (CorrMatrixLaws.inj
      (IsMid.degree α.property) (IsMid.degree β.property) h)
  have he : midLoc (⟨α, ha.mid⟩ : midCorr p k A B) = changeBasis f :=
    Matrix.ext ha.loc
  rw [assign, LinearMap.comp_apply, LinearMap.comp_apply, ← he,
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi)]
  rfl

lemma Images.assigned (images : Images p k n E)
    {f : Mat A B ℚ} (hf : Intertwines (qmap ℂ f)) :
    Realizes (assign p k f) f := by
  obtain ⟨_, ha⟩ := images hf
  rwa [ha.assigned]

lemma assign_one : assign p k 1 = Corr.id p k A := realizes_id.assigned

variable (images : Images p k n E)
include images

lemma Images.assign_mul {f : Mat A B ℚ} {g : Mat B C ℚ}
    (hf : Intertwines (qmap ℂ f)) (hg : Intertwines (qmap ℂ g)) :
    assign p k (g * f) = Corr.thenCorr (assign p k f) (assign p k g) :=
  ((images.assigned hf).thenCorr (images.assigned hg)).assigned

lemma Images.assign_tensor {f : Mat A B ℚ} {g : Mat A' B' ℚ}
    (hf : Intertwines (qmap ℂ f)) (hg : Intertwines (qmap ℂ g)) :
    assign p k (tensor f g) = Corr.tensor (assign p k f) (assign p k g) :=
  ((images.assigned hf).tensor (images.assigned hg)).assigned

lemma Images.assign_baseF [CorrMatrixFrob p k n E]
    {f : Mat A B ℚ} (hf : Intertwines (qmap ℂ f)) (θ : Equiv.Perm E) (d : ℤ) :
    Corr.baseF d θ (assign p k (rename θ f)) =
      ((p : ℚ) ^ (d * (((wordDim A : ℤ) - wordDim B) / 2))) • assign p k f :=
  (images.assigned hf).baseF
    (images.assigned (by rw [qmap_rename]; exact hf.rename θ)) d

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cyclic
