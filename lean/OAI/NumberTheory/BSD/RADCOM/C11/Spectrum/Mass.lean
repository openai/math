module

public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ThetaWord
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.Para
public import OAI.NumberTheory.BSD.RADCOM.HMat.Defs

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11

abbrev Mass (ι : Type) := Channel ι → HMat ι

variable {ι : Type}

structure IsMass (v : Mass ι) : Prop where
  para (x : QCol ι) : Para (fun a => (v a).quad x)
  nonneg (x : QCol ι) (a) : 0 ≤ (v a).quad x
  i_mul (x : QCol ι) (a) : (v (gi • a)).quad x = (v a).quad x
  transverse (x : QCol ι) (a) :
    (∀ i, a i = 0 ∨ x i () = 0) → (v a).quad x = 0

def Mass.score (v : Mass ι) (x : QCol ι) (z : Fin 2 → ℤ) : ThetaWord ι →+ ℝ :=
  FreeAbelianGroup.lift (fun c => (v (zipChannel z c)).quad x)

@[simp] lemma Mass.score_of (v : Mass ι) (x : QCol ι) (z) (c) :
    v.score x z (FreeAbelianGroup.of c) = (v (zipChannel z c)).quad x := by
  simp [Mass.score]

end OAI.NumberTheory.BSD.RADCOM.C11
