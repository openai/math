module

public import OAI.NumberTheory.Langlands.Harmonic.CohomBase
public import OAI.NumberTheory.Langlands.Arena.Probe

/-!
# Separation on the model and augmentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace Arena

variable {A : Arena} {I : Type} {f : I → A}

def Generates.augment (g : Generates f) (p : A.Hom scalar) : Augmentation A where
  p := p
  proj x := by
    induction x using g.word_induction with
    | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
    | add _ _ hx hy => simp [add_smul,hx,hy]
    | smul _ _ hx => rw [map_smul,map_smul,smul_eq_mul,mul_smul,hx,map_smul]
    | pw l =>
      cases l with
      | nil =>
        change scalarEquiv (p 1) • (1:A) = A.gr.proj 0 1
        rw [map_one,A.homog_one.proj_self,show scalarEquiv 1 = 1 from rfl,one_smul]
      | cons i l =>
        have h := g.word_homog (i::l)
        have hp : (0:ℤ) < (i::l).length := by simp only [List.length_cons]; omega
        rw [(p.homog h).zero_high hp,h.proj,ite_eq_right hp.ne,map_zero,zero_smul]

end Arena

namespace Harmonic

open Arena PTensor FundamentalCurve.Context CategoryTheory

variable {K : Type} [Group K] [TopologicalSpace K]
  (H : Harmonic K)
  {n m : ℕ}
  {M N : Cutoff}

def augB (N : Cutoff) (n : ℕ) : (H.B N n).Augmentation :=
  (H.B_generates N).augment ((fromPow fun _ => H.q.augHom).comp (H.toR N n))

lemma separates_R (n : ℕ) : Separates ℂ (H.R n) := by
  induction n using powRec with
  | zero => exact separates_hilbert.congr scalarEquiv.symm
  | one => exact separates_hilbert (V := H.unary)
  | succ n ih => exact Separates.tensor (separates_hilbert (V := H.unary)) ih

lemma test_zero_iff (q) :
    (H.toR N n).test q = 0 ↔ ∀ φ, H.toR N n ((H.B N n).probe φ q).val = 0 :=
  SHom.test_zero_iff _ (H.separates_R n) q

end Harmonic
end OAI.NumberTheory.Langlands
