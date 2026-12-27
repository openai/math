module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Ear
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Core
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.JointRules

/-!
# The downstream results on the user's geometry
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark

open SAC Laurent Ports Patterns

attribute [local instance 2000] Preorder.smallCategory

/-- `Sky.Compatible` calibration, on the given ear.
The axis numbering is prescribed on the distinguished axes by r. -/
def Perched {P : Plaza} {L : Alphabet P} (Y : Sky L)
    {A : Stock Y.w} (K : Kit A) (E : Ear K.Reader) (r : ℕ ↪ ℝ) : Prop :=
  (¬ Y.axes.Countable) ∧
  ∃ (τ : ℝ ↪ ℝ) (G : Scope A P Y.b) (e : G.toAlphabet = L),
    (∀ n, τ (Y.axis n) = r n) ∧
    Tunes K E G τ ∧
    ∀ I h, G.Certifies (Y.wires I h) ∧
      ∀ d, cast (congrArg (fun M : Alphabet P => M.S.Signal) e)
        (G.field I d.val ⊤) = Y.field I h d

variable (wrd : Ports.Word)

/-- Realize this Ports result on the given song.
Numbered axes can be any injective sequence of distinguished axes. -/
def Bird (j : Qbar →ₐ[ℚ] ℂ) (s : Song) : Prop :=
  ∀ r : ℕ ↪ ℝ,
    ∃ (X : Machine) (H : Archive X) (A : Stock H.K.w)
        (K : Kit A) (E : Ear K.Reader),
      X.M.j = j ∧ wrd X H A ∧ Song.mk _ A K E = s ∧ Perched H.K K E r

def Arise : Prop :=
  JointTheorem ∧
  ∃ j : Qbar →ₐ[ℚ] ℂ,
    ∀ w (A : Stock w), JointRules A → Clean A →
      ∀ b : ℝ, 0 < b →
        ∃ K : Kit A, K.Mechanics b ∧
          (∃ d, K.Best d) ∧
          ∀ d, K.Best d →
            ∃ E : Ear K.Reader,
              E.Stamped d ∧ E.Echoes K.rate d ∧ AllAxes K b E ∧
              (b = horizon / 2 - 100 → Bird wrd j ⟨w, A, K, E⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark
