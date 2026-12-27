module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.FountSpec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Garden.Fount.FountProof

/-!
# Algebraization of Hecke arrows

See FountProof for the proof.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.P6.Esis.Garden.Fount

variable {L D p : ℕ} [Tall L] [Tall D]

/-- The prescribed Hecke arrow exists algebraically. -/
public lemma arrow (f : Fount L D p) (t : ℕ) :
    ∃ g : vine L t ⟶ vine D t,
      ∀ r M, f.good M → ∀ z : ℂ, 0 < z.im → ∀ x,
        g.hom.app r (ch r M z x) = ch r (f.d M) (p*z) (fun i => f.T (x i)) := by
  exact arrow_proof f t

end BSD.P6.Esis.Garden.Fount

end OAI.NumberTheory.BirchSwinnertonDyer
