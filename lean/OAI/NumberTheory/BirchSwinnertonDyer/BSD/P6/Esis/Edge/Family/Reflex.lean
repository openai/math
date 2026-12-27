module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Music
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.RawPeriod
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Forms
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Chimes

/-!
## Finding the accent
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

open Sing Echo Edge

/-- A signed Betti class admits a signed smooth representative. -/
lemma Edge.Family.exists_accent (fam : Family X b) {n : ℤ} (x : Betti (X.pt here) ℂ)
    (dx : (Betti (X.pt here) ℂ).Deg n x)
    (hx : ∀ g, bPull ((fam.turn g).hol_pt here).continuous ℂ x =
      (Signed.sign g : ℤ) • x) :
    ∃ a, (hall X).Holds a ∧ (hall X).Deg n a ∧ b.Accent a ∧
      (hall X).period a = x := by
  exact Echo.exists_accent_impl fam x dx hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
