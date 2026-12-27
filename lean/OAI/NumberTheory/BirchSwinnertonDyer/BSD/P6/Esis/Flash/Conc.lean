module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Book.Top
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Lantern
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.ToScene
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Echo.Chimes

/-!
## Betti concentration and slant vanishing
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Sing
open scoped Common.Analytic

variable {D t : ℕ} [NeZero D]
variable {X : QP ℚ} {b : Book D t (X.scene here)} {l : Lantern X}

lemma Flash.signal_degree (h : Flash b l) (hD : 4 ≤ D)
    {K : Type} [Field K] [CharZero K]
    (x : Betti (X.pt here) K) :
    (Betti (X.pt here) K).Deg ((t:ℤ)+1) ((l.signal.pt here).B K x) := by
  exact Echo.signal_degree_impl h hD x

lemma Flash.slant_eq_zero (h : Flash b l) (hD : 4 ≤ D)
    {K : Type} [Field K] [CharZero K]
    (x : Betti ((X ×ᶜ X).pt here) K) :
    (l.slant.pt here).B K x = 0 := by
  exact Echo.slant_eq_zero_impl h hD x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
