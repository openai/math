module

public import OAI.NumberTheory.Langlands.BlochKato.Order
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Provisions.AnniversaryLower
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.ProvisionsClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.AnniversaryClosure

/-!
Arithmetic lower bound by single-mode comparison.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo

open scoped Period.Canonical LocalWD.Canonical
open scoped ED.Standard

public theorem anniversaryLower : LowerRat := by
  obtain ⟨c, p, B, v, T, w, r, _, prov⟩ := provisioned
  exact prov.lowerRat (anniversary T.rates)

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo
