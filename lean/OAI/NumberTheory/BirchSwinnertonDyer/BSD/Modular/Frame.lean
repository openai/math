module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Big
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.LocalRep

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameBuild.FrameBuild
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.FrameLocal.FrameLocal

/-!
# Local results on elliptic frames
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular

open Common
open Nat (Primes)

theorem exists_framed (E : EC ℚ) (p : Primes) :
    ∃ ρ, Framed E p ρ ∧ (2 < p.val → ρ qbarConj = signMat _) := by
  exact FrameBuild.exists_framed E p

namespace Framed

variable {E : EC ℚ} {p q : Primes} {ρ : GRep Gℚ ℤ_[p]}

theorem cyclo (h : Framed E p ρ) : ρ.Cyclo p := by
  exact FrameLocal.cyclo h

theorem realizes (h : Framed E p ρ) :
    Realizes E p (ρ.extend (ZMod p)) := by
  exact FrameBuild.realizes h

theorem degree_two (h : Framed E p ρ) (hq : q ≠ p) :
    E.degree q = 2 ↔ ρ.UnramAt q := by
  exact FrameLocal.degree_two h hq

theorem degree_pos (h : Framed E p ρ) (hq : q ≠ p) :
    0 < E.degree q ↔ ∀ i ∈ Iq q, (ρ.loc q).tr i = 2 := by
  exact FrameLocal.degree_pos h hq

theorem tr_of_two (h : Framed E p ρ) (hq : q ≠ p) (hd : E.degree q = 2) :
    ρ.tr (Frob q) = E.ap q := by
  exact FrameLocal.tr_of_two h hq hd

theorem tr_of_one (h : Framed E p ρ) (hq : q ≠ p) (hd : E.degree q = 1) :
    ρ.tr (Frob q) = (q.val + 1 : ℤ_[p]) * E.ap q := by
  exact FrameLocal.tr_of_one h hq hd

/-- Codimension of the wild invariants via the residual trace. -/
theorem codim_eq (h : Framed E p ρ) (hq : q ≠ p) {r : ℝ} (hr : 0 < r) :
    open scoped Classical in
    E.codim q r = if ∀ g ∈ (ratPlace q).absUpper r, (ρ.extend (ZMod p)).tr g = 2 then 0 else 2 := by
  exact FrameLocal.codim_eq h hq hr

end Framed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
