module

public import OAI.NumberTheory.BSD.C13.Realize.Defs
public import OAI.NumberTheory.BSD.C13.Milestone
public import OAI.NumberTheory.BSD.C07.Payload.Calibration
public import OAI.NumberTheory.BSD.C12.Test.Degree

/-!
# Assembly interface

Given renewed data in common settings (including quaternionic orientations),
with aligned and realized joint modules, assemble the translation supply.
The data and modules may vary with direction and marker arity; the cost
constant must be uniform.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13
open C07 BSD.Mixed

class Assemble [RFClosed] : Prop where
  supply (X : Case) (S : ArithSys) (G : PhaseGroup) (P : Probes X.E S.A.N)
      (F : Bank X S) (K : ℝ) (hp : P.Good S.k.N)
      (hrefs : ∀ (d) (L : Layout X d) (i : Fin d) (q : Fin 4),
        (P.dH (F.aux L.refs) 0).entry (L.extra q) (L.mu i) = qb q)
      (hdiag : ∀ (d) (L : Layout X d) (i), i ∈ L.refs →
        (P.dH (F.aux L.refs) 0).entry i i = 1)
      (h : ∀ (dir) (d), 0 < d →
        ∃ (D : Kit S X.E G (Fin d)) (J : Joint X D),
          D.Valid K ∧ D.Calibrated P (fun g => g) ∧ J.Aligns ∧ J.Realized F dir) :
    ∃ C, 0 < C ∧ Supply F C

end OAI.NumberTheory.BSD.C13
