module

public import OAI.NumberTheory.BSD.C13.Turn
public import OAI.NumberTheory.BSD.C13.Placement
public import OAI.NumberTheory.BSD.Central.Arith.Tests
public import OAI.NumberTheory.BSD.C04.Packet.Relabel
public import OAI.NumberTheory.BSD.C07.Pair.Horiz

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C13
open C07 BSD.Mixed

variable {X : Case} {S : ArithSys}

namespace Placement

variable {d : ℕ} (P : Placement S.A (goodPrimes X.E) d) (F : Bank X S) (dir : Fin X.a)

/-- Pair with the centered horizontal family. -/
abbrev arena (z : Fin d ↪ ℕ) (t : Fin d → ℚ) (c : ℚ) :
    Arena S.A (goodPrimes X.E) d where
  P := P
  H := F.turn dir z t c
  tab := F.tab dir z t c

/-- Vertical clauses and arena geometry. -/
structure Sound (t : Fin d → ℚ) (a : ℚ) (C : ℝ) : Prop
    extends P.Valid (S.goodEnv X.E) (S.relabel X.E) a C where
  rules (z) {c} (hc : 0 < c) :
    (P.arena F dir z t c).Rules (S.goodEnv X.E) a c

/-- Vertical clauses, arena geometry, **and** cone cost clauses. -/
structure Strong (t : Fin d → ℚ) (a : ℚ) (ε C : ℝ) : Prop extends P.Sound F dir t a C where
  bargain (z) {c} (hc : 0 < c) :
    (P.arena F dir z t c).Cheap a c ε C
      (fun c' => horizObj S.coord (fun _ : Fin d => c'))
      (fun c' i g => horizPkt S.coord X.E (fun _ : Fin d => c') i g)
  single (z) {c} (hc : 0 < c) (hd : d = 1) :
    (P.arena F dir z t c).Single a c ε C

theorem Sound.mono {P : Placement S.A (goodPrimes X.E) d} {F : Bank X S}
    {dir : Fin X.a} {t : Fin d → ℚ} {a : ℚ} {C C' : ℝ}
    (hp : P.Sound F dir t a C) (h : C ≤ C') : P.Sound F dir t a C' :=
  ⟨hp.toValid.mono h, hp.rules⟩

end Placement

/-- Supply of strong placements. -/
def Supply (F : Bank X S) (C : ℝ) : Prop :=
  ∀ (dir : Fin X.a) (d : ℕ) (t : Fin d → ℚ) (a : ℚ) (ε : ℝ),
    0 < d → 0 < a → 0 < ε →
    ∃ P : Placement S.A (goodPrimes X.E) d, P.Strong F dir t a ε C

def Milestone (X : Case) : Prop :=
  ∃ (S : ArithSys) (F : Bank X S) (C : ℝ), S.Tests ∧ 0 < C ∧ Supply F C

end OAI.NumberTheory.BSD.C13
