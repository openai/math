module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Fit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence.Horizon.SeedPaste

/-! # Field exhaustion in persistence

Component systems with the full register assignment and digit model as
in BX, permitting partial supply of installations. This is a supplement;
for systems already supplied over full towers and changes starting from
BX, Persistence.Theory applies directly.
 -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
open Selection Arith Meters Filter

/-- Condition when working over a fixed sector. -/
def Cutout {B : Base} {p} (e : (B.prime p).Eval) : Condition → Prop
| .always => True
| .sector K v => v.p = p ∧ e.Picks (B.place K (.finite v))

variable {I : Type} {A : I → Base}

/-- Components for a limit. Installations at a reading can use a uniform
budget with respect to component variation. Requirements listed individually.
Subsector condition also applies at placeholder designations (can take the
entire prime). -/
structure Exhaust [HaveSun] [∀ i, Full (A i).R] (U : UFrame I) {T : PlaceTower}
    (P : ∀ i, Portable (A i) T) : Prop extends Reserve P where
  sector (i p) (K : LField) (v : AbovePrime K p) :
    ((A i).place K (.finite v.val)).SectorOf ((A i).prime p)
  patch (w p) (K : LField) : ∃ f : ∀ i, ((A i).prime p).Eval → AbovePrime K p,
    ∀ᶠ i in U.f, ((P i).states w p).Patch (f i) ∧
      ∀ (e : ((A i).prime p).Eval) (v : AbovePrime K p), e.Picks ((A i).place K (.finite v.val)) → f i e = v
  bill (w) (j : Reading) (g : Gauge j) :
    ∀ᶠ i in U.f, LevelBudget (((P i).run w).shot j) (w.val * g.bill)
  twin {a b w : PosReal} (h : a + b = w) (j : Reading) : ∀ᶠ i in U.f, Twin (P i) h j
  tests (w : PosReal) {p L c} {x y : (Physical.script T).T p L} {b} :
    (Physical.script T).Request Physical.rate c x y b →
    ∀ᶠ i in U.f, ∀ e : ((A i).prime p).Eval, Cutout e c →
      dist ((((P i).run w).castEval e).eval x) ((((P i).run w).castEval e).eval y) ^ 2 = w.val * b

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Persistence
