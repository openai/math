module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.State
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Natural
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading

/-!
# Movie propagation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

/-- Exact padding functors, indexed by widths. -/
structure Deck (C : Sheet) (W : Coh) [W.Coords] (P : GoodSet) [W.RRegular P] where
  pad : HMat ℕ → C.Map (W.R P)
  [total : ∀ A, (pad A).Total]
  [pp : ∀ A, (pad A).PP]

attribute [instance] Deck.total Deck.pp

variable {C : Sheet}

abbrev Deck.slot (d : Deck C W P) (A : HMat ℕ) (B : Box) (w : ℝ) : C.Map W.G :=
  (W.gv P (.slot B w)).comp (d.pad A)

/-- Evaluating states at spectators (objects of the synthetic category). -/
structure Movie (d : Deck C W P) (E : Curve) where
  step : Atom → HMat ℕ → C.Ob → (W.R P).Arr
  view : HMat ℕ → Box → ℝ → QRow ℕ → E.dyadic → ℝ → C.Ob → W.G.Arr
  step_nat {u : Atom} : u.Valid → ∀ ⦃A⦄, Width A →
    Natural (d.pad A) (d.pad (u.go A)) (step u A)
  view_nat {A v} : Width A → Row v → ∀ B w g b,
    Natural (d.slot A B w) (d.slot A B w) (view A B w v g b)

namespace Movie
variable {d : Deck C W P} (x : Movie d E)

def frame (S : C.Ob) : State W P E where
  ob A := (d.pad A).ob S
  arrow u A := x.step u A S
  cut A B w v g b := (x.view A B w v g b S).im

def projections (S : C.Ob) (s : Finset ℕ) : Projections W E :=
  fun A B w v g b => x.view (-HMat.diagId s + A) B w v g b S

/-- The qualitative and price target. -/
structure Star [C.Length] (M : Meter W) (cash : Cash E M.Q) (S : C.Ob) : Prop where
  valid : (x.frame S).Valid S.rk
  correct (s) : (x.projections S s).Correct ((x.frame S).window s) s
  cost : (x.frame S).cash M = S.rk • cash
  equiv (σ : FPerm) {A v} : Width A → Row v → ∀ B w g b,
    let k := (W.gv P (.slot B w)).arr ((x.frame S).perm σ A)
    k ⊚ x.view A B w v g b S =
      x.view (A.ren σ) B w (v.renR σ) g b S ⊚ k

end Movie

def Deck.Ranks [C.Length] (d : Deck C W P) : Prop :=
  ∀ S s, ∀ ⦃A⦄, (WallDom.rat s).Valid A →
    ((d.pad (-HMat.diagId s + A)).ob S).rk = S.rk * (A.restr s).detP

class Propagation : Prop where
  all
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked]
    {d : Deck C W P} {x : Movie d E}
    {M : Meter W} {cash : Cash E M.Q} {base : C.Ob → Prop} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    Optimization.Extreme (attainable W P E M) cash →
    d.Ranks → Generates base →
    (∀ S, base S → x.Star M cash S) → ∀ S, x.Star M cash S

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
