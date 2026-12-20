module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Movie
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Coefficients

/-!
# Movie studio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

variable {C : Sheet}

namespace State

variable (d : State W P E) (M : Meter W)

/-- Padded quiver representation. -/
def atWidth (A : HMat ℕ) : Rep M.Q (W.R P) :=
  both (W.ract P) (d.wallStack M.g A) M.coeff

/-- Atom actions on padding. -/
def atStep (u : Atom) (A : HMat ℕ) (l : M.Q.Lane) : (W.R P).Arr :=
  d.arrow (u.push (Lane.arity l.1).up) (Lane.stack l.1 A) ⋆[W.ract P] (M.coeff.ob l.2).id

end State

/-- Formula on padding for slot projectors. -/
def atView (M : Meter W) (π : Projections W E)
    (A : HMat ℕ) (B : Box) (w : ℝ) (v : QRow ℕ) (g : E.dyadic) (b : ℝ)
    (l : M.Q.Lane) : W.G.Arr :=
  π (Lane.stack l.1 A) B w (v.renR (Lane.arity l.1).up) g b * (W.νη.ob (M.coeff.ob l.2)).id

variable [C.Length]
variable {M : Meter W}

/-- A padding functor. -/
structure IsPad (d : State W P E) (r : Rep M.Q C)
    (A) (F : C.Map (W.R P)) : Prop where
  rep : r.map F = d.atWidth M A
  rk (S) : (F.ob S).rk = S.rk * (d.ob A).rk

def Pads (d : State W P E) (r : Rep M.Q C) (k : Deck C W P) : Prop :=
  ∀ ⦃A⦄, Width A → IsPad d r A (k.pad A)

structure Records (d : State W P E) (r : Rep M.Q C)
    (π : Projections W E) {k : Deck C W P} (x : Movie k E) : Prop where
  pads : Pads d r k
  step {u : Atom} : u.Valid → ∀ ⦃A⦄, Width A → ∀ l,
    x.step u A (r.ob l) = d.atStep M u A l
  view {A v} : Width A → Row v → ∀ B w g b l,
    x.view A B w v g b (r.ob l) = atView M π A B w v g b l

/-- Padding functors exist; on any such deck, a movie recording
these rules exists, and reproduces all prices and PP costs at every
spectator (scaled by its rank). -/
def HasStudio (d : State W P E) (r : Rep M.Q C) : Prop :=
  (∃ k, Pads d r k) ∧
  ∀ k, Pads d r k →
    ∃ π, ∃ (x : Movie k E), Records d r π x ∧ ∀ S, x.Star M (d.cash M) S

class Studio : Prop where
  make
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {M : Meter W} {d : State W P E}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked] {r : Rep M.Q C} :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) →
    d.Valid 1 → Optimization.Extreme (attainable W P E M) (d.cash M) →
    IdEdges M.coeff →
    Free (d.play M) r →
    HasStudio d r

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
