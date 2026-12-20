module
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Studio
public import OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Offset

/-!
# Inputs to the movie studio
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer

open Sheet PP

variable {W : Coh} [W.Coords] {P : GoodSet} [W.RRegular P] {E : Curve}

namespace Projections

def window (π : Projections W E) (s : Finset ℕ) : Projections W E :=
  fun A => π (offset s A)

/-- Global system of singleton projectors, compatible with the finite symmetries. -/
structure Sharp (π : Projections W E) (d : State W P E) : Prop where
  proj {A v} : Width A → Row v → ∀ B w g b,
    (π A B w v g b).ProjOn ((W.gv P (.slot B w)).ob (d.ob A)) (d.cut A B w v g b)
  correct (s) : (π.window s).Correct (d.window s) s
  equiv (σ : FPerm) {A v} : Width A → Row v → ∀ B w g b,
    let k := (W.gv P (.slot B w)).arr (d.perm σ A)
    k ⊚ π A B w v g b =
      π (A.ren σ) B w (v.renR σ) g b ⊚ k

end Projections

/-- On the quiver lanes with padding, after slot evaluation, the formula
for projectors gives an endomorphism of representations. -/
def Spotlight (d : State W P E) (M : Meter W) (π : Projections W E) : Prop :=
  ∀ ⦃A v⦄, Width A → Row v → ∀ B w g b,
    let r := (d.atWidth M A).map (W.gv P (.slot B w))
    r.Hom r (atView M π A B w v g b)

class Sight : Prop where
  see
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {d : State W P E}
    (M : Meter W) :
    (∀ p : Nat.Primes, p ∈ P → E.Good p) → d.Valid 1 →
    ∃ π : Projections W E, π.Sharp d ∧ Spotlight d M π

omit [W.Coords] in
def Base {M : Meter W} {C : Sheet} (r : Rep M.Q C) (S : C.Ob) : Prop :=
  ∃ l, Lane.dev l.1 = 0 ∧ S = r.ob l

/-- The two consequences of connectivity of the positive definite locus. -/
class Casting : Prop where
  cost
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {d : State W P E}
    (M : Meter W) :
    d.Valid 1 → ∀ ⦃A⦄, Width A → ∀ t,
      (d.atWidth M A).cost t = (d.ob A).rk * (d.play M).cost t
  generate
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {M : Meter W} {d : State W P E}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked] {r : Rep M.Q C} :
    d.Valid 1 → IdEdges M.coeff → Free (d.play M) r → Generates (Base r)

/-- Movie target on the base lanes by symmetry and neutral scaling. -/
class Foundation : Prop where
  star
    {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete] [W.Dense] [W.Trimmed]
    {P : GoodSet} [W.RRegular P] {E : Curve} {M : Meter W} {d : State W P E}
    {C : Sheet} [C.Ab] [C.Length] [C.Ranked] {r : Rep M.Q C}
    {π : Projections W E} {k : Deck C W P} {x : Movie k E} :
    d.Valid 1 → Free (d.play M) r →
    π.Sharp d → Records d r π x →
    ∀ S, Base r S → x.Star M (d.cash M) S

end OAI.NumberTheory.BSD.RADCOM.C06.Transfer
