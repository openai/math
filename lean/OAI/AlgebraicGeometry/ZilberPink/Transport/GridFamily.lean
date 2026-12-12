module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.FamilyLimit
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Cells.Generic

/-!
One grid master per burner. Credits also Availability and Grid for integration.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport

open Grid Nonstandard OAI.NumberTheory.Transcendence PeriodBounds Protocol

section

variable [M : World] [Arith M] [BandRules M]

structure GridFamily (S : Scale) (c : ℕ) where
  master (s : GridParameters S) : GridSystem S.k s.arena c
  good : rig.Good

namespace GridFamily

variable {S : Scale} {c : ℕ} (R : GridFamily S c)

abbrev P : Protocol S where
  t := rig
  good := R.good
  bench s := (R.master s).toRegisterModel
  bad s := (R.master s).bad
  countable s := (R.master s).bad_countable

abbrev W : R.P.Lineup := fun s => (☆(fun i => (⬡((R.master s).W)) (i,-i)) :
  Line rig s.arena)

abbrev mast (q : R.P.GridSite) := R.master q.thermalData

lemma generic (g : S.Good) (q : R.P.GridSite) :
    (R.mast q).Generic q.β :=
  have l := g.b₀.between g.b₁ q.d.window.1 q.d.window.2
  ⟨lt_of_lt_of_le (lt_trans (by norm_num) g.floor) (g.b₀.st_mono l q.d.window.1),
    lt_of_le_of_lt (l.st_mono g.b₁ q.d.window.2) g.upper,
    q.d.generic q.i⟩

end GridFamily
end

def GridSynchronization [Tangent.Current] : Prop :=
  ∀ᵂ M, ∀ [BandRules M] {S : Scale} {c : ℕ}, S.Good → (c : ★ ℝ) + 1 ≤ S.C →
    GridConditions c → ∃ R : GridFamily S c, ∃ L, Spreads R.W L

end OAI.AlgebraicGeometry.ZilberPink.Transport
