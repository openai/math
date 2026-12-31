module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdKitCast
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondRoot
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Bad.Loft

/-!
# Charts along sweep arcs

Along a safe ruling arc of macroscopic depth, in either of two cases,
obtain access to charts with low and coarse bounds (`Bad.Loft`) to
fit release corridors:

* Interior tail (throughout at times infinitely before the bend): a
  single chart suffices.
* Interior no earlier than finite distance before bend; or X:
  subdivision into nStar+2 pieces (allow degenerate), one chart for each.

In X the time coordinate can be tilted as in `Bad.Dial`; in particular
the slices are not required to be spacelike here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Rough Bad

variable [Epoch]

/-- Piece admitting a loft. -/
def Single (R : Region) (l : ℋ Ruling) (T : ℋ (X 4 → ℝ)) (s e : ℋ ℝ)
    (ps : List Probe) (N : ℕ) : Prop :=
  ∃ d : ℋ Loft, Loft.Good ps N R.actual R.aux l T s e d

/-- Subdivision of an arc into loft pieces. -/
def Chain (R : Region) (l : ℋ Ruling) (T : ℋ (X 4 → ℝ)) (s e : ℋ ℝ)
    (ps : List Probe) (N : ℕ) : Prop :=
  ∃ t : ℋ (ℕ → ℝ), Ev (Monotone t ∧ t 0 = s ∧ t (Ep.nStar+2) = e) ∧
    ∀ i : ℕ, i < Ep.nStar+2 → Single R l T (t i) (t (i+1)) ps N

/-- Access along an arc with room, when compact relative to the bend
or wholly out in the asymptotic interior tail. -/
def Access : Prop :=
  ∀ (R : Region) (i : ℋ Kit.Lens) (l : ℋ Ruling)
    (T : ℋ (X 4 → ℝ)) (s e δ : ℋ ℝ) (ps : List Probe) (N : ℕ),
    Ev i.Ok → Ev (l = i.ruling R) →
    Ev (s ≤ e) → Ev (Icc s e ⊆ l.times) →
    Bad.Room δ → Ev (tube l s e δ ⊆ R.safe) → Dial R l s e δ T →
      (R = .interior → (∀ c : ℝ, Ev (e < i.t - c)) →
        Single R l T s e ps N)
      ∧
      ((R = .interior → ∃ c : ℝ, Ev (i.t - c ≤ s)) →
        Chain R l T s e ps N)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Opt.Sweep
