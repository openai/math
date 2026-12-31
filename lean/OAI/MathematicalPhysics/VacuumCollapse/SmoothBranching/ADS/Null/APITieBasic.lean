module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierWeight
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIMirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.APITieT

/-!
# The triangular correction and change of variables

The correction's output at frequency `k` uses only input windows with
temporal frequency larger than `k` by a fixed factor.
In particular the quadratic change is invertible with no size
restrictions. It is also continuous in the horizon parameter, a
feature important for degree theory.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology
open Ultra Micro RM Years Action

/-- Exact properties of the quadratic correction. -/
class TieAPI [Request] [Design] [Scene] [Tie] : Prop where
  -- Invertibility
  untie_add [UIdx] [Horizon] (x : StateField) : untie (x + tie x x) = x
  untie_eq [UIdx] [Horizon] (x : StateField) : untie x + tie (untie x) (untie x) = x

  -- Symmetries
  tie_comm [UIdx] [Horizon] (x y : StateField) : tie x y = tie y x
  coTie_pair [UIdx] [Horizon] (x y z : StateField) :
    cbra x (coTie z y) = cbra (tie x y) z

  bar_tie [UIdx] [Horizon] (x y : StateField) :
    cbar (tie x y) = tie (cbar x) (cbar y)
  bar_coTie [UIdx] [Horizon] (x y : StateField) :
    cbar (coTie x y) = coTie (cbar x) (cbar y)
  bar_untie [UIdx] [Horizon] (x : StateField) :
    cbar (untie x) = untie (cbar x)

  reflect_tie [UIdx] [Horizon] (x y : StateField) :
    reflectState .wall (tie x y) = tie (reflectState .wall x) (reflectState .wall y)
  reflect_coTie [UIdx] [Horizon] (x y : StateField) :
    reflectState .wall (coTie x y) = coTie (reflectState .wall x) (reflectState .wall y)
  reflect_untie [UIdx] [Horizon] (x : StateField) :
    reflectState .wall (untie x) = untie (reflectState .wall x)

  -- Frequency support
  triangle [UIdx] [Horizon] {x : StateField} (y : StateField) (r : ℝ)
      (hx : ∀ i : CIdx × Ix.State, r ≤ 1 + |tau i.1.1| → x i = 0) :
    ∀ i : CIdx × Ix.State, r / 8 ≤ lam i.1 → tie x y i = 0
  separate [UIdx] [Horizon] {x y : StateField} (r : ℝ)
      (hx : ∀ i : CIdx × Ix.State, r ≤ 1 + |tau i.1.1| → x i = 0)
      (hy : ∀ i : CIdx × Ix.State, 1 + |tau i.1.1| ≤ 2 ^ 40 * r → y i = 0) :
    tie x y = 0
  co_triangle [UIdx] [Horizon] (x : StateField) {y : StateField} (r : ℝ)
      (hy : ∀ i : CIdx × Ix.State, r ≤ 1 + |tau i.1.1| → y i = 0) :
    ∀ i : CIdx × Ix.State, 2 ^ 40 * r ≤ lam i.1 → coTie x y i = 0

  tie_finite [UIdx] [Horizon] (x y : StateField) : FinSupp (tie x y)
  coTie_finite [UIdx] [Horizon] (x y : StateField) : FinSupp (coTie x y)

  tie_high [UIdx] [Horizon] (x y : StateField) :
    ∀ i : CIdx × Ix.State, m ^ (-2 : ℝ) ≤ lam i.1 → tie x y i = 0
  coTie_high [UIdx] [Horizon] (x y : StateField) :
    ∀ i : CIdx × Ix.State, m ^ (-2 : ℝ) ≤ lam i.1 → coTie x y i = 0

  -- Parameter dependence
  tie_tendsto [UIdx] [Horizon] {A : Type} {l : Filter A} {f : A → ℝ}
      {x y : StateField} {g h : A → StateField}
      (hf : Tendsto f l (𝓝 tT)) (hg : Tendsto g l (𝓝 x)) (hh : Tendsto h l (𝓝 y))
      (w : Wt (CIdx × Ix.State)) :
    WTendsto w (fun a => letI : Horizon := ⟨f a⟩; tie (g a) (h a)) l (tie x y)
  coTie_tendsto [UIdx] [Horizon] {A : Type} {l : Filter A} {f : A → ℝ}
      {x y : StateField} {g h : A → StateField}
      (hf : Tendsto f l (𝓝 tT)) (hg : Tendsto g l (𝓝 x)) (hh : Tendsto h l (𝓝 y))
      (w : Wt (CIdx × Ix.State)) :
    WTendsto w (fun a => letI : Horizon := ⟨f a⟩; coTie (g a) (h a)) l (coTie x y)
  untie_tendsto [UIdx] [Horizon] {A : Type} {l : Filter A} {f : A → ℝ}
      {x : StateField} {g : A → StateField}
      (hf : Tendsto f l (𝓝 tT)) (hg : Tendsto g l (𝓝 x))
      (w : Wt (CIdx × Ix.State)) :
    WTendsto w (fun a => letI : Horizon := ⟨f a⟩; untie (g a) - g a) l (untie x - x)

/-- For short runs we can use a less expensive L² estimate on the
correction. This is useful for preparing the bootstrap. -/
class ShortTie [Request] [Design] [Scene] [Pace] [Tie] : Prop where
  bound [Span] [GoodSpan] (h : Ev (∀ t, P t ≤ m ^ (-0.01 : ℝ))) :
    Ev (∀ (x y : StateField) (a b : ℝ), Ball 1 x a → Ball 1 y b →
      Ball 1 (tie x y) (m ^ (-0.5 : ℝ) * a * b))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null
