module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EpochSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.DSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Outcomes
public import OAI.MathematicalPhysics.NewtonianGravity.Two.ExitSpec

import OAI.MathematicalPhysics.NewtonianGravity.Hop
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two
open Triple Final Filter Metric
open scoped Topology

def Setup.param (T : Setup) (u : ℝ) : Param :=
  Param.ofMass (T.spin u) T.m

/-- Reach between a curve of physical states and a crossing of the main seam.
`false` means curve to crossing in positive time, `true` the other way. -/
def Setup.Crosses (T : Setup) (u : ℝ) (b : Bool) (x : ℝ → RPt 3) : Prop :=
  ∃ (z : ℝ → Port 3) (δ : ℝ → Pair),
    ContinuousAt z 0 ∧ ContinuousAt δ 0 ∧
    ∀ᶠ s in 𝓝 (0 : ℝ),
      let point := (T.spin u, z s)
      let y (dir) := T.main.shore 3 dir T.m T.h point
      T.main.safe 3 T.m T.h point ∧
      ‖(z s).1‖ < T.r ∧ (z s).1.2 = 0 ∧ (z s).2.1 = s ∧
      0 < (δ s).1 ∧
      if b then Hop T.m T.h (y .past) (x s) (δ s)
      else Hop T.m T.h (x s) (y .future) (δ s)

/-- A token in §D is physically available at these parameters. -/
structure D.Token.Wet (t : D.Token) (T : Setup) (u : ℝ) (c : EpochCut) : Prop where
  section_at : ∀ x ∈ t.cut, c.At (T.param u, x)
  step : FlowsAlong (𝓝ˢ t.src) (fun _ => T.m) (fun _ => T.h)
    (fun x => c.station (T.param u, x)) (fun x => c.station (T.param u, t.step x))
  access (b : Bool) (e : Rn 2 → PC 2) : t.Test e →
    ∃ k : ℝ → Rn 2, ContDiffAt ℝ 1 k 0 ∧ k 0 ∈ ball 0 t.δ ∧
      let x := pcUp ∘ t.target b ∘ e ∘ k
      (∀ᶠ s in 𝓝 0, x s ∈ t.cut) ∧
      T.Crosses u b (fun s => c.station (T.param u, x s))

/-- Supply of physical tokens arbitrarily close in spin to the reference spin. -/
def Setup.Supply (T : Setup) : Prop :=
  ∀ V ∈ 𝓝 (1 : ℝ),
    D.Supply (fun t => ∃ u ∈ V, (∃ j : ℚ, T.spin u = j) ∧ ∃ c : EpochCut, t.Wet T u c)

/-!
## Interpreting a token slice physically

For either dimension and iterated forward returns of a wet token.
-/

open D

theorem EpochCut.station_ordA (c : EpochCut) {p : Param}
    (hp : p.mass.Pos) {d} (x : PC d) :
    c.station (p, x) = Split.A.ord p.mass (c.here (p, x)) :=
  (Split.ord_A hp _).symm

theorem EpochCut.At.station_up {c : EpochCut} {p : Param} {x : PC 2}
    (h : c.At (p, x)) (he : EpochAPI) :
    c.station (p, pcUp x) = mapR planeIncl (c.station (p, x)) := by
  have hp : p.mass.Pos := h.param.2
  have heq : c.here (p, pcUp x) = mapPt planeIncl (c.here (p, x)) :=
    he.state_up (x := (-1 / 2, p, x)) h
  rw [c.station_ordA hp, c.station_ordA hp, Split.mapR_ord _ hp norm_planeIncl, heq]

namespace D.Token.Wet

variable {t : D.Token} {T : Setup} {u : ℝ} {c : EpochCut} {d : ℕ}

theorem slice_at (h : t.Wet T u c) (he : EpochAPI)
    {s : Size d} {x : PC d} (hx : x ∈ (t.slice s).cut) :
    c.At (T.param u, x) := by
  cases s
  · exact (he.valid_up c _).mp (h.section_at _ hx)
  · exact h.section_at _ hx

/-- Physical passages and continuous fees for a whole iterate.
Time nonnegative (positive for a positive iterate). -/
theorem slice_goes (h : t.Wet T u c) (he : EpochAPI)
    (ht : t.Valid) (hm : T.m.Pos) (hm1 : T.m.total = 1) (hh : T.h = -1 / 2)
    (s : Size d) (n : ℕ) :
    ∃ δ : PC d → Pair, ∀ x y, (t.slice s).Goes n x y →
      ContinuousAt δ x ∧ 0 ≤ (δ x).1 ∧ (0 < n → 0 < (δ x).1) ∧
        Hop T.m T.h (c.station (T.param u, x)) (c.station (T.param u, y)) (δ x) := by
  have sd : d = 2 ∨ d = 3 := by cases s <;> simp
  have hs := ht.slice s
  induction n with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    rintro x _ ⟨hx, rfl⟩
    refine ⟨continuousAt_const, le_refl _, fun h => False.elim ((lt_irrefl _) h), Hop.refl ?_ hm⟩
    have hg := ((he.atDim sd).slice (h.slice_at he hx.1)).slice.good
    change (sys (T.param u).mass d).Good (-1 / 2) (c.station (T.param u, x)) at hg
    rw [show (T.param u).mass = T.m from Param.mass_ofMass _ hm1, ← hh] at hg
    exact hg
  | succ n ih =>
    obtain ⟨δ, ih⟩ := ih
    obtain ⟨ε, hε⟩ := h.step
    refine ⟨fun x => ε (s.up x) + δ ((t.slice s).step x), ?_⟩
    rintro x y ⟨hx, hy⟩
    rw [hs.dom_succ] at hx
    obtain ⟨c₂, l₂, _, h₂⟩ := ih _ y ⟨hx.2, hy⟩
    have hxs : s.up x ∈ t.src := hx.1
    obtain ⟨c₁, h₁, l₁⟩ := (hε.filter_mono (nhds_le_nhdsSet hxs)).self_of_nhds
    have l := add_pos_of_pos_of_nonneg l₁ l₂
    refine ⟨(c₁.comp s.up.continuous.continuousAt).add (c₂.comp (hs.canAt hx.1).continuousAt),
      l.le, fun _ => l, Hop.trans ?_ h₂ hm sd⟩
    dsimp only at h₁
    rw [← ht.up_step hx.1] at h₁
    have ax := h.slice_at he (hs.src_sub hx.1)
    have ay := h.slice_at he (hs.maps hx.1)
    cases s with
    | space => exact h₁
    | plane =>
      apply (hop_planeIncl_iff hm).mp
      rw [← ax.station_up he, ← ay.station_up he]
      exact h₁

end D.Token.Wet

end OAI.MathematicalPhysics.NewtonianGravity.Two

/-! ## Combined result -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.F

open Triple Filter

def Spec : Prop :=
  ∀ m : M, m.Pos → m.total = 1 → m 0 ≤ m 1 → m 1 ≤ m 2 →
    ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 0 →
    ∃ (S : Station) (σs : ℕ → ℝ),
      S.m = m ∧ S.h = -1 / 2 ∧ S.main.IsPara ∧ SmallSpin σs ∧ S.UniformExit K σs ∧
      ∀ᶠ R in atTop, ∀ᶠ n in atTop,
        let T := S.setup (σs n) R
        T.Good ∧ T.Supply ∧ Frame.CanSteer T ∧ Density.Saddle T

end OAI.MathematicalPhysics.NewtonianGravity.Two.F
