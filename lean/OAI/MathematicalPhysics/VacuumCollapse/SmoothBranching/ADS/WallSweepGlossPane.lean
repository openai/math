module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.HeadlineBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalDev
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Data.LaunchVacLambda

/-!
# Regular threaded patches for the reflecting problem

A pane is a marked solution on a relatively open part of the solid
cylinder, in coordinates as for a representative of spacetime jets,
except we make no gauge requirement on Ω or the marking beyond the
definition of marked solution (`Wall.Good`).

Here also are interfaces for two qualitative parts of the local theory,
without perturbation or any sweep in time. Compatibility is in terms of
formal jets; we can pass to genuine solutions (not just up to finite-order
errors). And at a point on a smooth spacelike slice, matching data give
a local isometry extending also through the wall.

See the treatment of threadings and gauges in ADf1.1–4 and data conventions
in ADf3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

namespace Wall

variable (W : Wall (flat 4))

/-- A regular patch in cylinder coordinates. `t` is a temporal
coordinate. Keep the same two threading fields as in `Rep.Thread`. -/
structure Pane (k : ℕ∞ω) (U : Set (V 4)) : Prop extends W.Good k U where
  tube : RelOpen U tube
  time : ∀ p ∈ U, W.h.time p (tx 1 0)
  spacelike : ∀ (t : ℝ) (x : V 3), tx t x ∈ U → (W.h.first (flat 3) (tx t) x).PosDef

/-- Physical data on the zero slice (use on the interior). -/
def floorData : Data := W.g.data (tx 0)

/-- Marking at the edge of the zero slice. -/
def edgeMap (x : sph 2) : cyl := W.mark (tx 0 x.val)

lemma Pane.thread {a : Rep} {k : ℕ∞ω} {U : Set (V 4)} (hw : a.wall.Pane k U) :
    a.Thread U := ⟨hw.spacelike, hw.time⟩

lemma Pane.germ {a : Rep} {U : Set (V 4)} (hw : a.wall.Pane ∞ U) (hs : sheet ⊆ U) :
    a.Germ :=
  ⟨⟨fun x hx => hw.spacelike 0 x (hs ⟨_, hx, rfl⟩), fun p hp => hw.time p (hs hp)⟩,
   U, hs, hw.toGood⟩

end Wall

namespace Sweep

class PaneAPI : Prop where
  restrict {W : Wall (flat 4)} {k : ℕ∞ω} {U U' : Set (V 4)} (hw : W.Pane k U)
    (sub : U' ⊆ U) (h : RelOpen U' tube) : W.Pane k U'
  downgrade {W : Wall (flat 4)} {k l : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U)
    (low : 2 ≤ l) (high : l ≤ k) : W.Pane l U
  temporal {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U) :
    W.h.TemporalOn (fun p : V 4 => p 0) U
  sliced {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U)
    {p : V 4} (hp : p ∈ U) : Sliced (W.h.mat p)
  cone_eq {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U)
    {p : V 4} (hp : p ∈ U) : W.h.cone p = Cone.ofSlice (W.h.mat p)
  floor_cd {W : Wall (flat 4)} {k j : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U)
    (h : j + 1 ≤ k) {x : V 3} (hx : x ∈ interior disk) (hm : tx 0 x ∈ U) :
    ContDiffAt ℝ j W.floorData x
  floor_vac {W : Wall (flat 4)} {k : ℕ∞ω} {U : Set (V 4)} (hw : W.Pane k U)
    {x : V 3} (hx : x ∈ interior disk) (hm : tx 0 x ∈ U) : W.floorData.VacAtΛ (-3) x
  pane_near {W : Wall (flat 4)} {k : ℕ∞ω} {K U : Set (V 4)} (hw : W.Good k U)
    (sub : K ⊆ U) (hU : RelOpen U tube) (temporal : W.h.TemporalOn (fun p : V 4 => p 0) K)
    (time : ∀ p ∈ K, W.h.time p (tx 1 0)) :
    ∃ U', K ⊆ U' ∧ U' ⊆ U ∧ W.Pane k U'
  pane_thread {a : Rep} {k : ℕ∞ω} {U : Set (V 4)} (ht : a.Thread U)
    (hw : a.wall.Good k U) : a.wall.Pane k U
  pane_germ {a : Rep} (hg : a.Germ) : ∃ U, sheet ⊆ U ∧ a.wall.Pane ∞ U

class CompatibleAPI : Prop where
  /-- Formal solutions give genuine solution germs with the same data. -/
  realize {a : Rep} (ha : a.Compatible) : ∃ b : Rep, b.Germ ∧ b.data = a.data

class AdhesionAPI : Prop where
  /-- Two smooth panes with the same physical data interior germ and
  marking edge germ are locally isometric over their common slice.
  Applies also at interior points, where the marking premise is vacuous. -/
  adhere {W W' : Wall (flat 4)} {U U' : Set (V 4)} {x : V 3}
    (hw : W.Pane ∞ U) (hw' : W'.Pane ∞ U') (hx : tx 0 x ∈ U) (hx' : tx 0 x ∈ U')
    (data : W.floorData =ᶠ[𝓝[interior disk] x] W'.floorData)
    (mark : ∀ᶠ y in 𝓝 x, y ⬝ᵥ y = 1 → W.mark (tx 0 y) = W'.mark (tx 0 y)) :
    ∃ D f, tx 0 x ∈ D ∧ D ⊆ U ∧ RelOpen D tube ∧ W.Emb W' ∞ D U' f ∧
      ∀ y, tx 0 y ∈ D → f (tx 0 y) = tx 0 y

end Sweep

namespace Wall.Pane

export Sweep.PaneAPI (restrict downgrade temporal sliced cone_eq floor_cd floor_vac)
export Sweep.AdhesionAPI (adhere)

end Wall.Pane

alias Wall.Good.pane_near := Sweep.PaneAPI.pane_near
alias Rep.Thread.pane := Sweep.PaneAPI.pane_thread
alias Rep.Germ.pane := Sweep.PaneAPI.pane_germ
alias Rep.Compatible.realize := Sweep.CompatibleAPI.realize

lemma IData.Admissible.exists_germ [Sweep.CompatibleAPI] {d : IData} (hd : d.Admissible) :
    ∃ a : Rep, a.Germ ∧ a.data = d := by
  obtain ⟨_, ha, rfl⟩ := hd
  exact ha.realize

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS
