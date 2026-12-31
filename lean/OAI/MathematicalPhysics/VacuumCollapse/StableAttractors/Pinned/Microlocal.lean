module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Hearing
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned.Mic.MicPropagation

-- internal

/-!
# Microlocal propagation and extraction [V M]

Interface to the local microlocal arguments on a hypothetical dual.
Setup in `World`, `Hearing`, etc.; the dual here is the shade D.
Proof path (helpers namespace `Mic`):

* `MicBase`: listening, conicity, extraction.
* `MicAlgebra`: activity vs wave front (`active`, `front`),
  characteristicity on clean region, smooth-data test.
* `MicPropagation`: transverse and axis-crossing rules.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned

set_option autoImplicit false
public section
noncomputable section

open Focus Aug Set Filter Topology Ray Pinned.Track
variable {c : Source.Config} {j : Job c} {v : j.Venue} {K : Scale}
  {p : ℋ (Play c)} {D : Shade j K p}

theorem Shade.WF.scale {x ξ : X 4} (hw : D.WF x ξ) {r : ℝ} (hr : 0 < r) :
    D.WF x (r • ξ) := /-impl-/
  Mic.wf_scale hw hr

theorem Heard.scale {x ξ : X 4} {f : ℋ Field} (hf : Heard K f x ξ) {r : ℝ} (hr : 0 < r) :
    Heard K f x (r • ξ) := /-impl-/
  Mic.heard_scale hf hr

namespace Shade.Valid

variable [c.Ready] (h : D.Valid v)
include h

/-- Around clean events at time zero, localized standard smooth data with no slots
have negligible pairing with the dual. -/
theorem smooth_at_zero {y : X 3} (hy : X.cons 0 y ∈ clean j) :
    ∃ U ∈ 𝓝 y, ∀ x : State c, (∀ k, x.Has k) → x.slots = 0 →
      (∀ z ∈ j.base.slice 0, z ∉ U → x.decode.pair z = 0) →
      K.Negl (D.ℓ 0 x) := /-impl-/
  Mic.smooth_at_zero h hy

/-- For a localized test, a non-negligible response identifies a point and direction
both in the dual wave front and heard in the test. -/
theorem extract {a b : ℋ ℝ} {l r : ℝ} (ha : Cv a l) (hb : Cv b r)
    (hab : Ev (a < b ∧ b ≤ a+j.root.L)) {f : ℋ Field}
    (hf : Tail.CMod K (c.r+600) f)
    (hu : ∀ y : ℋ (X 4), Ev (f y ≠ 0) → ∃ x ∈ j.arena, Cv y x ∧ x 0 ∈ Ioo l r)
    (hn : ¬ K.Negl (D.listen a b f)) :
    ∃ (y : ℋ (X 4)) (x ξ : X 4), Ev (f y ≠ 0) ∧ Cv y x ∧ D.WF x ξ ∧ Heard K f x ξ := /-impl-/
  (Mic.extract_strong h ha hb ⟨hab, ha.dom⟩ hf hu hn).2

theorem active {x ξ : X 4} (hw : D.WF x ξ) : D.Active x := /-impl-/
  Mic.active h hw

theorem front {x : X 4} (hx : x ∈ clean j) (ha : D.Active x) : ∃ ξ, D.WF x ξ := /-impl-/
  Mic.front h hx ha

/-- Covectors are characteristic, given as signed rays. -/
theorem characteristic {x ξ : X 4} (hx : x ∈ clean j) (hw : D.WF x ξ) :
    ∃ (σ : ℝ) (z : Phase 3), σ ≠ 0 ∧ z.2 ≠ 0 ∧
      finger j.G σ (x 0) z = (x, ξ) := /-impl-/
  Mic.characteristic h hx hw

/-- Near a transverse step: dual wave front propagates forwards between clean events;
primal Probe towards the past from a clean event. -/
theorem transverse {t : ℝ} {z : Phase 3} (hz : z.2 ≠ 0)
    (ht : Transverse j t z) {U : Set (X 4)}
    (hu : IsOpen U) (hu' : event t z ∈ U) :
    ∀ᶠ szr : (ℝ × Phase 3) × ℝ in 𝓝 ((t, z), t),
    ∀ σ : ℝ, σ ≠ 0 →
      let a := finger j.G σ szr.1.1 szr.1.2
      let b := path j.G σ szr.1.1 szr.1.2 szr.2
      a.1 ∈ clean j →
      (szr.1.1 < szr.2 → b.1 ∈ clean j → D.WF a.1 a.2 → D.WF b.1 b.2) ∧
      (szr.2 < szr.1.1 → Probe K p U a.1 a.2 b.1) := /-impl-/
  Mic.transverse h hz ht hu hu'

/-- The indicated crossing excludes wave front on the approaching ray. -/
theorem crossing {σ t : ℝ} {z : Phase 3} (hs : σ ≠ 0) (hz : z.2 ≠ 0)
    (hi : z.1 = j.D.o) (ht : (finger j.G σ t z).2 0 ≠ 0) :
    ∀ᶠ s in 𝓝[<] t, let a := path j.G σ t z s
      a.1 ∈ clean j → ¬ D.WF a.1 a.2 := /-impl-/
  Mic.crossing h hs hz hi ht

end Shade.Valid

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Pinned
