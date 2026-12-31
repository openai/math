module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.FinishAPI

/-!
# Width of smooth passage

The upper optical strip in the Last Generator Theorem (Aa1), with
width as in Am2.2–3: through this width we are in the *retained*
smooth spacetime and timelike accessible there from M (at Scri,
referring to physical points in a neighborhood).

* `Origin` specifies placement (the strip starts at our sharp fold),
  the optical property, regularity and coordinates of the strip, and
  its relation to the cylinder and to null infinity.
* `Width`: lower bound for the width in the optical coordinate, in
  terms of distance in the angular label sphere. Physical width
  through the last cut; not a conformal regularity enhancement.
* `WidthClause` for assembling the last generator result.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology

namespace World

/-- Strip, completion and cylinder come from a solved workspace;
see `World.ReadyA`, `World.Strip` (in particular `IsStrip`).
Around the outgoing sheet from the separator, from sharp fold to Scri,
we have C¹ coordinates `(u,t,θ)` (strip parameterization `s.F`);
`|u| < s.ε` (positive margin), `0 ≤ t ≤ 1`. The top (`t=1`) is at
null infinity, the rest physical. The coordinate longitudinal
velocity is the future ruling direction of the optical levels;
`θ` a sphere label at the fold. The cylinder's upper part is this
chart at `u = 0`. -/
inductive Strip.Origin : ∀ {N : Mfd 4}, Strip N →
    Lor N → Set N → (V 3 → N) → Set N → Lor N → Set N → Set N →
    Sky N → Cylinder N → Prop where
  | intro {w : Workspace} {s : Strip w.N} {r d gi ge rp G F}
      (sol : w.SolvedA r d gi ge rp G F s) :
      Strip.Origin s w.g (w.preA G s ∩ w.P) w.σ w.P w.h
        (w.preA G s) w.D F (w.cylinder G s)

/-- The smooth passage S (within P) goes through this width of the
whole strip. At a point of Scri the neighborhood condition gives
the whole physical portion of a neighborhood there, i.e., S has
the same Scri continuation locally as P. In particular this applies
at every cut point except possibly the end of the exceptional generator.
The norm on the label sphere here is ambient max norm (equivalent).

Use with `Strip.Origin` and `CausalFacts`. -/
def Strip.Width {N : Mfd 4} (s : Strip N) (c : Cylinder N)
    (P S : Set N) : Prop :=
  ∃ (b : ℝ) (n : ℕ), 0 < b ∧ 0 < n ∧
    (∀ θ : sph 2, b * dist θ.val c.star.val ^ n ≤ s.ε) ∧
    ∀ p ∈ s.dom, p.1 < b * dist p.2.2.val c.star.val ^ n →
      ∀ᶠ y in 𝓝 (s.F p), y ∈ P → y ∈ S

/-- Thus Scri continuation for S locally at every ordinary point of
the last cut (when paired with `CausalConclusionA`). The point
`c.e (1, θ)` uses the angular label of the cylinder. -/
theorem Strip.Width.hood {N : Mfd 4} {s : Strip N} {c : Cylinder N}
    {g h : Lor N} {M P S B D : Set N} {σ : V 3 → N} {F : Sky N}
    (width : s.Width c P S) (origin : s.Origin g M σ P h B D F c)
    (θ : sph 2) (regular : θ ≠ c.star) :
    ∀ᶠ y in 𝓝 (c.e (1, θ)), y ∈ P → y ∈ S := by
  cases origin with
  | intro sol =>
    obtain ⟨b, n, hb, -, -, strip⟩ := width
    rw [Workspace.cylinder_e_upper _ _ _ zero_le_one]
    apply strip _ (sol.strip.central ⟨zero_le_one, le_rfl⟩)
    exact mul_pos hb (pow_pos (dist_pos.mpr (fun e => regular (Subtype.ext e))) _)

end World

/-- Add to the causal conclusion in A. `CausalFacts` pins the same
properties for this choice of S (the only conjunct involving S
in `CausalConclusionA`). In fact we have the width even inside the
chronological future of M in S. -/
def WidthClause (r : ℕ) {N : Mfd 4} (g : Lor N) (M : Set N) (σ : V 3 → N)
    (P : Set N) (h : Lor N) (B D : Set N) (F : Sky N) (c : Cylinder N)
    (a : Bool → ℝ) (γ : Bool → ℝ → Tangent N) : Prop :=
  ∃ (S : Set N) (s : World.Strip N), CausalFacts r true g M σ P c.image S c.good h B D F a γ ∧
    s.Origin g M σ P h B D F c ∧ s.Width c P (g.chronFuture S M)

namespace World

/-- Width addendum at the end of a run. -/
class WidthA [Run] [Chambers] [Closed.Passage] [Worlds] [Skies] [Strips] [EmitterStart] : Prop where
  success : ∀ᶠ n in atTop,
    let w := Worlds.w n
    let G := Closed.Passage.h n
    let s := Strips.s n
    let B := w.preA G s
    let M := B ∩ w.P
    ∀ (a : Bool → ℝ) (γ : Bool → ℝ → Tangent w.N),
      (∀ i, w.Chip EmitterStart.profile M true i (a i) (γ i)) →
      WidthClause Run.r w.g M w.σ w.P w.h B w.D (Skies.sky n)
        (w.cylinder G s) a γ

end World

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
