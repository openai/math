module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Flash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.Signal.Defs

/-!
# Signal reach through the creased corridor, in the expanding annulus

Quantitative only in the sense of strict margins on the two sides of
the anchor section (the argument corresponding to negative- and positive-
bracket validation). No dependence on eventual FAR threshold, and no
stability test on horizon lifting across the tangent splice. Manages the
detuning, attaching at a **tangent** station using a crease-branch access,
before launch. Cf. Id3.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon

set_option autoImplicit false

@[expose] public section

noncomputable section

open World Filter Set

/-- Gap to the *fixed seam section*. -/
def gap (H : V 3 → ℝ) (p : V 4) := rad (sp p) - H (angle (sp p))

/-- Annulus cylinder (all times). -/
abbrev room : Set (V 4) := Geometry.shell rim stop

/-- Signal tests with release from a particular early epoch. `x` is the pin position.
`T` is seam time, `H` anchor section radius, `a` marker width.
`-m` is a pre level to be excluded. Post reach works through time margin `h`. -/
structure Beam (ge : V 4 → Mat 4 4) (T : ℝ) (H : V 3 → ℝ) (a : ℝ)
    (x : V 3) (D m h s : ℝ) : Prop where
  early {p q : V 4} : (Lor.ofSlice ge).Causal room p q →
    p 0 = s → q 0 = 0 → 0.135 < rad (sp q)
  exclude {p q : V 4} : (Lor.ofSlice ge).Causal room p q →
    p 0 = s → q 0 = T → -m < gap H q
  through {q : V 4} : q ∈ room → 0.183 ≤ rad (sp q) → q 0 ∈ Icc (min 0 (s+D)) T →
    (Lor.ofSlice ge).Chron room (tx s x) q
  post {q : V 4} : q ∈ room → q 0 ∈ Icc (T - h) T → a / 8 ≤ gap H q →
    (Lor.ofSlice ge).Chron room (tx s x) q
  /-- Late points may be able to walk out to some seam marker,
  or not. Either way: a walk to at most moderately post, or
  lit by the pin. -/
  late {p : V 4} : p ∈ room → p 0 ∈ Ico (T - 4*D) T →
    (Lor.ofSlice ge).Chron room (tx s x) p ∨
      ∃ q : V 4, q 0 = T ∧ gap H q ≤ a / 8 ∧ (Lor.ofSlice ge).Chron room p q

structure Reach (ge : V 4 → Mat 4 4) (T : ℝ) (H : V 3 → ℝ) (a P : ℝ)
    (x : V 3) (D m h : ℝ) : Prop where
  tube : Geometry.Setup ge rim stop
  period : 0 < P
  delay : 0 < D ∧ 4*D < T
  margin : m ∈ Ioo 0 (a / 8)
  width : 0 < h
  flash : Signal.Flash ge univ D 0.137 0.183
  spacious : Signal.Room ge D
  narrow : Geometry.Setup ge 0.135 0.184
  beam : ∀ᶠ k : ℕ in atTop, Beam ge T H a x D m h (-k * P)
  /-- Clear access to low markers on the seam when too late to use Flash through there -/
  low {p : V 4} : p ∈ room → rad (sp p) ≤ 0.135 → p 0 ∈ Ico (T - D) T →
    ∃ q : V 4, q 0 = T ∧ gap H q ≤ -(2 * m) ∧ (Lor.ofSlice ge).Chron room p q

def Shines (ge : V 4 → Mat 4 4) (T : ℝ) (H : V 3 → ℝ) (a P : ℝ) (x : V 3) : Prop :=
  ∃ D m h : ℝ, Reach ge T H a P x D m h

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Beacon
