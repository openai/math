module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailHistory
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Answer
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Approx
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob

/-!
# Approximate pair-probe cube

Interface at the handoff from the construction of an approximate pair
of probes to the repair to genuine solutions. [V] J2.3 and subsequent
uses.

The cube step is `1/J`, negligible at scale `K` (in application, chosen
not too small compared with forcing errors). The forced plays all have
the same frame; the conditions use normalized cube differences of
profiles, metric fields and forces. `Approx` extends these conditions
with wave information.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Duet

open Beat Tail Aug

open ER Veil
open Source (Config Slots)

open Set Filter Topology

variable {c : Config}

abbrev step (J : Scale) : ℋ ℝ := J.val⁻¹

/-- Aligned metric cube. -/
def pullCube (p : Cube (Play c)) : Cube TenF :=
  fun i j => (p i j).pull

variable (s : Station c) (D : Wedge.Drum) (B : Set (X 3))
variable (mode : Mode) (r : Trip) (a : Bool → Target) (φ : Bool → ScalF) (F ε : ℝ)
variable (K J : Scale)

/-- Condition that an aligned metric cube is smooth and close enough to
the forced one (after normalized differences). This way we needn't require
the forced metrics themselves to be internally smooth in the
interior (`sym` still gives all standard orders near a point of interior). -/
structure Transfer (p : ℋ (Cube (Play c))) (g : ℋ (Cube TenF)) : Prop where
  smooth : Ev (∀ i j, COn ⊤ (g i j) (interior D.wedge))
  tiny (i j) (x : ℋ Pt) (x₀ : Pt) (_ : x₀ ∈ interior D.wedge) (_ : Cv x x₀) (σ : ℝ) :
    K.g.Sym ⊤ (Cube.diff (step J) g i j - Cube.diff (step J) (pullCube p) i j)
      x (fun _ => K.val) (K.val ^ σ)
  low (i j) (x : ℋ Pt) (_ : Ev (x ∈ interior D.wedge)) :
    K.Negl ((Cube.diff (step J) g i j - Cube.diff (step J) (pullCube p) i j) x)

/-- Forced cube in the arena.
`B` is the allowed set for profile supports.
-/
structure _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Repair.ForcedCube (p : ℋ (Cube (Play c))) : Prop where
  isStep : IsStep K (step J)
  center : Ev (p.center = s.deckPlay D)
  fixed : Ev (∀ i j, (p i j).toStage = (s.deckPlay D).toStage ∧
    (p i j).rates = s.v ∧ (p i j).slots = s.slots)
  solves : Ev (∀ i j, (p i j).Solves)
  profile : Ev (∀ i j, Source.Valid (p i j).profile ∧ tsupport (p i j).profile ⊆ B)
  msg (i j) (_ : i ≠ none ∨ j ≠ none) (n : ℕ) :
    CMod K n (Cube.diff (step J) (fun i j => (p i j).profile) i j)
  force (i j) : ∃ b : ℋ ℝ, J.Bd (-1) b ∧
    Ev (CBd (forceReg c) (Cube.diff (step J) (fun i j => (p i j).force) i j) b)
  metric (i j) (_ : i ≠ none ∨ j ≠ none) :
    CMod K (99 * c.r / 100) (Cube.diff (step J) (fun i j => (p i j).G) i j)
  tail (i j) (_ : i ≠ none ∨ j ≠ none) :
    CMod K (c.r + 17000) (Cube.diff (step J) (fun i j => (p i j).tail) i j)
  sym (i j) (x : ℋ Pt) (x₀ : Pt) (_ : x₀ ∈ interior D.wedge) (_ : Cv x x₀) :
    K.g.Sym ⊤ (Cube.diff (step J) (pullCube p) i j) x (fun _ => K.val) (K.val ^ 10)

/-- Forced cube with the requested waveforms and tail decay; we ask
that these survive any `Transfer`, as needed in PBH after repair. -/
structure Approx (p : ℋ (Cube (Play c))) : Prop extends PBH.Repair.ForcedCube s D B K J p where
  wave {g : ℋ (Cube TenF)} : Transfer D K J p g → Waveforms s mode r a φ F ε K (step J) g
  fades {g : ℋ (Cube TenF)} : Transfer D K J p g → mode = .forward →
    ∃ U ∈ 𝓝 r.z, ∃ t : ℝ, ∀ z : ℋ Z, Ev (z ∈ tailTube s U t) →
      ∀ i j, (i ≠ none ∨ j ≠ none) → K.Negl (Cube.diff (step J) g i j z.1)

end Duet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
