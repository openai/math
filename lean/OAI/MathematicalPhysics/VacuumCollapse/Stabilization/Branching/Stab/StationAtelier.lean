module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.StationDeck
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab

/-!
# Tape workshops

Near a tuned base, make the same solves with an additional parameter: tape
(in a chosen box). These ateliers also include coordinates for the outer
solver, allowing the outputs to vary. We can alternatively instead vary the
coefficients. Used in probes and genericity (Hp, Xp).
-/

@[expose] public section

set_option autoImplicit false
set_option genSizeOf false
noncomputable section

open SmoothBranching

abbrev View (B : Finset Meter) := Page × Volts B

structure Atelier (θ : Turf) (n : ℕ) (B : Finset Meter) where
  recipe : Recipe
  insert : Page →L[ℝ] Page
  raw : View B → Shot θ n B
  solve : View B → Volts B

variable {θ : Turf} {n : ℕ} {B : Finset Meter}

namespace Atelier

variable (a : Atelier θ n B)

/-- Map from play coordinates to raw coordinates. -/
def level (x : View B) : View B := (x.1, a.solve x)

def play (x : View B) : Shot θ n B := a.raw (a.level x)

/-- Inverse: from raw coordinates to play. -/
def release (x : View B) : View B := (x.1, (a.raw x).read)

/-- Recipe and parameters with tape shift. -/
def feed (s : Console θ) (p : Page) : Feed :=
  s.center (a.recipe.shift (a.insert p))

/-- Algebraic part of chart validity. `U` is the play-domain, `V` the
raw-domain. -/
structure Basic (s : Console θ) (R : ℝ) (U V : Set (View B)) : Prop where
  board : s.board = B
  insert_eq (p : Page) : Function.support p ⊆ Page.box R → a.insert p = Page.long θ p
  seed : a.recipe.seed = s.input
  open_u : IsOpen U
  open_v : IsOpen V
  zero : 0 ∈ U
  level : Set.MapsTo a.level U V
  release : Set.MapsTo a.release V U
  release_level : Set.LeftInvOn a.release a.level U
  level_release : Set.LeftInvOn a.level a.release V
  level_zero : a.level 0 = 0
  play_zero : a.play 0 = ⟨s, 0, 0⟩
  z (x) : x ∈ U → (a.play x).z = a.solve x
  cast (x) : x ∈ U → (a.play x).Cast s (a.feed s x.1)

variable {a} {s : Console θ} {R : ℝ} {U V : Set (View B)}

lemma Basic.read (h : a.Basic s R U V) {x} (hx : x ∈ U) :
    (a.play x).read = x.2 := congrArg Prod.snd (h.release_level hx)

lemma Basic.play_release (h : a.Basic s R U V) {x} (hx : x ∈ V) :
    a.play (a.release x) = a.raw x := congrArg a.raw (h.level_release hx)

lemma Basic.raw_z (h : a.Basic s R U V) {x} (hx : x ∈ V) :
    (a.raw x).z = x.2 :=
  ((congrArg Shot.z (h.play_release hx)).symm.trans (h.z _ (h.release hx))).trans
    (congrArg Prod.snd (h.level_release hx))

end Atelier

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab
