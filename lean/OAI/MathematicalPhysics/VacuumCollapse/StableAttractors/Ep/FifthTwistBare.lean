module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TwistScreen
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterBare

/-!
# Twist for the pared row

Beam.7.

`BareTwist` class packages these rules after good design/installation.
See the proof `bareTwist`. Velocity and phase compatibility
use the ideal affine geometry. All profile positions and velocities
in width units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Fifth
variable [Epoch]

/-- Output label convention: velocity-forward and position-backward.
Shift estimates through the wire hold down to the indicated **ordinary**
cap. Thus `Receipt g i a T B` is used for a link `i`, and
`Receipt g i z id id` for a print delivery. -/
inductive Receipt (g : ℋ Gate) (i : ℋ Addr) :
    ℝ → ℋ (X 3 → X 3) → ℋ (X 3 → X 3) → Prop where
  | link : Ev (i ∈ g.links) → Receipt g i a (g.tx i).A.mv (g.tx i).back
  | printing : Ev (g.Printing i) → Receipt g i z id id

/-- Profiles rapid at indicated width cap. -/
def LeafOK (g : ℋ Gate) (k : ℋ Addr) (x : ℝ) (u : ℋ (Addr → Profile)) : Prop :=
  ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) → ∃ c : ℝ, K.Rapid x c (u i)

/-- Frequency convention for signed or positive inputs. -/
def leafFreq (signed : Bool) (g : Gate) (k i : Addr) (ω : X 3 → ℝ) : X 3 → ℝ :=
  if signed then fun w => (g.recipe.row k).tone 1 i * ω w else ω

/-- Pared-row twist, cap improvement and locality. -/
structure BareLaws (signed : Bool) (g : ℋ Gate) (k : ℋ Addr)
    (y₀ : ℝ) (T B : ℋ (X 3 → X 3))
    (op : ℋ (LF → (Addr → Profile) → Profile)) : Prop where
  /-- Transfer the input twist test through the pared row. -/
  twist {y : ℝ} (hy : y₀ ≤ y ∧ y ≤ 0.051)
      {f : ℋ (ℝ → LF)}
      (hf : ∀ t : ℋ ℝ, K.Bd 0 t → LFGood y 1.001 (f t))
      (hp : lfView.Plot .arc f)
      {d : ℋ (X 4)} {ω : ℋ (Addr → X 3 → ℝ)}
      (hd : K.Fine (y - a) d) (hs : ShiftRow g k d ω)
      {u : ℋ (ℝ → Addr → Profile)}
      (hu : ∀ t : ℋ ℝ, K.Bd 0 t → LeafOK g k (0.051 - a) (u t))
      (ht : ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        K.Twists ((g.label i).proj.mv d) (leafFreq signed g k i (ω i)) (fun t => u t i)) :
    K.Twists (T ((g.label (g.recipe.row k).out).proj.mv d))
      (fun w => ω (g.recipe.row k).out (B w)) (fun t => op (f t) (u t))

  /-- Thus improve any rough output cap if the row permits screenwise motion. -/
  cap {y : ℝ} (hy : y₀ ≤ y ∧ y ≤ 0.051) {τ : ℋ (X 4)}
      (hg : GlideRow (y - a) g k τ)
      {f : ℋ LF} (hf : LFGood y 1.001 f)
      {u : ℋ (Addr → Profile)} (hu : LeafOK g k (y - a) u)
      {x c : ℝ} :
    K.Rapid x c (op f u) → K.Rapid (y - a) c (op f u)

  /-- A non-negligible output needs simultaneous contact of input supports. -/
  contact {f : ℋ LF} (hf : LFGood 0.051 1.001 f)
      {u : ℋ (Addr → Profile)} (hu : LeafOK g k (0.051 - a) u)
      {w : ℋ (X 3)} (hw : ¬ K.Negl (op f u w)) :
    ∃ p : ℋ (X 4), K.Bd 0 p ∧
      K.Bd (-0.5) (B w - (g.label (g.recipe.row k).out).proj.mv p) ∧
      ∀ i : ℋ Addr, Ev (i ∈ (g.recipe.row k).inputs) →
        ∃ v : ℋ (X 3), K.Bd (-0.5) (v - (g.label i).proj.mv p) ∧ ¬ K.Negl (u i v)

  /-- With quadratic phase: support correspondence via the screen. -/
  screen {τ : ℋ (X 4)} (hs : SingleScreen (χ / 4) g k τ)
      {f : ℋ LF} (hf : LFGood (a + χ / 4) 1.001 f)
      {u : ℋ (Addr → Profile)} (hu : LeafOK g k (χ / 4) u)
      {w : ℋ (X 3)} (hw : ¬ K.Negl (op f u w))
      {i : ℋ Addr} (hi : Ev (i ∈ (g.recipe.row k).inputs)) :
    ∃ v : ℋ (X 3),
      K.Bd (-(χ / 8)) (v - (g.label i).proj.mv
        (((g.label (g.recipe.row k).out).screen τ).mv (B w))) ∧
      ¬ K.Negl (u i v)

/-- At launch and after the following wire. With and without the receipt normalization,
and in particular for the operation `Gate.bare` on positive-frequency inputs. -/
class BareTwist : Prop where
  launch {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (j : ℋ ℤ) :
    BareLaws true g k a id id (fun f => rowOp f g j (g.recipe.row k) 1)

  step {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (j : ℋ ℤ) {y₀ : ℝ} {T B : ℋ (X 3 → X 3)}
      (h : Receipt g (g.recipe.row k).out y₀ T B) :
    BareLaws true g k y₀ T B (fun f => rowStep f g j (g.recipe.row k) 1)

  rawBare {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (j : ℋ ℤ) {y₀ : ℝ} {T B : ℋ (X 3 → X 3)}
      (h : Receipt g (g.recipe.row k).out y₀ T B) :
    BareLaws true g k y₀ T B (fun f => g.rawBare f j k 1)

  bare {g : ℋ Gate} (hg : OnBoard g) {k : ℋ Addr} (hk : Ev (k ∈ g.recipe.keys))
      (j : ℋ ℤ) {y₀ : ℝ} {T B : ℋ (X 3 → X 3)}
      (h : Receipt g (g.recipe.row k).out y₀ T B) :
    BareLaws false g k y₀ T B (fun f => g.bare f j k)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
