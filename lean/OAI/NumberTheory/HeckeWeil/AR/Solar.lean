module

public import OAI.NumberTheory.HeckeWeil.AR.GeometryDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter

/-- Constant-speed ray, ignoring arguments < 0. -/
def IsRay {X : Type*} [MetricSpace X] (p : ℝ → X) : Prop :=
  ∀ ⦃s t : ℝ⦄, 0 ≤ s → 0 ≤ t → dist (p s) (p t) = |s - t| * dist (p 0) (p 1)

def rayPair {X : Type*} [Cat X] (p : ℝ → X) (z : X) : ℝ :=
  limUnder atTop (fun (t : ℝ) => (size (p t) ^ 2 - dist (p t) z ^ 2) / (2 * t))

/-- Directions at infinity (with speed). -/
@[ext] structure Tits (X : Type*) [Cat X] where
  path : ℝ → X
  isRay : IsRay path
  nonpos ⦃s⦄ : s ≤ 0 → path s = 0

instance {X : Type*} [Cat X] : CoeFun (Tits X) (fun _ => ℝ → X) := ⟨Tits.path⟩

/-- Ray motion for positive time from any starting point. -/
def flow {X : Type*} [Cat X] (D : Tits X) (x : X) (t : ℝ) : X :=
  letI : Nonempty X := ⟨x⟩
  limUnder atTop (fun s => chord x (D s) (Set.projIcc 0 1 zero_le_one (t / s)))

/-- Solar map: core metric properties (enough, e.g., for the charge limit). -/
structure IsSolar {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) : Prop where
  size (x : X) : AR.size (R x) = AR.size x
  dist_le (x y : X) : dist (R x) (R y) ≤ dist x y

/-- A solar map commuting with scalar translations. -/
structure AxialSolar {X Y : Type*} [AxialCone X] [Axial Y] (R : X → Y) : Prop
    extends IsSolar R where
  shift (x : X) (t : ℝ) : R (AR.shift x t) = AR.shift (R x) t

/-- Specialization on the BT space.
For specialization on indicators see `AngleAPI`. -/
structure OrderedSolar {X Y : Type*} [BTCone X] [WBT Y] (R : X → Y) : Prop
    extends AxialSolar R where
  mono : Monotone R

def charge {X Y : Type*} [Cone X] [Cat Y] (R : X → Y) (x : X) : Y → ℝ :=
  rayPair (fun t => R (dil t x))

end OAI.NumberTheory.HeckeWeil.AR
