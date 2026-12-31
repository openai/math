module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Models
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PotentialSynthesis.Statement
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Asymptotic.Wind.Ambient
public import OAI.Analysis.AsymptoticField.VectorRepresentation

/-!
# Winding kit

Spine: winding at angle zero. On rooms as in the general Twin step.
On the whole ward (rooms and bridges), the charted formula has linear
longitude and is locally a homothety in transverse coordinates.
Buffers are represented by a smooth cutoff (`warm`, 1 on the heart).
Use nested domains `{p | s ≤ warm p}` (0 < s < 1), in the common
circular chart.

Split: division of a winding between the two rooms, with constant
derivative of longitude and with selected cross sections pre-rotated
for direction tests.

The kit includes compatibility with real representatives of the
geometric model for playback in the later arguments.
-/

open OAI.Analysis.AsymptoticField Hyperfinite
open PlanarIsometry OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.Asymptotic.Wind

open Set
open scoped Hyper FastCol FastVector

variable [Scale]

/-! ## Zero angles -/

/-- Zero angles to this depth. -/
def zeros (n : Hyper ℕ) : Hyper (List Ang) :=
  ⌜List.replicate ↧n 0⌝

section
omit [Scale]

theorem zeros_zero : zeros 0 = .nil := by
  unfold zeros
  transfer i
  rfl

theorem zeros_add (i j : Hyper ℕ) : zeros (i + j) = zeros i ++ zeros j := by
  unfold zeros
  transfer z
  exact List.replicate_add _ _ _

theorem zeros_length (i : Hyper ℕ) : (zeros i).length = i := by
  unfold zeros
  transfer z
  simp

theorem zeros_get {i j : Hyper ℕ} (h : i < j) : (zeros j).get i = 0 := by
  unfold zeros
  transfer z [h]
  simp [h]

end

theorem Single.fits.zeros {s : Single} {i} (h : s.fits i) : s.fits (Wind.zeros i).length := by
  rwa [zeros_length]

/-! ## Ward -/

/-- Chart coordinate center of each room. B=true (right), A=false (left). -/
def desk (b : Bool) : AsymptoticVector3 := if b then ![4, 0, 0] else 0

/-- Extend Twin with the zero-angle geometry on both rooms and bridges. -/
structure Ward where
  warm : AsymptoticVector3 → 𝓡
  spine : Hyper ℕ → AsymptoticVector3 → AsymptoticVector3

namespace Ward
variable (w : Ward)

/-- Positive-temperature zone containing both rooms. -/
def zone : Set AsymptoticVector3 := {p | 0 < w.warm p}

/-- Hot core. Landing zone (for positive depth). -/
def heart : Set AsymptoticVector3 := {p | w.warm p = 1 ∧ p 0 ∈ Icc (-0.4) 4.4 ∧ |p 1| ≤ 0.4}

/-- Ward guarantees for one depth. -/
structure Spine (t : Twin) (n : Hyper ℕ) : Prop where
  reg : Regular (w.spine n)
  jet (p) : JetBound {v | ‖v‖ ≤ ‖t.s.len n‖⁻¹} (hor ∘ w.spine n) p 1
  repeats : Repeats (hor ∘ w.spine n)
  longitude (p) : w.spine n p 2 = t.s.len n * p 2
  horizontal (p) (hp : p ∈ w.zone) (v : AsymptoticVector3) (hv : v 2 = 0) :
    dirDerivWithin univ v (w.spine n) p = t.s.wid n • v
  placed (p) (hp : p ∈ w.zone) :
    t.ambient (zeros n) (ring p) = t.s.size n • ring (w.spine n p)
  returns : Returns w.zone w.heart n (w.spine n)

theorem heart_subset : w.heart ⊆ w.zone :=
  fun _ hx => one_pos.trans_eq hx.1.symm

theorem Spine.image {t n} {w : Ward} (h : w.Spine t n) : MapsTo (w.spine n) w.zone w.zone :=
  h.returns.mapsTo Subset.rfl w.heart_subset

structure Base (t : Twin) : Prop where
  warm_regular : Regular w.warm
  warm_repeats : Repeats w.warm
  warm_jet (p) : JetBound {v | ‖v‖ ≤ 1} w.warm p 1
  warm_range (p) : w.warm p ∈ Icc 0 1
  warm_room (b) (p) (hp : p ∈ strip 1) : w.warm (desk b + p) = 1
  rim : w.zone ⊆ rim
  spine {n} : t.s.fits n → w.Spine t n
  ni : NearlyInternalOn (Function.uncurry w.spine) {p | t.s.fits p.1}

/-- Includes shift transport (exposed in interface; follows for the kit
from the other conditions). -/
structure Law (t : Twin) : Prop extends w.Base t where
  push {n} (hn : t.s.fits n) (T : Leaf) : T.Periodic → ∃ S : Leaf, S.Periodic ∧
    ∀ τ, ‖τ‖ < 1 → ∀ p, 0.5 ≤ w.warm p →
      S.fly τ (w.spine n p) = w.spine n (T.fly (τ / t.s.len n) p)

end Ward

/-! ## Split -/

/-- Point in slot i, output phase in [a,b]. -/
def Cast.atSlot (c : Cast) (i : Fin c.k) (a b z : 𝓡) : Prop :=
  ∃ n ∈ cInt, (c.degree : 𝓡) * (z - n) - c.d * (i.val : 𝓡) ∈ Icc a b

/-- Splitting placement from a room into a ward. -/
structure Split where
  scale : 𝓡
  shrink : 𝓡
  angle : 𝓡 → 𝓡
  offset : 𝓡 → AsymptoticVector2
  move : AsymptoticSynthesis.Travel
  rad : 𝓡

namespace Split
variable (s : Split)

/-- Split, in circular coordinates. -/
def place (c : Cast) (p : AsymptoticVector3) :=
  mk3 (s.shrink • O2.rotate2 (s.angle (p 2)) (hor p) + s.offset (p 2))
    ((c.degree : 𝓡) * p 2)

structure Base (w : Ward) (c : Cast) : Prop where
  scale_ge : 1 ≤ s.scale
  scale_norm : ‖s.scale‖ = 1
  shrink_pos : 0 < s.shrink
  shrink_norm : ‖s.shrink‖ = 1
  det : s.scale ^ 3 * s.shrink ^ 2 * c.degree = 1
  angle_regular : Regular s.angle
  offset_regular : Regular s.offset
  angle_periodic {n} : n ∈ cInt → Function.Periodic s.angle n
  offset_periodic {n} : n ∈ cInt → Function.Periodic s.offset n
  angle_jet (z) : JetBound {v | ‖v‖ ≤ 1} s.angle z 1
  offset_jet (z) : JetBound {v | ‖v‖ ≤ 1} s.offset z 1
  request : AsymptoticSynthesis.Request 0 s.rad s.move
  rad_ge : 1 ≤ s.rad
  rad_norm : ‖s.rad‖ = 1
  placed (p) (hp : p ∈ strip 1.2) :
    s.move.f 1 (ring p) = s.scale • ring (s.place c p)
  heart : MapsTo (s.place c) (strip 1.2) w.heart
  left (p) (hp : p ∈ strip 1.2) (i) :
    c.atSlot i 0.25 0.75 (p 2) → s.place c p ∈ strip 0.4
  right (p) (hp : p ∈ strip 1.2) :
    (∀ i, ¬c.atSlot i (-0.1) 1.1 (p 2)) → s.place c p - desk true ∈ strip 0.4
  angle_eq (z) (i) : c.atSlot i (-1) 2 z → s.angle z = fixed (c.dir i)

/-- Includes shift transport (exposed in interface; follows for the kit
from the other conditions). -/
structure Law (w : Ward) (c : Cast) : Prop extends s.Base w c where
  push (T : Leaf) : T.Periodic → ∃ S : Leaf, S.Periodic ∧
    ∀ τ, ‖τ‖ < 1 → ∀ p ∈ strip 1,
      S.fly τ (s.place c p) = s.place c (T.fly (τ / c.degree) p)

end Split

/-! ## Synchronization with real models -/

namespace Twin

/-- Twin matched to real models: play the requests and recover
specified sequences of ambient endpoint maps in both directions. -/
structure Taken (t : Twin) (T : RepresentativeSequence VortexWinding.Twin)
    (r : 𝓡) : Prop extends t.Law r where
  r_ge : 1 ≤ r
  r_norm : ‖r‖ = 1
  /-- Real models fit synthesis hypotheses at low cost (with a
  factor of two on the radius for convenience in playback). -/
  ready : ∃ R N : RepresentativeSequence ℝ, Represents R r ∧ N ≼ 1 ∧
    Ev i, 1 ≤ 2 * R i ∧ 2 * R i ≤ N i ∧ PotentialSynthesis.Device.Input (2 * R i) (N i) (T i).sail
  move_v ⦃u s y x⦄ : Represents u s → VRep y x →
    VRep (fun i => (T i).sail.velocity (u i) (y i)) (t.move.v s x)
  len {n n'} : t.s.fits n → Hyper.mk n' = n →
    Represents (fun i => ((T i).m : ℝ) ^ n' i) (t.s.len n)
  size {n n'} : t.s.fits n → Hyper.mk n' = n →
    Represents (fun i => ((T i).L : ℝ) ^ n' i) (t.s.size n)
  tilt {l l' θ θ'} : t.s.fits (Hyper.length l) → Hyper.mk l' = l → Hyper.mk θ' = θ →
    Represents (fun i => (T i).tilt (l' i) (θ' i)) (t.s.tilt l θ)
  ambient {l l' y x} : t.s.fits (Hyper.length l) → Hyper.mk l' = l → VRep y x →
    VRep (fun i => (T i).ambient (l' i) 1 (y i)) (t.ambient l x)
  ambient_symm {l l' y x} : t.s.fits (Hyper.length l) → Hyper.mk l' = l → VRep y x →
    VRep (fun i => ((T i).ambient (l' i)).symm 1 (y i)) ((t.ambient l).symm x)

end Twin

/-- The kit includes improving real models (`k` infinite)
with slow-growth budget `P`. -/
structure Kit where
  T : RepresentativeSequence VortexWinding.Twin
  W : RepresentativeSequence VortexWinding.Ward
  k : RepresentativeSequence ℕ
  P : RepresentativeSequence ℝ
  t : Twin
  r : 𝓡
  w : Ward
  s : Split

structure Kit.Valid (b : Kit) (c : Cast) : Prop where
  big : (Hyper.mk b.k).Big
  slow : b.P ≼ 1
  law (i) : (b.T i).Law (b.k i)
  real (i) : (b.W i).Law (b.T i) (b.P i)
  /-- The square root of degree is within budget. -/
  degree (i) : ((b.T i).d : ℝ) ≤ b.P i
  twin : b.t.Taken b.T b.r
  warm_represents ⦃y x⦄ : VRep y x → Represents (fun i => (b.W i).warm (y i)) (b.w.warm x)
  ward : b.w.Law b.t
  split : b.s.Law b.w c

end VorticityPreparation.Asymptotic.Wind

/-! ## Assembly classes -/

namespace VorticityPreparation.LaunchDepth

open Analysis.AsymptoticField Asymptotic.Wind

/-- The chosen slots. -/
class Roster where
  cast : Cast

/-- The chosen winding geometry. -/
class Cabinet [Scale] where
  kit : Kit

/-- Guarantees on the chosen kit. -/
class Stocked [Scale] [Roster] [Cabinet] : Prop where
  valid : Cabinet.kit.Valid Roster.cast

end VorticityPreparation.LaunchDepth

end

end OAI.MathematicalPhysics.NavierStokes
