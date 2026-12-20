module
public import OAI.NumberTheory.EllipticRank.Oscillator.Gaze.Hush
public import OAI.NumberTheory.RankCircuits.Ramp.Screen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}
    {I J B C D : Obj.{0}}

/-- The key is playable and (at leaves in range) factors through y.
So this can be used to provide an auxiliary key when testing another
foil with independent data. -/
def Tunes (k : Keys E) (y : Packet E ⟶ᵢ B) :=
  Playable k ∧ Hears tickDepth k y

theorem tunes_mute (y : Packet E ⟶ᵢ B) : Tunes mute y :=
  ⟨playable_mute,hears_mute y⟩

variable [HFinite I] [HFinite B] [Nonempty B]

/-- A uniform crystal of digits. -/
structure Ferric (z : Packet E ⟶ᵢ I ⟶ᵢ B) : Prop where
  count : (QS 1120000).Mod (hcard I)
  idx : Broad I
  alpha : Broad B
  wire : Broad z
  uniform : hUniform z

variable {z : Packet E ⟶ᵢ I ⟶ᵢ B}

theorem Ferric.wide (h : Ferric z) : WideArrow z := by
  brief [h.idx,h.alpha,h.wire]

namespace Console

open HChannel

variable (c : Console E V)

/-- Proxy certificate for appending an active listener.
The error can grow by finite factors while preserving validity.
Crucially, an extra passive and noisy key is permitted. -/
structure Foil (z : Packet E ⟶ᵢ I ⟶ᵢ B) (f : I ⟶ᵢ ℝˢ)
    (l : Keys E) : Prop where
  ferric : Ferric z
  tunes : Tunes l z
  cover {C : Obj.{0}} {y : Packet E ⟶ᵢ C} {K : PipeKey E}
    (a : WideArrow y) (ind : hIndep z y)
    (t : Tuneful K) (h : Keyed y K) {j : ℕˢ} (hj : j < 2^tickDepth) :
    ((c.leaf (prod K (l j))).d (c.leaf K + c.beam (face z (screen f j)))).val ≺ U^519

/-- Ideal deterministic tint of the base k by the digits. -/
def tint (k : Keys E) (z : Packet E ⟶ᵢ I ⟶ᵢ B) (f : I ⟶ᵢ ℝˢ) :=
  bake tickDepth (fun j => c.leaf (k j) + c.beam (face z (screen f j)))

/-- Gaussian displacement. -/
structure Brim (X Y : V.Pt) (cost : ℝˢ) : Prop where
  dsq : (X.d Y).val ^ 2 =ₐ[topS.v] cost
  tail (a) : X.tail Y a = Normal.rtail (X.d Y) a
