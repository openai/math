module

public import OAI.NumberTheory.Langlands.BlochKato.HS.Trace
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Replay: energy transfer through ultralimits

Various completions, restrictions, and changes of units used here preserve
trace bounds. A sufficient criterion is convergence on the joint domain
and envelope recovery (joint and separate); no lift convergence needed for
points only in the pure horizontal or vertical domain.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.HS

open Filter
open scoped Topology RealInnerProductSpace

variable {I X H : Type*} {Y : I → Type*}
  [PseudoMetricSpace X] [∀ i, PseudoMetricSpace (Y i)]

/-- Recovery map on the pair. New units = `r` old units of distance,
`r²` units for degrees, surplus, intercept and w. Also allows
additive shifts ch,cv in old units (typically useful when r=1).
-/
structure Replay (U : UFrame I) (D : DegreePair X)
    (F : ∀ i, DegreePair (Y i)) where
  play : ∀ i, X → Y i
  r : I → ℝ
  pos (i) : 0 < r i
  ch : I → ℝ
  cv : I → ℝ
  sep (x y) : Tendsto (fun i => dist (play i x) (play i y) / r i)
    U.f (𝓝 (dist x y))
  mem {x} : x ∈ D.dom → ∀ᶠ i in U.f, play i x ∈ (F i).dom
  h {x} : x ∈ D.dom →
    Tendsto (fun i => ((F i).h (play i x) - ch i) / r i ^ 2) U.f (𝓝 (D.h x))
  v {x} : x ∈ D.dom →
    Tendsto (fun i => ((F i).v (play i x) - cv i) / r i ^ 2) U.f (𝓝 (D.v x))
  hM {a} : 0 < a → ∀ x,
    Tendsto (fun i => ((F i).h.M a (play i x) - ch i) / r i ^ 2) U.f (𝓝 (D.h.M a x))
  vM {a} : 0 < a → ∀ x,
    Tendsto (fun i => ((F i).v.M a (play i x) - cv i) / r i ^ 2) U.f (𝓝 (D.v.M a x))
  mixM {a b} : 0 < a → 0 < b → ∀ x,
    Tendsto (fun i => (((F i).mix a b).M 1 (play i x) - (a * ch i + b * cv i)) / r i ^ 2)
      U.f (𝓝 ((D.mix a b).M 1 x))

variable {U : UFrame I} {D : DegreePair X} {F : ∀ i, DegreePair (Y i)}

/-- Any competitor recovering a joint-domain point. -/
structure Replay.Imits (R : Replay U D F) (x : X) (y : ∀ i, Y i) : Prop where
  close : Tendsto (fun i => dist (y i) (R.play i x) / R.r i) U.f (𝓝 0)
  mem : ∀ᶠ i in U.f, y i ∈ (F i).dom
  h : Tendsto (fun i => ((F i).h (y i) - R.ch i) / R.r i ^ 2) U.f (𝓝 (D.h x))
  v : Tendsto (fun i => ((F i).v (y i) - R.cv i) / R.r i ^ 2) U.f (𝓝 (D.v x))

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Output trace, with weak recovery of differences. -/
structure Replay.Playback (R : Replay U D F) (w : X → H)
    (W : ∀ i, Y i → H) (c : ℝ) : Prop where
  trace : Trace D w c
  near {x y} : x ∈ D.dom → R.Imits x y →
    Tendsto (fun i => dist (W i (y i)) (W i (R.play i x)) / R.r i ^ 2) U.f (𝓝 0)
  weak {x y} : x ∈ D.dom → y ∈ D.dom → ∀ z : H,
    Tendsto (fun i => ⟪W i (R.play i x) - W i (R.play i y), z⟫ / R.r i ^ 2)
      U.f (𝓝 ⟪w x - w y, z⟫)

/-- Trace lower bounds in target units (liminf ≥ c). -/
def Replay.Ready (R : Replay U D F) (W : ∀ i, Y i → H) (c : ℝ) : Prop :=
  ∀ c' < c, ∀ᶠ i in U.f, Trace (F i) (W i) (R.r i ^ 2 * c')

end OAI.NumberTheory.Langlands.BlochKato.HS
