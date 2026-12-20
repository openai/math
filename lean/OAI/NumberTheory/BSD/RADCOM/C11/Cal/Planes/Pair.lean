module

public import OAI.NumberTheory.BSD.RADCOM.C11.Cal.Ticket

/-!
# Plane data (active/safe)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Filter
open scoped Topology

structure Pair (C : Sheet) [C.Tensor] [C.Linear KB] where
  D : Desk C
  p : Bool → Ticket D
  /-- Active variance. -/
  v : Bool → Axis → ℝ

variable {C : Sheet} [C.Tensor] [C.Linear KB] [C.Length] [C.Complete]

namespace Pair
variable (b : Pair C)

def g (j i x y) := (b.p j).lot.gram i i x y

variable [C.Rectangle]

structure Valid (β : Beta) (G : Guard C) : Prop where
  desk : b.D.Valid β G
  valid (j) : (b.p j).Valid
  X (j k) : (b.p j).X = (b.p k).X
  Y (j k) : (b.p j).Y = (b.p k).Y
  atlas (j k) : (b.p j).atlas = (b.p k).atlas
  quiet (x a) : (b.p false).lot.g true x a = 0
  h_active (x) : (b.p true).vh x = b.v false x
  h_safe (x) : (b.p false).vh x ≤
    ((b.v false x + b.g true false x x - b.g false false x x : ℝ) : EReal)
  d_active (x) : (b.p true).vd x = b.v true x
  d_safe (x) : (b.p false).vd x ≤ 0

def moment (α : ℝ) (x y : Axis) :=
  α * ((x ⬝ᵥ y)^2 + 1/2 * (x ⬝ᵥ x) * (y ⬝ᵥ y))

structure Sequence (f : Filter ℕ) (β : Beta) (G : Guard C) (α : ℝ)
    (b : ℕ → Pair C) : Prop where
  valid (n) : (b n).Valid β G
  pos : 0 < α
  v (i x) : Tendsto (fun n => (b n).v i x) f (𝓝 0)
  h (x y) : Tendsto (fun n => (b n).g true false x y - (b n).g false false x y) f (𝓝 0)
  d (x y) : Tendsto (fun n => (b n).g true true x y) f (𝓝 (moment α x y))
  safe (x y) : Tendsto (fun n => ((b n).p false).defect β false x y) f (𝓝 0)
  bound (j i x) : ∃ M, ∀ᶠ n in f, (b n).g j i x x ≤ M
  mix (x y) : Tendsto (fun n => ((b n).p true).lot.gram false true x y)
    f (𝓝 (α * (x ⬝ᵥ y)^2))

end Pair
end OAI.NumberTheory.BSD.RADCOM.C11.CAL
