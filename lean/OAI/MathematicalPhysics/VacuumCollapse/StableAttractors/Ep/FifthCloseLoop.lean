module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClosePlant
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitTapeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthProfileOps

/-!
# Loop geometry for the contraction

Bounds, synchronization and charts on desk space; also basic algebra
for cut estimates used to prove regularity in all three stages.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
public section
noncomputable section

namespace Desk

@[expose] section
variable [Epoch]

local notation "Ω" => (workV 20)

/-- Boundedness at given growth. Always on work20. -/
def Bound (x g : ℝ) (d : ℋ Desk) : Prop :=
  (range Ω x (-g)).good d

def Sync (τ : RefTime) : ℋ Desk → ℋ Desk → Prop :=
  (range Ω 0 0).agrees τ

def Plots : ℋ (ℝ → Desk) → Prop :=
  (range Ω 0 0).plot

def rough (x : ℝ) : Range Desk := range Ω x b

/-- Put in waves (without changing coordinates). -/
structure Dressing (W : ℋ (Desk → Desk)) (x : ℝ) : Prop where
  regular : Regular (rough x) (Machine.box x) W
  gain {d : ℋ Desk} : (rough x).good d → Bound x (-(1.1*b)) (W d - d)

/-- Change of variables on a stronger unit ball (predicate `P`),
between loop coordinates and the underlying field and cuts. -/
structure Chart (roll unroll : ℋ (Desk → Desk)) (x : ℝ)
    (P : (ℋ Desk) → Prop) : Prop where
  /-- Realize raw inputs. -/
  regular : Regular ((rough x).on P) (rough x) roll
  /-- Choose coordinates from inputs. -/
  inverse : ∃ c : ℝ, Regular (rough x) (range Ω x c) unroll
  left {d : ℋ Desk} : P d → Sync .here (unroll (roll d)) d
  right {d : ℋ Desk} : (rough x).good d → P (unroll d) → Sync .here (roll (unroll d)) d

/-- One iteration. -/
def step (M : Machine) (W roll : Desk → Desk) (d : Desk) : Desk :=
  d - M.miss (W (roll d))

/-- Strong unit ball with equivalent power topology.
It doesn't have to be countably internal. -/
structure Price (x : ℝ) (P : (ℋ Desk) → Prop) : Prop where
  add {d e : ℋ Desk} : P d → P e → P (d + e)
  smul {d : ℋ Desk} {t : ℋ ℝ} : P d → K.Bd 0 t → P (t • d)
  small : ∃ c, ∀ d : ℋ Desk, P d → Bound x c d
  big : ∃ c, ∀ d : ℋ Desk, Bound x c d → P d

/-- Geometry of the loop. These criteria will suffice for the whole
closing argument: iteration, periodicity, and kernel test. -/
structure Loop (M : ℋ Machine) (W roll unroll : ℋ (Desk → Desk))
    (P : ℝ → (ℋ Desk) → Prop) : Prop where
  works : Machine.Works M
  price {x : ℝ} : Closing x → Price x (P x)
  widen {d : ℋ Desk} : P eps0 d → P 0.05 d
  wave {x : ℝ} : Closing x → Dressing W x
  chart {x : ℝ} : Closing x → Chart roll unroll x (P x)
  gain {x : ℝ} {d : ℋ Desk} :
    Closing x → P x d → P x (K.val ^ (0.01 : ℝ) • step M W roll d)

end
end Desk

/-! ### Cut history algebra -/

open Fifth

variable [Epoch]

namespace Cuts

variable {τ : RefTime} {f g f' g' : ℋ Cuts} {F G : ℋ (ℝ → Cuts)} {x y p q : ℝ} {c : ℋ ℝ}

theorem OK.mono (hf : OK x p f) (hx : x ≤ y) (hp : q ≤ p) : OK y q f :=
  fun o => (hf o).mono hx hp

theorem OK.zero : OK x p 0 := fun _ => TapeOK.zero

theorem OK.add (hf : OK x p f) (hg : OK x p g) : OK x p (f + g) :=
  fun o => (hf o).add (hg o)

theorem Sync.add (hf : Sync τ f f') (hg : Sync τ g g') :
    Sync τ (f + g) (f' + g') :=
  fun o i hi => (hf o i hi).add (hg o i hi)

theorem Plots.add (hf : Plots F) (hg : Plots G) : Plots (fun s => F s + G s) :=
  fun o => (hf o).add (hg o)

theorem OK.sub (hf : OK x p f) (hg : OK x p g) : OK x p (f - g) :=
  fun o => (hf o).sub (hg o)

theorem Sync.sub (hf : Sync τ f f') (hg : Sync τ g g') :
    Sync τ (f - g) (f' - g') :=
  fun o i hi => (hf o i hi).sub (hg o i hi)

theorem Plots.sub (hf : Plots F) (hg : Plots G) : Plots (fun s => F s - G s) :=
  fun o => (hf o).sub (hg o)

theorem Plots.zero : Plots (fun _ => 0) := fun _ => .zero

theorem Sync.zero : Sync τ 0 0 := fun _ _ _ => .refl

theorem Sync.smul (hf : Sync τ f f') (hc : K.Modt c) :
    Sync τ (c • f) (c • f') := by
  intro o i hi
  -- Infer the scalar without the pointwise goal as expected type.
  have h := (hf o i hi).smul hc
  exact h

end Cuts

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
