module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterSplitBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthCircuitSyntax
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.FifthScatterTruss

-- internal

/-!
# Split profile coordinates at sockets

**After tune only**; implementation depends on final ray geometry.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

section
namespace Fifth

namespace Socket

/-- Reading frame and lift from the actual geometry at this socket,
globally extended on label space. -/
def splitter [Epoch] [Cur] (s : Socket) (y : X 3) : Splitter := /-impl-/
  Ep.Truss.splitter s y

@[expose] section
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def multiplier (M : X 3 → E →L[ℂ] F) : (X 3 → E) →ₗ[ℂ] (X 3 → F) where
  toFun f y := M y (f y)
  map_add' _ _ := funext fun _ => map_add ..
  map_smul' _ _ := funext fun _ => map_smul ..

end

def channel (h : Hel) : (X 3 → Amp) →ₗ[ℂ] (X 3 → ℂ) where
  toFun f y := f y h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Epoch] [Cur] (s : Socket)

/-- Pointwise TT reading. -/
def read : Profile →ₗ[ℂ] (X 3 → Amp) :=
  multiplier fun y => (s.splitter y).read

/-- Positive helicity component. -/
def pos : Profile →ₗ[ℂ] (X 3 → ℂ) :=
  (channel .pos).comp s.read

/-- Negative helicity component. -/
def neg : Profile →ₗ[ℂ] (X 3 → ℂ) :=
  (channel .neg).comp s.read

/-- Lift an amplitude profile. -/
def mount : (X 3 → Amp) →ₗ[ℂ] Profile :=
  multiplier fun y => (s.splitter y).mount

/-- Remainder after subtracting lifted reading. -/
def debris : Profile →ₗ[ℂ] Profile :=
  multiplier fun y => (s.splitter y).debris

/-- As debris, but using cheap representatives when subtracting. -/
def strip : Profile →ₗ[ℂ] Profile :=
  multiplier fun y => (s.splitter y).strip

end
end Socket

@[expose] section
open scoped Est

variable [Epoch]

open Ep (K)

/-- Shifted cost test at fundamental profile, independent of
admissibility conditions (caps etc). Typically δ=.95 in tight
or δ=0 in loose tests. -/
@[estimate f]
structure Split (s : ℋ Socket) (δ c : ℝ) (f : ℋ Profile) : Prop where
  pos : K.Pays c (s.pos f)
  neg : K.Pays (c + δ) (s.neg f)
  debris : K.Pays (c + δ + 0.01) (s.debris f)

@[estimate f]
structure SplitTrace (s : ℋ Socket) (δ c : ℝ) (f : ℋ HTrace) : Prop where
  plus : Split s δ c (f 1)
  minus : Split s δ c (star (f (-1)))
  high (n : ℋ ℤ) : Ev (n ≠ 1 ∧ n ≠ -1) → K.Pays (c + δ + 0.05) (f n)

end
end Fifth
end

namespace Ep

open Fifth

class SplitGood [Epoch] : Prop where
  read (s : ℋ Socket) : (View.all K (X 3)).Band 0 0 0 (fun y => (s.splitter y).read)
  mount (s : ℋ Socket) :
    (View.all K (X 3)).Band 0 0 0.000001 (fun y => (s.splitter y).mount)
  rep (s : ℋ Socket) : (View.all K (X 3)).Band 0 0 0 (fun y => (s.splitter y).rep)

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
