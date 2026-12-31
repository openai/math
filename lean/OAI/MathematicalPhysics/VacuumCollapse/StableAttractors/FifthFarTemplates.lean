module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarKinematics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabelSpace

/-! # Gate kinematics templates (Beam.4)

* Individual row: collision genericity condition, cubic reversal.
* A `StarGate` has rows (all of one arity) disjoint except possibly
  for one leg shared across all rows.
* `Grid`: square array of slots. Think axes indexed by a finite set
  of naturals plus the origin. Axis points are inputs, off-axis
  points are outputs. One cubic row per output: its inputs are
  the two projections onto axes and (with minus sign) the origin.

Shapes of gates as recipes. Used for both kinematics and computation.
See `Shapes` for API.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

namespace Far
/-- Index legs of one row; `none` is the output leg. -/
abbrev RayId (n : ℕ) := Option (Fin n)

def sgn {n : ℕ} : RayId n → ℤ
  | none => -1
  | some j => sign j
end Far

namespace Collision
open Far

variable {n : ℕ} (P : Collision n)

/-- Label a leg. -/
def atLeg : RayId n → Label
  | none => P.out
  | some j => P.leaf j

/-- Signed leg momentum. -/
def leg (j : RayId n) : X 4 := sgn j • (P.atLeg j).cov

def comb (c : RayId n → ℤ) : X 4 := ∑ j, c j • P.leg j

/-- Generic scattering geometry (ordinary, exact). -/
structure Generic : Prop extends Ok P where
  orth : ∀ (h : RayId n) (c : RayId n → ℤ),
    (mink 3).bil (P.leg h) (P.comb c) = 0 →
      ∃ a, ∀ j ≠ h, c j = a
  sq : ∀ (c : RayId n → ℤ), (mink 3).bil (P.comb c) (P.comb c) = 0 →
    ∃ h a, ∀ j ≠ h, c j = a

/-- Cubic "time reversal": first input ↔ output, swap other two to fix signs. -/
def reverse (Q : Collision 3) : Collision 3 :=
  ⟨![Q.out, Q.leaf 2, Q.leaf 1], Q.leaf 0⟩

end Collision

namespace Far

/-- Gate shape: a row per key. Disjoint slots except for optional shared
leg (`share`); encode that slot by empty address. -/
@[ext] structure StarGate (n : ℕ) where
  keys : Finset Addr
  share : Option (RayId n)
deriving Inhabited

namespace StarGate

variable {n : ℕ}

def shared (keys : Finset Addr) (h : RayId n) : StarGate n :=
  ⟨keys, some h⟩

variable (s : StarGate n)

def leaf (i : Addr) (j : Fin n) : Addr :=
  if s.share = some (some j) then [] else (j.val + 1) :: i

def out (i : Addr) : Addr :=
  if s.share = some none then [] else 0 :: i

def port (i : Addr) : RayId n → Addr
  | none => s.out i
  | some j => s.leaf i j

def ins : Finset Addr := s.keys.biUnion fun i => Finset.univ.image (s.leaf i)
def outs : Finset Addr := s.keys.image s.out

def row (i : Addr) : Row := ⟨n, s.leaf i, s.out i⟩

def recipe : Recipe where
  isSum := match s.share with
    | some (some _) => false
    | _ => true
  keys := s.keys
  row := s.row

def collision (L : Addr → Label) (i : Addr) : Collision n :=
  (s.row i).collision L

/-- Fixed shape for detector (disjoint row pair). -/
def pair : StarGate 3 := ⟨{[0], [1]}, none⟩

end StarGate

namespace Grid

def xPort (i : ℕ) : Addr := [1, i]
def yPort (j : ℕ) : Addr := [2, j]
def out (i j : ℕ) : Addr := [0, i, j]

/-- One cubic row of the grid. Common input (minus sign) at empty address. -/
def row (i j : ℕ) : Row :=
  ⟨3, ![xPort i, yPort j, []], out i j⟩

def key (i j : ℕ) : Addr := [i, j]

def collision (L : Addr → Label) (i j : ℕ) : Collision 3 :=
  (row i j).collision L

variable (s : Finset ℕ)

def ins : Finset Addr := insert [] (s.image xPort ∪ s.image yPort)
def outs : Finset Addr := s.biUnion fun i => s.image (out i)
def keys : Finset Addr := s.biUnion fun i => s.image (key i)

def recipe : Recipe where
  isSum := false
  keys := keys s
  row k := row (k.headD 0) (k.tail.headD 0)

end Grid

end Far

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
