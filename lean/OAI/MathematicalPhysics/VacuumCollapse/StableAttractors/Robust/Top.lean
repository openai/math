module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust.RayDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Accelerate

/-!
# Top system

The commuted system of [V] L2. If `u` solves a wave equation,
then its spatial gradient solves `lift` modulo lower-order terms (coefficient
derivatives on lower-order terms of the original).
All derivatives and fields here are in torus coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust

set_option autoImplicit false

open scoped Accelerate

open Wave Torus

variable {ι : Type}

/-- Make `d` auxiliary copies of the spatial index. -/
def Aux (ι : Type) : ℕ → Type
  | 0 => ι
  | d+1 => Fin 3 × Aux ι d

instance auxFintype [Fintype ι] : (d : ℕ) → Fintype (Aux ι d)
  | 0 => inferInstanceAs (Fintype ι)
  | d+1 => by
    let _ : Fintype (Aux ι d) := auxFintype d
    exact inferInstanceAs (Fintype (Fin 3 × Aux ι d))

instance auxDecidableEq [DecidableEq ι] : (d : ℕ) → DecidableEq (Aux ι d)
  | 0 => inferInstanceAs (DecidableEq ι)
  | d+1 => by
    let _ : DecidableEq (Aux ι d) := auxDecidableEq d
    exact inferInstanceAs (DecidableEq (Fin 3 × Aux ι d))

/-- Spatial gradient of a wave state. -/
def grad (x : State ι) : State (Fin 3 × ι) :=
  (fun (k, r) => dp k (x.1 r), fun (k, r) => dp k (x.2 r))

def gradN : (d : ℕ) → State ι → State (Aux ι d)
  | 0 => id
  | d+1 => fun x => grad (gradN d x)

/-- Principal-derivative contribution at output `k`, input `j`, jet `b`. -/
def extra (p : X 4 → WP) (x : X 4) (b : Option (Fin 4)) (k j : Fin 3) : ℝ :=
  let q := pd k.succ p x
  b.elim 0 (X.cons (2 * q.d j) (fun i => q.c i j))

variable [DecidableEq ι]

def lift (L : LinearEq ι) : LinearEq (Fin 3 × ι) :=
  fun x => ((L x).p, fun b (k, r) (j, s) =>
    (if k = j then (L x).low b r s else 0) +
    (if r = s then extra L.wp x b k j else 0))

def liftN : (d : ℕ) → LinearEq ι → LinearEq (Aux ι d)
  | 0 => id
  | d+1 => fun L => lift (liftN d L)

variable [Fintype ι]

/-- Sufficient uniform regularity to apply `Singular` to any lifted
system. Compared with level one it costs just one extra derivative of
the coefficients (only on the wave principal, in fact). -/
structure SingularTop (K : Scale) (I : ℋ (Set ℝ))
    (a : ℋ (LinearEq ι)) (L : LinearEq ι) : Prop where
  window : Window I
  ref : Reference 102 L
  cost : Cost K 6 I a
  contrast : Contrast K {x | x 0 ∈ I} a L

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Robust
