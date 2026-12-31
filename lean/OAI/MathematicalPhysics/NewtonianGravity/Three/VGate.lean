module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code
public import OAI.MathematicalPhysics.NewtonianGravity.NC.RawQ
public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit

/-!
# Elementary virtual gates (§CH.3)

Commands requested of the gate scheduler, with parameters represented **exactly**
as unreduced fractions. They consist of elementary lifts and sensor gates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open NC

/-- Right summand: index of the sensor and direction (true = positive). Sensor indexing
is total, repeating a sensor beyond the range. -/
abbrev VGate (d : ℕ) := Elem d RawQ ⊕ (ℕ × Bool)

variable {d : ℕ} {B : Type}

/-- Use the base action flow `C` for the contact shift. -/
def Lift.over (C : ℝ → B → B) (L : Lift d ℝ) (x : B × Pairs d ℝ) : B × Pairs d ℝ :=
  (C (L.k x.2) x.1, L.f x.2)

namespace VGate

/-- Gate input bound. -/
def Small : VGate d → Prop
  | .inl (_, q) => |q.toRat| ≤ 1
  | .inr _ => True

/-- Gate with no effect. -/
def idle : VGate d := .inl (.ct, 0)

@[simp] theorem small_idle : Small (d := d) idle := by simp [Small, idle]

variable (C : ℝ → B → B)
variable (M : ℕ → Bool → B × Pairs d ℝ → B × Pairs d ℝ)

/-- Ideal gate action. -/
def eval : VGate d → B × Pairs d ℝ → B × Pairs d ℝ
  | .inl (s, q) => (s.lift (q.toRat : ℝ)).over C
  | .inr (j, plus) => M j plus

end VGate
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Packet layout -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CL

open Filter NC

variable {d : ℕ}

/-- Layout for a measured permutation from a bit circuit (`CJ`).
Each packet padded to a fixed quasipolynomial. -/
structure PacketLayout (d : ℕ) where
  degree : ℕ
  packet : ℕ → Rev.Gate → List (VGate d)

namespace PacketLayout

variable (P : PacketLayout d)

def plan (n : ℕ) (c : Rev.Circuit) (extra : ℕ) : List (VGate d) :=
  c.flatMap (P.packet n) ++ List.replicate extra VGate.idle

def width (n : ℕ) : ℕ :=
  2 ^ ((n.size + 2) ^ P.degree)

structure Good : Prop where
  length_packet (n g) : (P.packet n g).length = P.width n
  small_packet (n g) : ∀ v ∈ P.packet n g, v.Small
  index_packet {α : Type} {C : Ctx α} {g} (hn : Tendsto C.n C.l atTop) (hg : Runs .nc C g) :
    Index .nc C (fun x => P.packet (C.n x) (g x))

theorem Good.length {P : PacketLayout d} (hP : P.Good) (n) (c : Rev.Circuit) (extra) :
    (P.plan n c extra).length = c.length * P.width n + extra := by
  have h : UniformBlocks c (P.packet n) (P.width n) := fun b _ => hP.length_packet n b
  rw [plan, List.length_append, List.length_replicate, h.length]

end PacketLayout

end OAI.MathematicalPhysics.NewtonianGravity.Three.CL
