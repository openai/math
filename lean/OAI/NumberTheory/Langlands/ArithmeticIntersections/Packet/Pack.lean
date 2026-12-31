module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Names

/-!
# Packet wire names
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Levels 0 and 1 both have width 1; higher levels use their level. -/
def levelWidth : ℕ → ℕ
  | 0 => 1
  | n+1 => n+1

theorem levelWidth_pos (n : ℕ) : 0 < levelWidth n := by
  cases n <;> exact Nat.succ_pos _

/-- A parent packet wire of one of the designated integer widths ≥1. -/
@[ext]
structure Pack where
  level : ℕ
  copy : Copy
  deriving Inhabited

namespace Pack

def wire (p : Pack) : Wire := ⟨.inl p.level, p.copy⟩
def width (p : Pack) : ℕ := levelWidth p.level
def size (p : Pack) : ℝ := p.width

theorem width_pos (p : Pack) : 0 < p.width := levelWidth_pos _
theorem size_pos (p : Pack) : 0 < p.size := Nat.cast_pos.mpr p.width_pos

@[simp] theorem wire_tag (p : Pack) : p.wire.tag = .inl p.level := rfl
@[simp] theorem wire_copy (p : Pack) : p.wire.copy = p.copy := rfl

theorem wire_injective : Function.Injective wire := by
  intro p q h
  exact Pack.ext (Sum.inl.inj (congrArg Wire.tag h)) (congrArg Wire.copy h)

@[simp] theorem wire_inj {p q : Pack} : p.wire = q.wire ↔ p = q :=
  wire_injective.eq_iff

instance : MulAction Sym Pack where
  smul g p := ⟨p.level, (g (.inl p.level)) p.copy⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_wire (g : Sym) (p : Pack) : (g • p).wire = g • p.wire := rfl
@[simp] theorem smul_level (g : Sym) (p : Pack) : (g • p).level = p.level := rfl
@[simp] theorem smul_width (g : Sym) (p : Pack) : (g • p).width = p.width := rfl
@[simp] theorem smul_size (g : Sym) (p : Pack) : (g • p).size = p.size := rfl

theorem supports (p : Pack) : Supports {p.wire} p := by
  intro g hg
  apply wire_injective
  exact hg p.wire rfl

end Pack
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
