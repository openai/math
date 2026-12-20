module

public import OAI.NumberTheory.EllipticRank.Geo.Tuning
public import OAI.NumberTheory.EllipticRank.Geo.Hierarchy
public import OAI.NumberTheory.EllipticRank.Housing.Rate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open Housing

namespace Stage

variable (p : Stage)

def height := ⌈16*p.L⌉₊
def copies := ⌈p.e.zmin⌉₊
def dust := 1/p.e.zmin^100
def mesh := p.e.s^500

@[scoped lcash_rule lhs] theorem dust_eq : p.dust = 1/p.e.zmin^100 := rfl
@[scoped lcash_rule lhs] theorem mesh_eq : p.mesh = p.e.s^500 := rfl

@[scoped lcash_rule] theorem height_rule :
    16*p.L ≤ (p.height : ℝ) ∧ (p.height : ℝ) ≤ 17*p.L := by
  have h : 1 ≤ p.L := by grows
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by grows)).le.trans (by linarith only [h])⟩

@[scoped lcash_rule] theorem copies_rule :
    p.e.zmin ≤ (p.copies : ℝ) ∧ (p.copies : ℝ) ≤ 2*p.e.zmin := by
  have h : 1 ≤ p.e.zmin := by grows
  exact ⟨Nat.le_ceil _,(Nat.ceil_lt_add_one (by grows)).le.trans (by linarith only [h])⟩

instance : NeZero p.height := ⟨by grows⟩
instance : NeZero p.copies := ⟨by grows⟩
instance : NeZero p.half := ⟨by grows⟩

end Stage

abbrev Layer (p : Stage) := Fin p.height

namespace Layer

open scoped Stage
variable {p : Stage} (j : Layer p)

def lift : ℝ := (4:ℝ)^j.val

def Q := j.lift * p.e.zmin

/-- Width unit. -/
def W := j.lift * p.dust

/-- Number of replicas at this layer (compensating eighth-power scaling). -/
def echo := (4^8)^j.val

@[scoped lcash_rule] theorem lift_rule : 1 ≤ j.lift ∧ j.lift ≤ p.e.zmin^40 := by
  have e : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
    cash only [Real.add_one_le_exp 1]
  refine ⟨one_le_pow₀ (by norm_num), (pow_le_pow_left₀ (by norm_num) e _).trans ?_⟩
  rw [p.zmin_exp, ←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]
  cash only [j.isLt,p.height_rule,p.L_pos]

@[scoped lcash_rule lhs] theorem Q_eq : j.Q = j.lift*p.e.zmin := rfl
@[scoped lcash_rule lhs] theorem W_eq : j.W = j.lift*p.dust := rfl

theorem Q_ge : p.e.zmin ≤ j.Q :=
  le_mul_of_one_le_left (by grows) j.lift_rule.1

@[scoped lcash_rule lhs] theorem echo_eq : (j.echo : ℝ) = j.lift^8 := by
  rw [echo,lift,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_right_comm]

instance : NeZero j.echo := ⟨by grows⟩

def Open := j.val + 1 < p.height
def next (h : j.Open) : Layer p := ⟨j.val+1,h⟩

theorem next_lift (h) : (j.next h).lift = 4*j.lift := pow_succ' _ _

theorem next_Q (h) : (j.next h).Q = 4*j.Q := by rw [Q,Q,next_lift,mul_assoc]
theorem next_W (h) : (j.next h).W = 4*j.W := by rw [W,W,next_lift,mul_assoc]
theorem next_echo (h) : ((j.next h).echo : ℝ) = 4^8 * j.echo := by
  rw [echo_eq,echo_eq,next_lift,mul_pow]

end Layer

namespace Shape

open scoped Stage Layer
variable {p : Stage} (s : Shape p)

/-- Tiles per axis of state box, for stock slots. -/
def gridN := ⌈s.B / (p.mesh*s.P)⌉₊

/-- Hub shares per node of this state. -/
def shares := ⌊p.copies / s.P^8⌋₊

theorem grid_close : Close (p.e.s^480) s.gridN (s.B/(p.mesh*s.P)) :=
  Close.ceil (by grows) (by grows) (by grows)

theorem shares_close : Close (p.e.s^480) s.shares (p.copies / s.P^8) :=
  Close.floor (by grows) (by grows) (by grows)

@[scoped lcash_rule] theorem grid_rule : factor2 s.gridN (s.B/(p.mesh*s.P)) :=
  s.grid_close.coarse (by grows)

@[scoped lcash_rule] theorem shares_rule : factor2 s.shares (p.copies / s.P^8) :=
  s.shares_close.coarse (by grows)

instance : NeZero s.gridN := ⟨by grows⟩
instance : NeZero s.shares := ⟨by grows⟩

variable (j : Layer p)

def level := j.Q*s.P
def total := j.W*s.B
def width := s.total j / s.gridN

@[scoped lcash_rule lhs] theorem level_eq : s.level j = j.Q*s.P := rfl
@[scoped lcash_rule lhs] theorem total_eq : s.total j = j.W*s.B := rfl
@[scoped lcash_rule lhs] theorem width_eq : s.width j = s.total j / s.gridN := rfl

theorem level_ge : p.e.zmin ≤ s.level j :=
  j.Q_ge.trans (le_mul_of_one_le_right (by grows) (by cash only [s.P_rule]))

theorem width_close :
    Close (p.e.s^480) (s.width j) ((j.W*p.mesh) * s.P) := by
  have e : (j.W*p.mesh)*s.P = s.total j / (s.B / (p.mesh*s.P)) := by
    rw [total,div_div_eq_mul_div]
    field_simp [s.B_pos.ne']
  rw [e]
  exact s.grid_close.div_left (by grows)

end Shape

end OAI.NumberTheory.EllipticRank.Geo
