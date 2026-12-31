module

public import Mathlib.Tactic.DeriveFintype
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.SlabsInTransverseCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Params
public import OAI.Analysis.AsymptoticField.Representatives


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace HarmonicTransfer

/-- Radial blocks. Inner and outer: edge blocks (one cell each). -/
inductive Block
  | inner
  | core
  | spin
  | cap
  | reserve
  | outer
  deriving Inhabited

/-- Is this a one-cell block? -/
def Block.edge (b : Block) : Bool := b matches .inner | .outer

/-- Strips in a cell. Comments give roles (in core and spin). -/
inductive Strip
  | lf   -- fast left
  | fall -- ramp down
  | lc   -- compact left
  | ld   -- valley (down)
  | lo   -- valley (up)
  | rc   -- compact right
  | rise -- ramp up
  | pad  -- fast pad (for elasticity on spin)
  | rf   -- fast right
  deriving Inhabited

/-- Should q run from 4 down to 1 / 2? -/
def Strip.down (s : Strip) : Bool := s matches .fall | .lc | .ld | .rf

/-- Sign of q-coordinate for the given strip. -/
def Strip.sgn {R : Type*} [Ring R] (s : Strip) : R := if s.down then -1 else 1

/-- Regime for designated speed and particle solver. -/
inductive Track
  | fast     -- fast detuned: about 4 to the scale P
  | valley   -- lower detuned, near 1 / 2
  | compact  -- designated speed equals q
  | slow     -- U through 1 / 2
  | cap      -- speed of scale P in elastic cap
  deriving DecidableEq

def track (b : Block) (s : Strip) : Track :=
  match b with
  | .inner =>
      match s with
      | .rc => .compact
      | .rise | .pad | .rf => .fast
      | _ => .slow
  | .core | .spin =>
      match s with
      | .lf | .fall | .rise | .pad | .rf => .fast
      | .lc | .rc => .compact
      | .ld | .lo => .valley
  | .cap => .cap
  | .reserve =>
      match s with
      | .lf | .fall | .rise | .pad | .rf => .fast
      | .lc | .rc => .compact
      | .ld | .lo => .slow
  | .outer =>
      match s with
      | .lf | .fall => .fast
      | .lc => .compact
      | _ => .slow

namespace Block

def rank : Block → ℕ
  | .inner => 0
  | .core => 1
  | .spin => 2
  | .cap => 3
  | .reserve => 4
  | .outer => 5

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

instance : LinearOrder Block := LinearOrder.lift' rank rank_injective

instance : Fintype Block where
  elems := {inner, core, spin, cap, reserve, outer}
  complete := by intro x; cases x <;> decide

end Block

namespace Strip

def rank : Strip → ℕ
  | .lf => 0
  | .fall => 1
  | .lc => 2
  | .ld => 3
  | .lo => 4
  | .rc => 5
  | .rise => 6
  | .pad => 7
  | .rf => 8

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

instance : LinearOrder Strip := LinearOrder.lift' rank rank_injective

instance : Fintype Strip where
  elems := {lf, fall, lc, ld, lo, rc, rise, pad, rf}
  complete := by intro x; cases x <;> decide

end Strip

set_option backward.isDefEq.respectTransparency false in
/-- Two banks of active lanes: core and spin. -/
inductive Bank
  | core | spin
  deriving DecidableEq, Fintype

/-- The block for an engine-scale bank. -/
def Bank.block : Bank → Block
  | .core => .core
  | .spin => .spin

noncomputable section

open Analysis.AsymptoticField Set

variable [Scale]

/-! ## Cell index -/

def yBand : Band where
  lo := 0
  hi := 1
  margin := Real.exp (-1e26)
  radius := Real.exp (-1e26)
  lo_le := zero_le_one
  norm_lo := by simp
  norm_hi := by simp
  radius_pos := Real.exp_pos _
  radius_le := le_rfl
  margin_lt := Real.exp_lt_one_iff.mpr (by norm_num)

theorem eta_short : ‖eta‖ < yBand.radius := by
  change ‖eta‖ < Real.exp _
  rw [norm_cpowN, Real.exp_lt_exp]
  norm_num [Ex.eta]

theorem eta_margin : ‖eta‖ ≤ yBand.margin := eta_short.le.trans yBand.radius_le

theorem norm_eta_le_one : ‖eta‖ ≤ 1 := eta_margin.trans yBand.margin_lt.le

theorem eta_le_one : eta ≤ 1 := by
  rw [← cpowN_zero, cpowN_le]
  norm_num

theorem zero_mem_yBand : 0 ∈ yBand.dom := yBand.lo_mem

theorem one_mem_yBand : 1 ∈ yBand.dom := yBand.hi_mem

def Block.len : Block → 𝓡
  | .inner | .outer => eta
  | .core | .spin | .cap | .reserve => 1

theorem Block.len_eq_one {b : Block} (h : b.edge = false) : b.len = 1 := by
  cases b <;> cases h <;> rfl

theorem Block.len_eq_eta {b : Block} (h : b.edge) : b.len = eta := by
  cases b <;> cases h <;> rfl

theorem Block.len_mem (b : Block) : b.len ∈ yBand.dom := by
  cases h : b.edge with
  | false => rw [Block.len_eq_one h]; exact yBand.hi_mem
  | true =>
    rw [Block.len_eq_eta h]
    exact yBand.Icc_dom ⟨(cpowN_pos _).le, eta_le_one⟩

/-! ## Strip coordinate -/

/-- Versions with different caps for different phases. -/
def qBandMk (r : ℝ) (hr : 0 < r) (hr' : r ≤ yBand.margin) : Band where
  lo := 1 / 2
  hi := 4
  margin := yBand.margin
  radius := r
  lo_le := by norm_num
  norm_lo := col_half_norm.le
  norm_hi := (norm_ofNat_col _).le
  radius_pos := hr
  radius_le := hr'
  margin_lt := yBand.margin_lt

/-- The q band in emission, also fixing the domain in all phases. -/
abbrev qBand := qBandMk yBand.radius yBand.radius_pos yBand.radius_le

theorem half_mem_qBand : (1 / 2) ∈ qBand.dom := qBand.lo_mem

def Strip.start (s : Strip) : 𝓡 := if s.down then qBand.hi else qBand.lo

def Strip.stop (s : Strip) : 𝓡 := if s.down then qBand.lo else qBand.hi

theorem Strip.start_mem (s : Strip) : s.start ∈ qBand.dom := by
  rw [start]
  split
  · exact qBand.hi_mem
  · exact qBand.lo_mem

theorem Strip.stop_mem (s : Strip) : s.stop ∈ qBand.dom := by
  rw [stop]
  split
  · exact qBand.lo_mem
  · exact qBand.hi_mem

theorem near_Icc {x y a b : 𝓡} (hy : y ∈ Icc a b) (h : ‖x - y‖ < 1) :
    x ∈ Ioo (a - 1 / 100) (b + 1 / 100) := by
  have d : |x - y| < 1 / 100 := by
    apply col_abs_lt (by norm_num)
    rwa [norm_div, norm_one, norm_ofNat_col, div_one]
  rw [abs_sub_lt_iff] at d
  exact ⟨(sub_le_sub_right hy.1 _).trans_lt (sub_lt_comm.mp d.2),
    (sub_lt_iff_lt_add'.mp d.1).trans_le (add_le_add_left hy.2 _)⟩

variable {q : 𝓡}

theorem qBand.bounds (hq : q ∈ qBand.dom) :
    q ∈ Ioo (1 / 2 - 1 / 100) (4 + 1 / 100) := by
  obtain ⟨_, hy, h⟩ := hq
  exact near_Icc hy (h.trans_lt qBand.margin_lt)

theorem qBand.pos (hq : q ∈ qBand.dom) : 0 < q :=
  lt_trans (by norm_num) (qBand.bounds hq).1

theorem qBand.ne (hq : q ∈ qBand.dom) : q ≠ 0 :=
  (qBand.pos hq).ne'

theorem norm_of_mem_qBand (hq : q ∈ qBand.dom) : ‖q‖ = 1 := by
  obtain ⟨y, hy, h⟩ := hq
  refine um_eq (le_antisymm (qBand.norm_le (qBand.Icc_dom hy)) ?_) (h.trans_lt qBand.margin_lt)
  rw [← col_half_norm (𝕜 := ℝ)]
  exact norm_mono (by norm_num) hy.1

end

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
