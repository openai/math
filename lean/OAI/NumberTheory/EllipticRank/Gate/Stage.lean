module
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Housing.Region
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Mass
public import OAI.NumberTheory.EllipticRank.Gems.Shape

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open Gems Housing Wind
open scoped Classical

/-- A finite nonempty set indexing shards. -/
structure Shard where
  label : Type
  [fintype : Fintype label]
  [nonempty : Nonempty label]
attribute [instance] Shard.fintype Shard.nonempty

def Shard.one : Shard := {label := Unit}

/-- Stage inputs needed to declare the shape grid. -/
structure Stage extends Dial where
  stock : Stock d
  fits : Fits toEnv stock
  D : Type
  [fin : Finite D]
  [nonempty : Nonempty D]
  card : (Nat.card D : ℝ) ≤ s⁻¹
  ratio : ℝ
  ratio_ge : 1 ≤ ratio
  ratio_le : ratio ≤ I.G

attribute [instance] Stage.fin Stage.nonempty

namespace Stage

variable (t : Stage)

abbrev Row := Fin (2*t.N)

instance : Nonempty t.stock.slot := t.fits.inhabited

/-- Physical rows (also the repetitions of a shape). -/
abbrev RowLabel (r : Shard) := r.label × t.Row

/-- Alternating tag shift in the two parities of a row pair. -/
def offset (i : t.Row) := if i.val % 2 = 0 then t.half else -t.half

/-- Sector for a color at this row. -/
def site (i : t.Row) (c : t.stock.C) : Sector (Axis t.d) :=
  cellSector t.toEnv ((t.stock.cell c).withH (t.offset i))

/-- Row-averaged angular mass. -/
def ω (c : t.stock.C) := (∑ i : t.Row, (t.site i c).mass) / (2*t.N : ℝ)

/-- Mass normalization. -/
def W := (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)) / t.ratio

theorem width_pos : 0 < t.width := zero_lt_one.trans_le t.width_ge

theorem ratio_pos : 0 < t.ratio := zero_lt_one.trans_le t.ratio_ge

theorem ω_pos (c) : 0 < t.ω c :=
  div_pos (Finset.sum_pos (fun i _ => Sector.mass_pos _) Finset.univ_nonempty) (by cash [t.N_large])

theorem W_pos : 0 < t.W := by
  unfold W
  let := Fintype.ofFinite (t.stock.slot × t.D)
  rw [finsum_eq_sum_of_fintype]
  exact div_pos (Finset.sum_pos (fun _ _ => ω_pos ..) Finset.univ_nonempty) t.ratio_pos

/-- Grid in which wire mass in the Gems sense corresponds to the total
sector capacity over physical rows (Gate entropy units). -/
abbrev g (r : Shard) : Grid where
  C := t.stock.C
  mass c := t.ω c * t.width / t.W
  mass_nonneg c := (div_pos (mul_pos (t.ω_pos c) t.width_pos) t.W_pos).le
  m := 2^t.k
  m_big := one_lt_pow₀ (by norm_num) (NeZero.ne _)
  Rep := t.RowLabel r

abbrev R := ZMod (2^t.k : ℕ)

/-- Single register. -/
abbrev S (r : Shard) : Shape (t.g r) :=
  .of _ fun a : t.stock.slot × t.D => t.stock.color a.1

@[simp] theorem vol (r : Shard) : (t.S r).vol = t.ratio * t.width := by
  let := Fintype.ofFinite (t.stock.slot × t.D)
  change (∑ᶠ a : t.stock.slot × t.D, t.ω (t.stock.color a.1)*t.width/t.W) = _
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_div, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype,
    div_eq_iff t.W_pos.ne']
  unfold W
  field_simp [t.ratio_pos.ne']

/-- Keep the same shape with different repetition count. -/
abbrev adjust {r : Shard} (s : Shard) (a : Shape (t.g r)) : Shape (t.g s) :=
  { slot := a.slot, cell := a.cell, Sig := a.Sig, coord := a.coord,
    mod := a.mod, coord_smul := a.coord_smul }

end Stage
