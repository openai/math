module
public import OAI.NumberTheory.EllipticRank.Gate.Dial
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Rect
public import OAI.NumberTheory.EllipticRank.Apex.ACT.Cert

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open Wind Gate Housing

namespace Huge

variable (e : Dial)

abbrev I := Axis e.d

def U : ℝ := e.s⁻¹ ^ 20

lemma U_pos : 0 < U e := pow_pos (inv_pos.mpr e.s_pos) _

/-- Broad source sector: slope box of half-width U. -/
def source : Sector (I e) :=
  Sector.ofRect 0 (fun _ => 2 * U e) (fun _ => mul_pos zero_lt_two (U_pos _))

def l : ℕ := ⌈e.eps⁻¹ ^ 4000⌉₊
def m (Z : Sector (I e)) : ℕ := ⌈l e / Z.mass⌉₊
def q : ℝ := e.s ^ 20
def δ : ℝ := e.eps ^ 6

/-- Matrix-vector problem. `l` source entries; `m` outputs with total
angular mass almost `l`. All multiplier entries in a common sector `Y`. -/
def problem (Y Z : Sector (I e)) : Problem (I e) where
  X := Fin (l e)
  Y := Fin (m e Z) × Fin (l e)
  Z := Fin (m e Z)
  sx _ := source e
  sy _ := Y
  sz _ := Z
  edge x y z := y = (z,x)

/-- Any specified rectangle far out. -/
structure Target (Z : Sector (I e)) where
  c : I e → ℝ
  w : I e → ℝ
  eq : (Z : Set (Slope (I e))) = rect c w
  far : ∃ i, e.s⁻¹ ^ 500 ≤ c i
  bounded (i) : |c i| ≤ e.eps⁻¹
  range (i) : w i ∈ Set.Icc e.eps 1

/-- Activation supply. -/
structure Good (Y Z : Sector (I e)) : Prop where
  range : (problem e Y Z).Range ((1 - q e)*δ e) ((1 + q e)*δ e)
  act : ACT.Activates (problem e Y Z) (e.eps⁻¹ ^ 100)
    ((1 - e.s^10) * l e * (source e).mass * Real.log 2)

theorem l_lower : e.eps⁻¹ ^ 4000 ≤ (l e : ℝ) := Nat.le_ceil _

theorem m_lower (Z) : (l e : ℝ) ≤ m e Z * Z.mass :=
  (div_le_iff₀ Z.mass_pos).mp (Nat.le_ceil _)

instance : NeZero (l e) := ⟨by
  have : (0:ℝ) < l e := (pow_pos (inv_pos.mpr e.eps_pos) _).trans_le (l_lower e)
  exact_mod_cast this.ne'⟩

instance (Z) : NeZero (m e Z) := ⟨by
  intro h
  have := m_lower e Z
  rw [h, Nat.cast_zero, zero_mul] at this
  exact this.not_gt (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (l e)))⟩

theorem eps_small : e.eps ≤ e.s ^ 1000000 ∧ 0 < e.eps ∧ e.eps ≤ 1/1000000 ∧
    e.s ≤ 1/1000000 ∧ 0 < e.s :=
  ⟨e.eps_s,e.eps_pos, by lcash [e.eps_s,e.s_pos,e.s_small],e.s_small,e.s_pos⟩

theorem l_upper : (l e : ℝ) ≤ 2 * e.eps⁻¹ ^ 4000 := by
  lcash [eps_small e] unfold [l]

theorem m_upper (Z) : m e Z * Z.mass ≤ (1 + e.s^10) * l e := by
  have : (1:ℝ) ≤ e.s^10 * l e := by lcash [eps_small e,l_lower e]
  cash [Z.mass_pos, Z.mass_le] unfold [m]

theorem m_bdd (Z) (h : e.eps ^ 100 ≤ Z.mass) : (m e Z : ℝ) ≤ e.eps⁻¹ ^ 5000 := by
  lcash [eps_small e, l_upper e, m_upper e Z]

end Huge
end OAI.NumberTheory.EllipticRank.Apex
