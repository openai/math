module
public import OAI.NumberTheory.EllipticRank.Gate.Cert.Common
public import OAI.NumberTheory.EllipticRank.Gate.Hop.Cert
public import OAI.NumberTheory.EllipticRank.Housing.Ready

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Housing Wind ANG Apex Apex.Drum

namespace Stage
variable (t : Stage)

theorem warmHop {r : Shard} (a : Shape (t.g r)) (h : a.vol ≤ t.I.H^2) :
    t.Warm (t.hopAct a) (t.s^2) t.v where
  pos := t.v_pos
  small := by gpay geometry t
  range := by
    intro x y z e p hp q hq hz hu
    refine Set.Icc_subset_Icc ?_ ?_ (t.hop_act_range a x y z e p hp q hq hz hu)
    · cash only [t.v_pos, show t.s^10 ≤ 1/2 by gpay geometry t]
    · cash only [t.v_pos, show t.s^10 ≤ 1 by gpay geometry t]
  loss_nonneg := sq_nonneg _
  cert := .inr (t.hop_activates a h)

abbrev Shift := t.D × t.Row

/-- Activation problem for gate waves. Includes slot copies for
lanes and rows, sharing fuels in the problem; used with shard repetitions
and further copies in Wave/Festival.lean. -/
abbrev fire (G : t.stock.Table) :=
  activation t.toEnv t.stock G (fun v : t.Shift => t.offset v.2)

theorem warmGate {G L} (h : Housing.Ready t.toEnv t.stock L G) (nn : 0 ≤ L) :
    t.Warm (t.fire G) L t.delta where
  pos := t.valid.delta_pos
  small := by gpay geometry t
  range := by
    rintro ⟨x,u⟩ y ⟨z,v⟩ ⟨e,g⟩
    change u = v at e; subst v
    intro p hp q hq hz hu
    refine Set.Icc_subset_Icc ?_ ?_ (h.gate.range t.valid t.fits (t.offset_le u.2)
      (show G z x y ≠ 0 from g) hp hq hz hu)
    · cash only [t.valid.delta_pos, show t.s^8 ≤ 1/2 by gpay geometry t]
    · cash only [t.valid.delta_pos, show t.s^8 ≤ 1 by gpay geometry t]
  loss_nonneg := nn
  cert := by
    left
    refine h.activates (fun v : t.Shift => t.offset v.2) _ (fun _ => t.offset_le _) ?_ ?_
    · gpay geometry t unfold [hits]
    · rw [Nat.card_prod,Nat.cast_mul,t.sizeRow]
      gpay t [t.card] unfold [hits,Env.repeatCap]

/-- The fire coordinates replicated over shards correspond to the
physical wires. -/
abbrev activeWires (r : Shard) (G : t.stock.Table) :
    r.label × (t.fire G).X ≃ t.Wire (t.S r) where
  toFun := fun (l,(x,(d,i))) => ((l,i),(x,d))
  invFun := fun ((l,i),(x,d)) => (l,(x,(d,i)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Additional copies for absorbing leakage. -/
abbrev Bis := Fin ⌈t.s⁻¹^4⌉₊

theorem bis_card :
    t.s⁻¹^4 ≤ (Nat.card t.Bis:ℝ) ∧
    (Nat.card t.Bis:ℝ) ≤ 2*t.s⁻¹^4 := by
  rw [Nat.card_fin]
  have h : 1 ≤ t.s⁻¹^4 := by gpay t
  exact ⟨Nat.le_ceil _, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]⟩

theorem bis_few : Nat.card t.Bis * (t.k : ℝ) ≤ t.hits := by
  gpay t [t.tall,t.bis_card] unfold [hits]

theorem S_rate (r) : (t.S r).vol ≤ (t.I.G:ℝ)^2 := by
  rw [t.vol,sq]
  exact mul_le_mul t.ratio_le t.width_le t.width_pos.le (by positivity)

/-- IPC leakage cost per issue. -/
def leak := t.I.H * t.delta

theorem billGate (r : Shard) (L rank : ℝ)
    (paid :
      (1-L-t.s^2) * (Nat.card t.Bis * (t.S r).vol) ≤
      Nat.card t.Bis * rank + (2*t.k+1/(t.delta/2))*(t.I.H*t.leak)) :
    (t.S r).vol ≤ rank + (L*(t.S r).vol + t.s) := by
  have h : t.s^2 * (t.S r).vol ≤ t.s/2 := by
    gpay t [t.S_rate r,(t.S r).vol_nonneg]
  have e : (2*t.k+1/(t.delta/2))*(t.I.H*t.leak) ≤ Nat.card t.Bis * (t.s/2) := by
    gpay both t [t.tall,t.bis_card] unfold [leak]
  have nn : 0 < (Nat.card t.Bis:ℝ) := by gpay t [t.bis_card]
  apply le_of_mul_le_mul_left _ nn
  linear_combination paid + e + (Nat.card t.Bis:ℝ)*h

end Stage
namespace Theater
variable (t : Theater) (r : Shard)

theorem xCapHop (a : Shape (t.g r)) :
    xCap (t.space r) (t.hopAct a) Unit Unit t.k = a.vol := by
  rw [xCap,t.DZ]
  simp only [Nat.card_unique, Nat.cast_one, one_mul]
  rw [mul_comm _ (finsum _), t.mass_vol]
  field_simp [(t.E_pos r).ne']

theorem xCapGate (G : t.stock.Table) :
    xCap (t.space r) (t.fire G) r.label t.Bis t.k = Nat.card t.Bis * (t.S r).vol := by
  have h :
      Nat.card r.label * (∑ᶠ x, ((t.fire G).sx x).mass) =
      ∑ᶠ x, (t.air (t.S r) x).mass := by
    rw [← FSum.const]
    calc
      _ = ∑ᶠ x : r.label × (t.fire G).X, ((t.fire G).sx x.2).mass := by rw [FSum.prod]
      _ = _ := FSum.equiv (t.activeWires r G) (fun _ => rfl)
  rw [xCap,t.DZ,mul_inv_eq_iff_eq_mul₀ (t.E_pos r).ne']
  rw [mul_assoc _ _ (t.E r),mul_comm _ (t.E r),← t.mass_vol,← h]
  ring
