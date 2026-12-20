module

public import OAI.NumberTheory.EllipticRank.Gate.Measure
public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Listing

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate

namespace Scenery

variable (z : Scenery) (r : Shard)

/-- Rod positions on a solo tape. -/
abbrev Seat := z.stage.RowLabel r × z.stock.slot

abbrev aperture {r} (v : z.Seat r) := z.stage.site v.1.2 (z.stock.color v.2)

/-- Effective number of seats. -/
def audience := ∑ᶠ v : z.Seat r, (z.aperture v).mass

abbrev Song := z.Seat r → z.Rod

variable {r}

lemma rows : (Nat.card z.Rows : ℝ) = z.rods := by
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := Arch z.K),NumberField.Embeddings.card,
    Nat.cast_mul,mul_comm]
  rfl

lemma seat_floor (v : z.Seat r) : z.dial.eps^100 ≤ (z.aperture v).mass :=
  z.stage.site_lower ..

variable (r)

lemma gateWeight :
    z.stage.W = z.rods * (∑ᶠ a, z.stage.ω (z.stock.color a)) := by
  rw [Stage.W,FSum.prod]
  simp only [FSum.const, ← mul_finsum]
  have e : (Nat.card z.stage.D : ℝ) = z.stage.ratio * z.rods := by
    change (Nat.card (z.Pad × z.Rows) : ℝ) = _
    rw [Nat.card_prod,Nat.card_fin,Nat.cast_mul,rows]; rfl
  rw [e,mul_assoc,mul_div_cancel_left₀ _ z.stage.ratio_pos.ne']
  rfl

lemma audience_weight :
    z.audience r * z.rods = Nat.card (z.stage.RowLabel r) * z.stage.W := by
  rw [gateWeight,audience,FSum.prod,FSum.comm]
  simp only [aperture,z.stage.labs_mass,← mul_finsum]
  ring

lemma audience_par :
    z.audience r * z.par = z.stage.E r := by
  rw [par,← mul_assoc,audience_weight]
  rw [mul_comm]
  unfold Stage.E
  rw [mul_assoc]; rfl

lemma audience_rent :
    z.audience r * z.rent = z.stage.Z r := by
  rw [rent,← mul_assoc,audience_par]; rfl

lemma audience_pos : 0 < z.audience r := by
  have h := z.stage.E_pos r
  rw [← audience_par] at h
  exact pos_of_mul_pos_left h (mul_nonneg z.rods_pos.le (by positivity))

end Scenery

end OAI.NumberTheory.EllipticRank.Casting
