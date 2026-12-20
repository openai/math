module

public import OAI.NumberTheory.EllipticRank.Ambient.Supply.Vendor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open DeskTheory

namespace Scenery
variable (z : Scenery)

def deg : ℝ := Module.finrank ℚ z.K

/-- Coordinates per rod. -/
def rods : ℝ := z.deg * Nat.card z.L

theorem rods_pos : 0 < z.rods :=
  mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr Nat.card_pos)

def par := z.rods * z.n
def rent := z.par * z.n

theorem base_eq : z.theater.base = z.par := by
  change (z.n : ℝ) * Nat.card (Fin z.pad × (z.L × Arch z.K)) / z.pad = _
  rw [Nat.card_prod,Nat.card_fin,Nat.card_prod,
    Nat.card_eq_fintype_card (α := Arch _),NumberField.Embeddings.card]
  push_cast
  have e : (z.pad : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  rw [div_eq_iff e]
  unfold par rods deg; ring

def ceiling := (z.dial.I.G : ℝ) ^ 4
def wide := (z.n : ℝ) * (z.dial.width - z.trim)
def coeff := z.K0 / 100000000

end Scenery

namespace Flyer
variable {z : Scenery} (f : Flyer z)

theorem list [Grading z.theater.P] (pn : 0 < (z.n : ℝ))
    (w : ∀ a, f.widths a ≤ z.wide)
    {r p} (b : f.Backed r p) {e h}
    (er : e ≤ max (r / z.par) 0) (ph : p / z.rent ≤ h)
    (ec : 0 ≤ e ∧ e ≤ z.ceiling) (hc : h ≤ z.ceiling) :
    ∃ i : z.Item, f.Print i.sku 0 ∧ i.e = e ∧ i.h = h := by
  obtain ⟨d,t,I,α,m,n,D,x,u,v,inj,fit⟩ := b
  refine ⟨⟨f.sku d,w,f.sku_band d,h,e,?_,hc,ec.1,ec.2⟩,f.print_sku t,rfl,rfl⟩
  have base : 0 < z.par := mul_pos z.rods_pos pn
  rw [z.base_eq]
  refine ⟨I,α,m,n,D,x,?_,?_,inj,fit⟩
  · exact u.trans (mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (mul_pos base pn)).mp ph) (Nat.cast_nonneg _))
  · rcases le_max_iff.mp er with l|l
    · exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ base).mp l)
        (Nat.cast_nonneg _)).trans v
    · rw [le_antisymm l ec.1,zero_mul,zero_mul]
      exact D.e_nonneg

end Flyer
end OAI.NumberTheory.EllipticRank.Casting
