module

public import OAI.NumberTheory.EllipticRank.Ambient.Menu.Floor

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open ANG NumberField

structure Flyer (z : Scenery) where
  x : z.Pad → ℝ
  y : ℝ
  s : Stamp
  A : z.Cols

namespace Scenery
variable (z : Scenery)

abbrev n := z.dial.n
abbrev N := z.dial.N

/-- Squeeze unit (in width). -/
def fold := (z.N : ℝ)⁻¹ ^ 10

/-- Log-trim of band allowed at egress. -/
def trim := (z.N : ℝ)⁻¹ ^ 100

/-- Promo slack at lookup (raw log width, log frequency, rate and cost). -/
def tix := ((z.n : ℝ)+1)⁻¹^2

theorem tix_pos : 0 < z.tix := by unfold tix; positivity

/-- Raw log width. -/
def raw (x : ℝ) := z.n * (x - 2*z.fold)

abbrev Item := z.theater.Item
abbrev SKU := ANG.SKU z.K z.Lane

def stripe (A : z.Cols) (d : 𝓞 z.K) (b : Band) (m : ℕ)
    (σ : Gal(z.K/ℚ)) (i : z.L) : Stripe z.K z.Lane where
  form := {
    toFun := fun l => Usher.form A d σ (z.read l) i
    map_zero' := by simp
    map_add' := by intros; simp }
  emb := σ.toAlgHom.toRingHom
  band := b
  m := m

end Scenery

namespace Flyer
variable {z : Scenery} (f : Flyer z)

def span : z.Path → ℝ := z.format f.x f.y

def widths : z.Lane → ℝ := z.spread (fun p _ => z.raw (f.span p))

@[simp] theorem widths_walk (p i) :
    f.widths (z.walk p i) = z.raw (f.span p) :=
  z.spread_walk ..

def sku (d : 𝓞 z.K) : z.SKU where
  width := f.widths
  stripes := {c | ∃ σ i, z.stripe f.A d f.s.toBand (f.s.m z.n) σ i = c}

theorem sku_band (d : 𝓞 z.K) :
    ∀ c ∈ (f.sku d).stripes, c.band.b ≤ 2 * c.band.a := by
  rintro _ ⟨σ,i,rfl⟩
  exact f.s.b_le

/-- Letter guarantees at the indicated tolerance. -/
structure Print (sku : z.SKU) (ε : ℝ) : Prop where
  width (a) : sku.width a ≤ f.widths a + ε
  tag : ∃ (d : 𝓞 z.K) (b : Band), Usher.Coherent f.A d ∧
    Real.log b.a ≤ Real.log f.s.a + ε ∧
    Real.log f.s.b ≤ Real.log b.b + ε ∧
    ∀ σ i, z.stripe f.A d b (f.s.m z.n) σ i ∈ sku.stripes

theorem print_sku {d} (hd : Usher.Coherent f.A d) :
    f.Print (f.sku d) 0 where
  width _ := by rw [add_zero]; exact le_rfl
  tag := ⟨d,f.s.toBand,hd,(add_zero _).ge,(add_zero _).ge,fun σ i => ⟨σ,i,rfl⟩⟩

end Flyer
end OAI.NumberTheory.EllipticRank.Casting
