module

public import OAI.NumberTheory.EllipticRank.Geo.Pad

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

namespace Stage

def march (p : Stage) : Parade p where
  X _ := False
  Z _ := False
  balanced := (Close.refl (shareCount_nonneg _)).widen (by rises)
  star := Piece.union (Empty.elim : Empty → Piece p.stock)
  packed := Piece.Packed.union (by rintro ⟨⟩) {
    x := by rintro ⟨⟩
    y := by rintro ⟨⟩
    z := by rintro ⟨⟩
  }
  xs _ := by simp [Piece.union,Seat]
  zs _ := by simp [Piece.union]
  dark _ := by simp [Piece.union]

/-- Walking gate (padding with empty star). -/
def walk (p : Stage) := p.march.out.table

theorem walk_ready (p : Stage) : Ready p.e p.stock p.L⁻¹ p.walk := p.march.ready

private theorem event_march (k h) (x z : Slot p)
    (hx : x ∈ (p.march.event k h).xs) (hz : z ∈ (p.march.event k h).zs) :
    x.node = z.node ∧ x.house ≠ z.house := by
  cases k with
  | star =>
    have := (p.march.xs x).mp hx
    exact this.2.elim
  | over j =>
    change x ∈ j.roof p.march.Z at hx
    exact hx.2.2.elim
  | down j u =>
    change x ∈ j.roof (· = u) at hx
    change z ∈ j.ground u at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]
  | up j u =>
    change x ∈ j.ground u at hx
    change z ∈ (j.next h.1).roof (· = u) at hz
    simp [hx.2.1,hz.2.1,hx.2.2,hz.2.2]

theorem walk_edge {x z : Slot p} {y} (e : p.walk z x y ≠ 0) :
    x.node = z.node ∧ x.house ≠ z.house := by
  obtain ⟨⟨k,h⟩,t⟩ := Piece.table_ne.mp e
  have g := (p.march.event_pack k h).good
  exact event_march k h x z (g.x t) (g.z t)

end Stage
end OAI.NumberTheory.EllipticRank.Geo
