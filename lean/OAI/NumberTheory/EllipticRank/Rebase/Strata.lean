module
public import OAI.NumberTheory.EllipticRank.Rebase.Print

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

variable (g : GridAction z.toSheets) (h : b.Grid g)

def grid (g : GridAction z.toSheets) (h : b.Grid g) : GridAction b.sheets where
  strut := g.strut
  legal_strut := g.legal_strut
  strut_one := g.strut_one
  strut_add := g.strut_add
  strut_mul := g.strut_mul
  strut_track := g.strut_track
  den_img M := (h M).1
  image_strut {M x y u} cheap hx hy cov := by
    rw [(b.ax (b.slim hx)).hi,(b.ax (b.slim hy)).hi,z.zone_restrict,z.zone_restrict]
    intro _ _ t
    obtain ⟨_,s,rfl⟩ := Zone.mem_image.mp t
    obtain ⟨_,i,_,d,rfl⟩ := Zone.mem_sup.mp s
    obtain ⟨j,k⟩ := Zone.mem_inf.mp i
    rw [act_add]
    exact Zone.mem_sup.mpr ⟨_,Zone.mem_inf.mpr
      ⟨(h M).2 (Zone.act_mem_image _ j),
        g.image_strut cheap (b.width hx) (b.width hy) (b.near_le cov) (Zone.act_mem_image _ k)⟩,
      _,(h M).1 (Zone.act_mem_image _ d),rfl⟩

theorem bounded {W} (l : RadixSync g W b.L) (u : RadixSync g W b.U) :
    Bounded b.paper (b.grid g h) W b.U where
  v_le _ := sup_le inf_le_left b.le
  zero := u.ht
  den_track := l.track
  top_track := u.track
  top_strut := u.strut
  dimension := by
    change _ - b.L.dim = b.amount * z.G.res W
    rw [u.dim,l.dim,amount, ← mul_sub,mul_comm]

section
variable {T} (s : Sync z T) (l : b.L ≤ T) (u : T ≤ b.U)
include l u

theorem zone_stripe {x} (hx : b.paper.Width x) :
    (b.paper.restrict T x).zone = (z.restrict T x).zone ⊔ b.L := by
  rw [b.paper.zone_restrict_of l]
  change T ⊓ b.sheets.v x = _
  rw [(b.ax (b.slim hx)).hi,z.zone_restrict,z.zone_restrict]
  change T ⊓ (b.U ⊓ z.v x ⊔ b.L) = _
  rw [← inf_sup_assoc_of_le _ l,← inf_assoc,inf_eq_left.mpr u]

theorem stripe {x} (hx : b.paper.Width x) :
    b.paper.restrict T x = (b.rx x).down (z.restrict T x) := by
  apply Sub.zone_injective
  rw [b.zone_stripe l u hx]
  exact ((b.ax (b.slim hx)).down_zone _).trans (by
    rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.restrict_mono u x))]; rfl) |>.symm

theorem stripe_dim {x} (hx : b.paper.Width x) :
    (b.paper.restrict T x).dim = (z.restrict T x).dim - (z.restrict b.L x).dim := by
  rw [b.stripe l u hx]
  exact ((b.fx (b.slim hx)).dim_down _).trans (by
    rw [inf_eq_left.mpr (z.restrict_mono u x),inf_eq_right.mpr (z.restrict_mono l x)])

theorem stripe_mass : b.paper.mass T = z.mass T - z.mass b.L :=
  b.stripe_dim l u (by trop)

include s

theorem stripe₂ {x p} (hx : b.paper.Width x) (hp : z.Has p) :
    b.paper.onDouble p (b.paper.restrict T x) = (b.rf₂ x p).down (z.bind₂ T p x) := by
  have fl : z.height (z.restrict T x).zone = 0 := by
    rw [z.zone_restrict]
    exact z.Q.ht_zero_inf s.ht (z.ht_v x)
  apply Sub.zone_injective
  rw [b.paper.zone_onDouble,b.zone_stripe l u hx]
  exact (z.Q.red_sup fl b.syncL.ht hp).trans <| Eq.symm <|
    ((b.af₂ (b.slim hx) hp).down_zone _).trans (by
      rw [inf_eq_right.mpr (Sub.zone_le.mpr (z.bind₂_mono u p x)),
        Plates.bind₂,z.zone_onDouble]; rfl)

theorem stripe_vy {x p} (hx : b.paper.Width x) (hp : z.Has p) :
    b.paper.onMiddle p (b.paper.restrict T x) = (b.rf x p).down (z.bind T p x) := by
  rw [Plates.onMiddle,b.stripe₂ s l u hx hp]
  exact (b.slice (b.slim hx) hp).2.drip_down (b.ff₂ (b.slim hx) hp)
    (z.bind₂_mono l p x) (z.bind₂_mono u p x)

end

theorem cuts {W T} (s : RadixSync g W T) (l : b.L ≤ T) (u : T ≤ b.U) :
    GoodCut b.paper (b.grid g h) T where
  den_le := l
  ht := s.ht
  track := s.track
  strut := s.strut
  dim_restrict hx := by
    rw [b.stripe_dim l u hx,b.stripe_mass l u,s.dim_restrict (b.width hx),
      b.syncL.dim_restrict (b.width hx),← sub_mul]
    rfl
  ev hs hx := by
    rw [b.stripe l u hx,b.stripe l u hs.mu]
    exact ((b.sends_ev hs hx).down_le _).trans (down_mono _ (s.ev hs (b.width hx)))
  br hs a := by
    rw [b.stripe l u hs.mu]
    exact ((b.sends_br hs a).down_le _).trans (down_mono _ (s.br hs (b.cheapB a)))
  ey_image_dim {t p x} hs hp hx := by
    have live : z.Live t := hs
    have good : z.Has p := hp
    have wide := b.wide hx
    rw [b.stripe_mass l u,b.stripe_vy s.toSync l u hx.width hp,
      (b.sends_ey hs hp hx.width).image_down (b.ff (b.slim hx.width) hp) (z.bind_mono u p x),
      s.ey_eq live good wide.width (by trop)]
    exact ((b.fy hs hp .canon).dim_down _).trans (by
      rw [inf_eq_left.mpr (z.knot_mono u ..),inf_eq_right.mpr (z.knot_mono l ..),
        (s.free_knot live good _).dim,(b.syncL.free_knot live good _).dim,← mul_sub,← sub_mul]; rfl)

end Span

end OAI.NumberTheory.RankCircuits.Square
