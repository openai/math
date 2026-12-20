module
public import OAI.NumberTheory.EllipticRank.Rebase.Print
public import OAI.NumberTheory.EllipticRank.Rebase.Spread
public import OAI.NumberTheory.EllipticRank.Rebase.Couple

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open HX.Obj
namespace Span
attribute [local implicit_reducible] sheets
variable {z : Plates true} [Rooted z] (b : Span z)

theorem dim_slim {x} (hx : z.Slim x) :
    (b.paper.V x).dim = b.amount * z.G.res x := by
  have w := z.slim_width hx
  exact (b.fx hx).dim.trans (by rw [b.syncU.dim_restrict w,b.syncL.dim_restrict w,amount,sub_mul])

instance sections : SectionPage b.paper where
  unit_nonneg := b.amount_nonneg
  dim_V_mass hx := b.dim_slim (b.slim hx)
  dim_V_bound_mass x := by
    let y := min z.ledge (max 0 x)
    have s : z.Slim y := by unfold y; trop
    have d : b.paper.v x = b.paper.v y := by
      change b.U ⊓ z.v y ⊔ b.L = b.U ⊓ z.v (min z.ledge (max 0 y)) ⊔ b.L
      rw [max_eq_right s.1,min_eq_right s.2]
    have e : (b.paper.V x).dim = (b.paper.V y).dim := by
      let dL : b.paper.G.R := b.L.dim
      change (b.paper.v x).dim - dL = (b.paper.v y).dim - dL
      rw [d]
    rw [e,b.dim_slim s]
    exact mul_le_mul_of_nonneg_left (show z.G.res y ≤ z.B by rtrop [z.slim_width s]) b.amount_nonneg
  ht_v x := z.Q.ht_zero_sup (z.Q.ht_zero_inf b.syncU.ht (z.ht_v _)) b.syncL.ht
  ht_den := b.syncL.ht
  vx_desc h := by
    obtain ⟨d,k⟩ := z.vx_desc (b.pass h)
    have e := b.sends_vx h
    rw [k] at e
    have r := b.ax (b.slim h.left)
    have s := b.ax (b.slim h.right)
    obtain ⟨a,i⟩ := r.sends_wire s d (b.syncL.track _) (e.high r.frames s.frames)
    exact ⟨a,e.eq i rfl⟩
  vy₂_desc hp h := by
    obtain ⟨d,k⟩ := z.vy₂_desc hp (b.pass h)
    have e := b.sends_vy₂ hp h
    rw [k] at e
    have r := b.af₂ (b.slim h.left) hp
    have s := b.af₂ (b.slim h.right) hp
    obtain ⟨a,i⟩ := r.sends_wire s d (z.Q.red_carries _ _ _ _ (b.syncL.track _))
      (e.high r.frames s.frames)
    exact ⟨a,e.eq i rfl⟩
  slice_vy hp h := (b.slice (b.slim h.left) hp).2.mount
    (b.slice (b.slim h.right) hp).2 (b.sends_vy₂ hp h) (b.sends_vy hp h) (z.mount_slice hp (b.pass h))
  vx_radix {x y w m} hx hy hw p e l := by
    have d := b.near_eq e
    have i := b.width hx
    have j := b.width hy
    have k := b.width hw
    have dim {U} (h : Sync z U) :
        ((z.restrict U x).prod (z.restrict U y)).dim = (z.restrict U w).dim := by
      rw [Sub.dim_prod,h.dim_restrict i,h.dim_restrict j,h.dim_restrict k,← mul_add]
      congr 1
      rtrop only [i,j,k,d]
    exact ((b.sends_vx ⟨hx,hw,b.paper.ok_one,by trop⟩).copair
      (b.sends_vx ⟨hy,hw,b.paper.ok_natMat m,by trop⟩)).bij
      ((b.fx (b.slim hx)).prod (b.fx (b.slim hy))) (b.fx (b.slim hw))
      (z.vx_radix i j k p d (b.near_eq l)).1 (dim b.syncL) (dim b.syncU)

end Span

end OAI.NumberTheory.RankCircuits.Square
