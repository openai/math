module
public import OAI.NumberTheory.EllipticRank.Rebase.Spout
public import OAI.NumberTheory.EllipticRank.Rebase.Spread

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

theorem fee_bound (s p m) : |b.paper.cost s p m| ≤ b.amount * z.B^2 := by
  by_cases h : z.Live s ∧ z.Has p
  · obtain ⟨hs,hp⟩ := h
    have d : (b.paper.Y₂ s p).dim ≤ b.amount * z.B^2 := by
      rw [(b.double_free hs hp).dim,mul_left_comm _ b.amount]
      have hμ : z.G.Mod s.mu := by trop [hs.mu.2, z.gaps_d.2]
      have hbar : z.G.Mod z.bar := by trop
      have htwo : z.G.Mod (2 : ℝˢ) := by trop
      have small : 2 * z.G.res s.mu ≤ z.B := by
        rw [← Scale.res_ofNat (G := z.G) 2, ← Scale.res_mul htwo hμ]
        exact (Scale.res_le_iff (htwo.mul hμ) hbar).mpr (by
          trop [hs.lt, z.gaps_floorWide.2.2, z.gaps_d.2])
      apply mul_le_mul_of_nonneg_left _ b.amount_nonneg
      calc
        (2 * z.B) * z.G.res s.mu = z.B * (2 * z.G.res s.mu) := by ring
        _ ≤ z.B ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_left small z.B_pos.le
    have i := (b.paper.tray s p 0 m).dim_le
    rw [b.ledger hs hp,abs_le]
    rw [(b.double_free hs hp).dim] at d i
    constructor <;> linarith only [d,i,(b.paper.tray s p 0 m).dim_nonneg]
  · change |b.flood s p m| ≤ _
    rw [flood,ite_eq_right h,abs_zero]
    exact mul_nonneg b.amount_nonneg (sq_nonneg _)

private theorem onto_zero {G : Scale} {κ : Sig G} {C : HX G κ}
    {X Y : C.Obj} (f : X ⟶ₕ Y) (e : Y.dim = 0) : f.Surjective :=
  Hom.surjective_iff_dim_le_rank.mpr (e.trans_le f.range.dim_nonneg)

theorem total : Total b.paper where
  ey₂_all s p := by
    by_cases h : z.Live s ∧ z.Has p
    · exact (b.scope h.1 h.2 b.paper.wide_floor).1
    · apply onto_zero
      change (b.hot₂ s p).dim = 0
      rw [hot₂,y₂Tab,ite_eq_right h]
      exact dim_empty
  pour_all {s} hs p m := by
    by_cases h : z.Has p
    · exact (b.wraps hs h 0 m).onto
    · apply onto_zero
      change z.Live s at hs
      change (b.hot s p m).dim = 0
      rw [hot,yTab,ite_eq_left hs,ite_eq_right h]
      exact dim_empty
  lo_all s t p := by
    by_cases h : z.Wraps s t p
    · obtain ⟨k,i⟩ := h
      exact (b.sends_lo ⟨k,i⟩).surj (b.fy i.low i.has _) (b.fl i) rfl
    · apply onto_zero
      change (b.lens s t p).dim = 0
      rw [lens,lensTab,ite_eq_right h]
      exact dim_empty
  cost_all := b.fee_bound

end Span

end OAI.NumberTheory.RankCircuits.Square
