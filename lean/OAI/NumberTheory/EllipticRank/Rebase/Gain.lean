module
public import OAI.NumberTheory.EllipticRank.Rebase.Segment
public import OAI.NumberTheory.EllipticRank.Rebase.Mesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX
set_option synthInstance.maxSize 4096
open ScaleSeq

open OAI.NumberTheory.RankCircuits.HX.Obj

theorem Span.amount_le {z : Plates true} [Rooted z] (b : Span z) :
    b.amount ≤ z.unit := by
  rw [Span.amount]
  refine (sub_le_self _ (z.mass_nonneg _)).trans ?_
  refine le_trans (Sub.dim_mono le_top) ?_
  rw [Sub.dim_top,z.dim_V_mass (by trop), Scale.res_one,mul_one]

/-- Cart price drop meets slope floor through Ej12. -/
theorem Watered.gainLaw {z : Plates true} [z.G.Small Quota] (w : Watered z) : GainLaw z := by
  have := w.rooted
  intro b c f hc _
  have m := (Rooted.mesh (z := z)).law
  have hy := (m.width Rooted.roomy hc).2
  have h := b.guard_cart hc.1 hy f
  have g : z.G.res c.floor * _ ≤ _ := b.guard_floor hc.1 hy
  have r : 0 ≤ z.rate := z.Q.δ_nonneg
  unfold Span.gain
  rcases le_total (z.G.res c.floor * b.amount) (z.height (b.guard c.s c.y).zone) with t|t
  · rtrop only [t,h]
  have u : 0 ≤ z.height (b.guard c.s c.y).zone := z.Q.ht_nonneg _
  rw [add_mul,one_mul] at g
  rtrop only [u,t,g,h,r,w.rebate,m.floor hc,w.unit,b.amount_nonneg,b.amount_le,
    congrArg Scale.v (Rooted.mid (z := z))]

end OAI.NumberTheory.RankCircuits.Square
